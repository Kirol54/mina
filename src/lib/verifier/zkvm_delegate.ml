(* zkVM-bound account updates.

   A proof-authorized account update whose account verification key has a
   hash in a configured set of "delegate" hashes belongs to an account bound
   to a zkVM program. The Pickles proof of such an update carries no
   security (anyone can produce one for the delegate key); the update is
   valid only if an external service, the sidecar, confirms that a valid
   zkVM proof for exactly this update is on file.

   Configuration, read from the environment of the process that verifies
   (the daemon checks it at start-up; the verifier worker process inherits
   the daemon's environment):

   - MINA_ZKVM_DELEGATE_VK_HASHES: comma-separated verification-key hashes,
     as decimal field elements. Unset or empty: the check is off and the
     verifier behaves exactly as without this module.
   - MINA_ZKVM_SIDECAR_URL: base URL of the sidecar, for example
     http://127.0.0.1:7400; [POST <url>/verify] is called once per delegate
     update.
   - MINA_ZKVM_SIDECAR_TIMEOUT: seconds to wait for one answer (default 30).

   The check fails closed: a delegate update is valid only if the sidecar
   answers HTTP 200 with ["result": "accepted"] for that update's hash within
   the timeout. No answer, a refused connection, any other status, an
   unparsable answer or no URL configured make the command invalid. *)

open Core_kernel
open Async
open Mina_base

type t =
  { delegate_vk_hashes : Snark_params.Tick.Field.t list
  ; sidecar_url : Uri.t option
  ; timeout : Time.Span.t
  }

let env_hashes = "MINA_ZKVM_DELEGATE_VK_HASHES"

let env_url = "MINA_ZKVM_SIDECAR_URL"

let env_timeout = "MINA_ZKVM_SIDECAR_TIMEOUT"

let default_timeout = Time.Span.of_sec 30.

let parse_hash s =
  match Or_error.try_with (fun () -> Snark_params.Tick.Field.of_string s) with
  | Ok h when String.equal (Snark_params.Tick.Field.to_string h) s ->
      Ok h
  | _ ->
      Or_error.errorf "%s: %S is not a field element in decimal" env_hashes s

let of_env () : t option Or_error.t =
  let open Or_error.Let_syntax in
  let getenv name =
    Option.bind (Sys.getenv name) ~f:(fun v ->
        match String.strip v with "" -> None | v -> Some v )
  in
  match getenv env_hashes with
  | None ->
      Ok None
  | Some hashes ->
      let%bind delegate_vk_hashes =
        String.split hashes ~on:','
        |> List.map ~f:String.strip
        |> List.filter ~f:(Fn.non String.is_empty)
        |> List.map ~f:parse_hash |> Or_error.all
      in
      let%bind timeout =
        match getenv env_timeout with
        | None ->
            Ok default_timeout
        | Some s -> (
            match Option.try_with (fun () -> Float.of_string s) with
            | Some x when Float.(x > 0.) ->
                Ok (Time.Span.of_sec x)
            | _ ->
                Or_error.errorf "%s: %S is not a positive number of seconds"
                  env_timeout s )
      in
      let sidecar_url =
        Option.map (getenv env_url) ~f:(fun u ->
            Uri.of_string
              (String.chop_suffix_if_exists u ~suffix:"/" ^ "/verify") )
      in
      if List.is_empty delegate_vk_hashes then Ok None
      else Ok (Some { delegate_vk_hashes; sidecar_url; timeout })

(* Read once per process. A malformed value makes the daemon refuse to start
   (see [check_config]), so the worker, which inherits the same environment,
   never sees one. *)
let config : t option Lazy.t = lazy (Or_error.ok_exn (of_env ()))

let to_yojson = function
  | None ->
      `String "disabled"
  | Some { delegate_vk_hashes; sidecar_url; timeout } ->
      `Assoc
        [ ( "delegate_vk_hashes"
          , `List
              (List.map delegate_vk_hashes ~f:(fun h ->
                   `String (Snark_params.Tick.Field.to_string h) ) ) )
        ; ( "sidecar_url"
          , Option.value_map sidecar_url ~default:`Null ~f:(fun u ->
                `String (Uri.to_string u) ) )
        ; ("timeout_s", `Float (Time.Span.to_sec timeout))
        ]

(* Validates the configuration and logs it; raises on a malformed value. *)
let check_config ~logger ~process =
  let c = Lazy.force config in
  [%log info] "zkVM delegate check in the $process process: $config"
    ~metadata:[ ("process", `String process); ("config", to_yojson c) ]

let is_delegate t vk_hash =
  List.mem t.delegate_vk_hashes vk_hash ~equal:Snark_params.Tick.Field.equal

let request_json (body : Account_update.Body.t) (stmt : Zkapp_statement.t) =
  let field = Snark_params.Tick.Field.to_string in
  `Assoc
    [ ( "body"
      , `String
          (Base64.encode_string ~pad:true
             (Binable.to_string (module Account_update.Body.Stable.Latest) body) )
      )
    ; ( "statement"
      , `Assoc
          [ ( "account_update"
            , `String (field stmt.Zkapp_statement.Poly.account_update) )
          ; ("calls", `String (field stmt.Zkapp_statement.Poly.calls))
          ] )
    ]
  |> Yojson.Safe.to_string

(* The sidecar's answer for one update: [Ok ()] only for HTTP 200 with
   result = accepted for this update's hash. *)
let interpret ~expected_hash status body =
  let open Or_error.Let_syntax in
  let%bind json =
    Or_error.try_with (fun () -> Yojson.Safe.from_string body)
    |> Or_error.tag ~tag:"unparsable answer"
  in
  let str key =
    match json with
    | `Assoc fields -> (
        match List.Assoc.find fields key ~equal:String.equal with
        | Some (`String s) ->
            Some s
        | _ ->
            None )
    | _ ->
        None
  in
  match (Cohttp.Code.code_of_status status, str "result") with
  | 200, Some "accepted" ->
      if Option.equal String.equal (str "account_update") (Some expected_hash)
      then Ok ()
      else Or_error.error_string "answer is for another account update"
  | code, _ ->
      Or_error.errorf "HTTP %d, %s: %s" code
        (Option.value (str "reason") ~default:"no reason")
        (Option.value (str "detail") ~default:body)

let verify_one t (body : Account_update.Body.t) (stmt : Zkapp_statement.t) =
  let expected_hash =
    Snark_params.Tick.Field.to_string stmt.Zkapp_statement.Poly.account_update
  in
  let%map result =
    match t.sidecar_url with
    | None ->
        return (Or_error.errorf "%s is not set" env_url)
    | Some url -> (
        let interrupt = Clock.after t.timeout in
        let call () =
          let%bind response, response_body =
            Cohttp_async.Client.post ~interrupt
              ~headers:
                (Cohttp.Header.of_list [ ("Content-Type", "application/json") ])
              ~body:(Cohttp_async.Body.of_string (request_json body stmt))
              url
          in
          let%map response_body = Cohttp_async.Body.to_string response_body in
          (Cohttp.Response.status response, response_body)
        in
        match%map
          Clock.with_timeout t.timeout
            (Monitor.try_with ~here:[%here] ~extract_exn:true ~rest:`Log call)
        with
        | `Timeout ->
            Or_error.errorf "no answer within %s"
              (Time.Span.to_string_hum t.timeout)
        | `Result (Error exn) ->
            Or_error.tag ~tag:"request failed" (Or_error.of_exn exn)
        | `Result (Ok (status, response_body)) ->
            interpret ~expected_hash status response_body )
  in
  Result.map_error result ~f:(fun err ->
      Error.tag err
        ~tag:
          (sprintf "zkVM sidecar did not confirm account update %s of %s"
             expected_hash
             (Signature_lib.Public_key.Compressed.to_base58_check
                body.Account_update.Body.public_key ) ) )

(* Asks the sidecar about every delegate update of one command. *)
let verify t (updates : (Account_update.Body.t * Zkapp_statement.t) list) =
  let logger = Logger.create () in
  let%map results =
    Deferred.List.map ~how:`Parallel updates ~f:(fun (body, stmt) ->
        let%map r = verify_one t body stmt in
        let metadata =
          [ ( "account_update"
            , `String
                (Snark_params.Tick.Field.to_string
                   stmt.Zkapp_statement.Poly.account_update ) )
          ; ( "result"
            , match r with
              | Ok () ->
                  `String "accepted"
              | Error e ->
                  Error_json.error_to_yojson e )
          ]
        in
        [%log info] "zkVM sidecar verdict for $account_update: $result"
          ~metadata ;
        r )
  in
  Or_error.combine_errors_unit results
