(* delegate-prover: Pickles proofs of the zkVM delegate circuit.

   An account bound to a zkVM program (a "zkVM-bound account") carries, as
   its verification key, the key of the delegate circuit below. Its public
   input is the zkApp statement (account-update hash, calls hash) and it
   asserts nothing about it, so anyone can prove it for any account update:
   the proof carries no security. It exists so that such an account's
   proof-authorized updates have the standard shape a network at proof level
   [full] expects (the mempool verifies the proof in the update and the
   transaction snark verifies it again in-circuit). What authorizes an
   update is the check the nodes run beside it, against an external zkVM
   proof (src/lib/verifier/zkvm_delegate.ml).

   Commands:

   - [vk]: prints the side-loaded verification key (base64, the form the
     GraphQL API takes) and its hash (decimal), as JSON.
   - [prove -account-update H -calls C]: prints a proof for that statement.
   - [serve -port P]: compiles once and answers on 127.0.0.1:P
       GET  /vk     -> {"data": <base64>, "hash": <decimal>}
       POST /prove  {"account_update": <decimal>, "calls": <decimal>}
                    -> {"proof": <base64>, "account_update": ..., "calls": ...,
                        "prove_ms": <int>}
       GET  /health -> ok
     Proofs are made one at a time; concurrent requests wait their turn.
   - [selftest]: proves a random statement, checks that the proof verifies
     against the key and not against another statement, prints timings.

   [-circuit empty] (default) is a rule with no constraints of its own;
   [-circuit dummy-gates] adds the few gates that the repository's test
   zkApps add ([Zkapps_examples.dummy_constraints]). The two give different
   keys. *)

open Core
open Async
open Mina_base
module Impl = Pickles.Impls.Step
module Nat = Pickles_types.Nat
module Field = Snark_params.Tick.Field

type circuit = Empty | Dummy_gates

let circuit_name = function Empty -> "empty" | Dummy_gates -> "dummy-gates"

let rule circuit : _ Pickles.Inductive_rule.t =
  { identifier = "zkvm-delegate"
  ; prevs = []
  ; main =
      (fun { public_input = (_ : Zkapp_statement.Checked.t) } ->
        ( match circuit with
        | Empty ->
            ()
        | Dummy_gates ->
            Zkapps_examples.dummy_constraints () ) ;
        { previous_proof_statements = []
        ; public_output = ()
        ; auxiliary_output = ()
        } )
  ; feature_flags = Pickles_types.Plonk_types.Features.none_bool
  }

type prover =
  { circuit : circuit
  ; vk : Pickles.Side_loaded.Verification_key.t
  ; vk_hash : Field.t
  ; prove : Zkapp_statement.t -> Pickles.Side_loaded.Proof.t Deferred.Or_error.t
  }

let log fmt =
  ksprintf
    (fun s ->
      eprintf "%s delegate-prover: %s\n%!"
        (Time.to_string_iso8601_basic ~zone:Time.Zone.utc (Time.now ()))
        s )
    fmt

let since start = Time.Span.to_ms (Time.diff (Time.now ()) start)

let create circuit : prover Deferred.t =
  let start = Time.now () in
  let tag, _cache_handle, _proof_module, Pickles.Provers.[ prove ] =
    Pickles.compile () ~public_input:(Input Zkapp_statement.typ)
      ~auxiliary_typ:Impl.Typ.unit
      ~max_proofs_verified:(module Nat.N0)
      ~name:"zkvm-delegate"
      ~choices:(fun ~self:_ -> [ rule circuit ])
  in
  let%map vk = Pickles.Side_loaded.Verification_key.of_compiled tag in
  let vk_hash = Zkapp_account.digest_vk vk in
  log "circuit %s compiled in %.0f ms, vk hash %s" (circuit_name circuit)
    (since start) (Field.to_string vk_hash) ;
  let prove statement =
    Deferred.Or_error.try_with ~here:[%here] (fun () ->
        let%map (), (), proof = prove statement in
        Pickles.Side_loaded.Proof.of_proof proof )
  in
  { circuit; vk; vk_hash; prove }

let vk_json p =
  `Assoc
    [ ("data", `String (Pickles.Side_loaded.Verification_key.to_base64 p.vk))
    ; ("hash", `String (Field.to_string p.vk_hash))
    ; ("circuit", `String (circuit_name p.circuit))
    ]

let field_of_decimal what s =
  match Option.try_with (fun () -> Field.of_string s) with
  | Some f when String.equal (Field.to_string f) s ->
      Ok f
  | _ ->
      Or_error.errorf "%s: %S is not a field element in decimal" what s

let statement_of_strings ~account_update ~calls : Zkapp_statement.t Or_error.t =
  let open Or_error.Let_syntax in
  let%bind account_update = field_of_decimal "account_update" account_update in
  let%map calls = field_of_decimal "calls" calls in
  ({ account_update; calls } : Zkapp_statement.t)

let prove_json p ~sequencer (statement : Zkapp_statement.t) =
  let open Deferred.Or_error.Let_syntax in
  let start = Time.now () in
  let%map proof = Throttle.enqueue sequencer (fun () -> p.prove statement) in
  let ms = since start in
  log "proof for account update %s in %.0f ms"
    (Field.to_string statement.account_update)
    ms ;
  `Assoc
    [ ("proof", `String (Pickles.Side_loaded.Proof.to_base64 proof))
    ; ("account_update", `String (Field.to_string statement.account_update))
    ; ("calls", `String (Field.to_string statement.calls))
    ; ("prove_ms", `Int (Float.iround_nearest_exn ms))
    ]

let respond_json ?(status = `OK) json =
  Cohttp_async.Server.respond_string ~status
    ~headers:(Cohttp.Header.of_list [ ("content-type", "application/json") ])
    (Yojson.Safe.to_string json)

let respond_error status msg =
  respond_json ~status (`Assoc [ ("error", `String msg) ])

let parse_prove_request body : Zkapp_statement.t Or_error.t =
  match Yojson.Safe.from_string body with
  | exception Yojson.Json_error e ->
      Or_error.errorf "not JSON: %s" e
  | `Assoc fields -> (
      match
        ( List.Assoc.find fields ~equal:String.equal "account_update"
        , List.Assoc.find fields ~equal:String.equal "calls" )
      with
      | Some (`String account_update), Some (`String calls) ->
          statement_of_strings ~account_update ~calls
      | _ ->
          Or_error.error_string
            "expected {\"account_update\": <decimal>, \"calls\": <decimal>}" )
  | _ ->
      Or_error.error_string "expected a JSON object"

let serve p ~port =
  let sequencer = Throttle.Sequencer.create () in
  let handler ~body _addr request =
    let path = Uri.path (Cohttp.Request.uri request) in
    match (Cohttp.Request.meth request, path) with
    | `GET, "/health" ->
        Cohttp_async.Server.respond_string "ok"
    | `GET, "/vk" ->
        respond_json (vk_json p)
    | `POST, "/prove" -> (
        let%bind body = Cohttp_async.Body.to_string body in
        if String.length body > 4096 then
          respond_error `Bad_request "request too large"
        else
          match parse_prove_request body with
          | Error e ->
              respond_error `Bad_request (Error.to_string_hum e)
          | Ok statement -> (
              match%bind prove_json p ~sequencer statement with
              | Ok json ->
                  respond_json json
              | Error e ->
                  log "proving failed: %s" (Error.to_string_hum e) ;
                  respond_error `Internal_server_error (Error.to_string_hum e) )
        )
    | _ ->
        respond_error `Not_found "unknown request"
  in
  let%bind server =
    Cohttp_async.Server.create ~on_handler_error:`Ignore
      (Tcp.Where_to_listen.bind_to Localhost (On_port port))
      handler
  in
  log "serving on http://127.0.0.1:%d" (Cohttp_async.Server.listening_on server) ;
  Cohttp_async.Server.close_finished server

let selftest p =
  let open Deferred.Or_error.Let_syntax in
  let statement : Zkapp_statement.t =
    { account_update = Field.random (); calls = Field.random () }
  in
  let other = { statement with account_update = Field.random () } in
  let times = ref [] in
  let%bind proof =
    let rec go i last =
      if i = 0 then return (Option.value_exn last)
      else
        let start = Time.now () in
        let%bind proof = p.prove statement in
        times := since start :: !times ;
        go (i - 1) (Some proof)
    in
    go 3 None
  in
  let encoded = Pickles.Side_loaded.Proof.to_base64 proof in
  let%bind decoded =
    Deferred.return
      (Result.map_error ~f:Error.of_string
         (Pickles.Side_loaded.Proof.of_base64 encoded) )
  in
  let verify statement proof =
    let start = Time.now () in
    let%map.Deferred r =
      Pickles.Side_loaded.verify ~typ:Zkapp_statement.typ
        [ (p.vk, statement, proof) ]
    in
    (r, since start)
  in
  let%bind.Deferred ok, verify_ms = verify statement decoded in
  let%bind.Deferred wrong, _ = verify other decoded in
  let vk_roundtrip =
    match
      Pickles.Side_loaded.Verification_key.of_base64
        (Pickles.Side_loaded.Verification_key.to_base64 p.vk)
    with
    | Ok vk ->
        Pickles.Side_loaded.Verification_key.equal vk p.vk
    | Error _ ->
        false
  in
  let result =
    `Assoc
      [ ("circuit", `String (circuit_name p.circuit))
      ; ("vk_hash", `String (Field.to_string p.vk_hash))
      ; ( "prove_ms"
        , `List
            (List.rev_map !times ~f:(fun t -> `Int (Float.iround_nearest_exn t)))
        )
      ; ("proof_base64_bytes", `Int (String.length encoded))
      ; ("verifies", `Bool (Or_error.is_ok ok))
      ; ("verify_ms", `Int (Float.iround_nearest_exn verify_ms))
      ; ("verifies_for_other_statement", `Bool (Or_error.is_ok wrong))
      ; ("vk_base64_roundtrip", `Bool vk_roundtrip)
      ]
  in
  print_endline (Yojson.Safe.pretty_to_string result) ;
  match ok with
  | Error e ->
      Deferred.Or_error.error_string
        ("the proof does not verify: " ^ Error.to_string_hum e)
  | Ok () when Or_error.is_ok wrong ->
      Deferred.Or_error.error_string "the proof verifies for another statement"
  | Ok () when not vk_roundtrip ->
      Deferred.Or_error.error_string "the key does not survive base64"
  | Ok () ->
      return ()

let circuit_param =
  let open Command.Param in
  flag "-circuit"
    (optional_with_default "empty" string)
    ~doc:"empty|dummy-gates which delegate circuit (default: empty)"
  |> map ~f:(function
       | "empty" ->
           Empty
       | "dummy-gates" ->
           Dummy_gates
       | s ->
           failwithf "-circuit: unknown circuit %S" s () )

let or_exit = function
  | Ok () ->
      Deferred.unit
  | Error e ->
      log "error: %s" (Error.to_string_hum e) ;
      exit 1

let vk_command =
  Command.async ~summary:"print the delegate verification key and its hash"
    (let%map_open.Command circuit = circuit_param in
     fun () ->
       let%map p = create circuit in
       print_endline (Yojson.Safe.to_string (vk_json p)) )

let prove_command =
  Command.async ~summary:"print a delegate proof for one zkApp statement"
    (let%map_open.Command circuit = circuit_param
     and account_update =
       flag "-account-update" (required string)
         ~doc:"DECIMAL hash of the account update"
     and calls =
       flag "-calls" (required string)
         ~doc:"DECIMAL hash of its calls (0 for none)"
     in
     fun () ->
       match statement_of_strings ~account_update ~calls with
       | Error e ->
           or_exit (Error e)
       | Ok statement ->
           let%bind p = create circuit in
           let sequencer = Throttle.Sequencer.create () in
           prove_json p ~sequencer statement
           >>| Or_error.map ~f:(fun json ->
                   print_endline (Yojson.Safe.to_string json) )
           >>= or_exit )

let serve_command =
  Command.async ~summary:"compile once, then serve keys and proofs over HTTP"
    (let%map_open.Command circuit = circuit_param
     and port =
       flag "-port"
         (optional_with_default 7402 int)
         ~doc:"PORT on 127.0.0.1 (default 7402)"
     in
     fun () ->
       let%bind p = create circuit in
       serve p ~port )

let selftest_command =
  Command.async ~summary:"prove and verify a random statement"
    (let%map_open.Command circuit = circuit_param in
     fun () ->
       let%bind p = create circuit in
       selftest p >>= or_exit )

let () =
  Command.run
    (Command.group ~summary:"Pickles proofs of the zkVM delegate circuit"
       [ ("vk", vk_command)
       ; ("prove", prove_command)
       ; ("serve", serve_command)
       ; ("selftest", selftest_command)
       ] )
