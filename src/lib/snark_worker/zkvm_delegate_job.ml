(* zkVM-bound account updates in snark work: a placeholder.

   An account update whose account has a zkVM "delegate" verification key
   (see [Verifier.Zkvm_delegate]) carries a Pickles proof that anyone can
   produce; the update is valid only because every node asks the zkVM
   sidecar about it in its verifier. In the long run the zkVM proof would be
   verified inside the transaction snark, as snark work. That circuit does not
   exist. This module only marks where that work would go: before the worker
   proves a [Proved] segment for such an update, it asks the sidecar, and the
   job fails unless the sidecar confirms the update.

   This protects nobody. Snark workers are untrusted, and the proof the
   worker returns does not depend on the answer: a worker without this check
   produces exactly the same proof. Soundness still rests on the nodes'
   check alone.

   Configuration: the same environment variables as the node's check
   (MINA_ZKVM_DELEGATE_VK_HASHES, MINA_ZKVM_SIDECAR_URL,
   MINA_ZKVM_SIDECAR_TIMEOUT), read by the worker process itself. Unset or
   empty MINA_ZKVM_DELEGATE_VK_HASHES: the worker behaves as unpatched. *)

open Core_kernel
open Async_kernel
open Mina_base
module Zkvm_delegate = Verifier.Zkvm_delegate

(* The account update a [Proved] segment proves, with its call-forest node
   (which carries the digests of the zkApp statement) and whether its command
   succeeds. The same update as [Transaction_snark.Make.first_account_update]
   picks for the in-circuit proof: the head of the current stack frame, or,
   when that is empty, the first update of the next command. *)
let segment_update
    (witness : Transaction_witness.Zkapp_command_segment_witness.t) =
  match witness.local_state_init.stack_frame.calls with
  | [] ->
      List.find_map witness.start_zkapp_command ~f:(fun start ->
          match start.account_updates.account_updates with
          | [] ->
              None
          | { elt; _ } :: _ ->
              Some (elt, start.will_succeed) )
  | { elt; _ } :: _ ->
      Some (elt, witness.local_state_init.will_succeed)

(* The verification-key hash of the update's account in the segment's
   ledger, as [Transaction_snark.Make.snapp_proof_data] reads the key the
   circuit verifies against. *)
let account_vk_hash
    (witness : Transaction_witness.Zkapp_command_segment_witness.t)
    (body : Account_update.Body.t) =
  let ledger = witness.local_state_init.ledger in
  let account_id = Account_id.create body.public_key body.token_id in
  let open Option.Let_syntax in
  let%bind (account : Account.t) =
    Option.try_with (fun () ->
        Mina_ledger.Sparse_ledger.(
          get_exn ledger (find_index_exn ledger account_id)) )
  in
  let%bind zkapp = account.zkapp in
  let%map vk = zkapp.verification_key in
  With_hash.hash vk

(* Logs the configuration at start-up; raises on a malformed value, so a
   worker with a broken configuration stops before taking work. *)
let check_config ~logger =
  Zkvm_delegate.check_config ~logger ~process:"snark worker"

(* [Ok ()] for every segment that is not a [Proved] segment of a successful
   command for a delegate-key account. For those, the sidecar's verdict. *)
let check ~logger ~(spec : Transaction_snark.Zkapp_command_segment.Basic.t)
    (witness : Transaction_witness.Zkapp_command_segment_witness.t) :
    unit Or_error.t Deferred.t =
  match (Lazy.force Zkvm_delegate.config, spec) with
  | None, _ | Some _, (Opt_signed | Opt_signed_opt_signed) ->
      return (Ok ())
  | Some config, Proved -> (
      match segment_update witness with
      | None ->
          (* The prover fails on this segment anyway. *)
          return (Ok ())
      | Some (tree, will_succeed) -> (
          let account_update = tree.account_update in
          let body = account_update.body in
          match
            ( account_update.authorization
            , account_vk_hash witness body
            , Zkapp_statement.of_tree tree )
          with
          | Proof _, Some vk_hash, statement
            when Zkvm_delegate.is_delegate config vk_hash ->
              let metadata =
                [ ( "account_update"
                  , `String
                      (Snark_params.Tick.Field.to_string
                         statement.account_update ) )
                ; ( "public_key"
                  , Signature_lib.Public_key.Compressed.to_yojson
                      body.public_key )
                ]
              in
              if not will_succeed then (
                (* The transaction snark does not require the proof of a
                   failing command to verify ([proof_must_verify]), and the
                   nodes do not ask the sidecar about failed commands. *)
                [%log info]
                  "zkVM delegate update $account_update of $public_key: its \
                   command fails, not asking the sidecar"
                  ~metadata ;
                return (Ok ()) )
              else (
                [%log info]
                  "zkVM delegate update $account_update of $public_key in a \
                   Proved segment: asking the sidecar before proving \
                   (placeholder for in-circuit verification, not a security \
                   check)"
                  ~metadata ;
                let%map result =
                  Zkvm_delegate.verify config [ (body, statement) ]
                in
                match result with
                | Ok () ->
                    [%log info]
                      "zkVM sidecar confirmed $account_update; proving the \
                       segment"
                      ~metadata ;
                    Ok ()
                | Error err ->
                    [%log error]
                      "zkVM sidecar did not confirm $account_update; failing \
                       the job: $error"
                      ~metadata:
                        (("error", Error_json.error_to_yojson err) :: metadata) ;
                    Error
                      (Error.tag err
                         ~tag:"snark worker: zkVM delegate update not confirmed" )
                )
          | _ ->
              return (Ok ()) ) )
