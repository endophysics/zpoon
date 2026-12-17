module

public import Zcash.Experimental.NU8
meta import Zcash.Experimental.NU8

public section

namespace Downstream.V7Digests
open Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256

/-- The selected message, not a supplied intermediate digest. Membership is
at a physical position in the all-sites inventory of this exact byte call. -/
theorem signing_at {q out coins site} {i : Nat} (done : concrete q = .ok out)
    (op : q.operation = .sign coins .all) (atSite : (inventory out.view)[i]? = some site) :
    (fields out.view).reassemble = q.cursor.bytes.extract q.cursor.position q.cursor.limit ∧
    CoinsMatch out.view q.scope.occurrence coins ∧ site.info = ByteArray.mk #[0] ∧
    ∃ bytes, ContextBytes out.view coins site bytes ∧
      out.result.signatures[i]? = some (Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_"
        (by rw [String.toUTF8_eq_toByteArray]; rfl))
        (Meaning.preimage Model.hash out.result.txid coins ⟨site, bytes⟩)) := by
  have computed := (concrete_iff q out).mp done
  obtain ⟨associated, _, messages⟩ := computed.all_sites op
  exact ⟨computed.ready.original.reconstruct, associated, messages i site atSite⟩

-- Synthetic records; neither the authorizations nor the supplied coins are verified.
private def fill (n : Nat) (b : UInt8 := 0) : ByteArray := ⟨Array.replicate n b⟩
private def sig := ByteArray.mk #[1,0] ++ fill 64 7
private def entry (t : Nat) (body : ByteArray) : Envelope.Entry ByteArray := ⟨⟨t,0⟩, body⟩
private def sample (mixed : Bool) : ByteArray :=
  let sap := entry 2 (ByteArray.mk #[1] ++ fill 96 4 ++ ByteArray.mk #[0])
  let sapAuth := entry 2 (fill 32 5 ++ fill 192 6 ++ sig ++ sig)
  let tr := entry 0 (ByteArray.mk #[1] ++ fill 32 ++ ByteArray.mk #[8,0,0,0,1,0,0,0,0,1] ++
    fill 32 ++ ByteArray.mk #[9,0,0,0,2,0,0,0,0,3,0,0,0])
  let trAuth := entry 0 (ByteArray.mk #[1,0,0,1,0,0])
  let act := ByteArray.mk #[1] ++ fill 820 3 ++ ByteArray.mk #[0]
  let auth := appendVarBytes (fill 32 10) (fill 4992 11) ++ sig ++ sig
  Envelope.append .empty ⟨⟨0x80000007,0x8787a320,1,0⟩, [],
    if mixed then [tr,sap,entry 3 act,entry 4 act] else [sap],
    if mixed then [trAuth,sapAuth,entry 3 auth,entry 4 auth] else [sapAuth]⟩

private def inspect (mixed : Bool) : Bool := Id.run do
  let raw := sample mixed
  let coins : Coins := if mixed then
    ⟨9, [⟨⟨0,8⟩,⟨13,⟨#[81]⟩⟩⟩], [⟨⟨0,9⟩,⟨17,0,1,0⟩⟩]⟩ else ⟨9,[],[]⟩
  let q : Query := ⟨⟨raw,0,raw.size⟩,⟨2,9⟩,20000,some 1,.sign coins .all⟩
  let .ok out := concrete q | return false
  let some (_, rows) := out.work | return false
  let ids := rows.map (·.site.id)
  let shield : List SiteId := [⟨⟨2,0⟩,.spend,some 0⟩, ⟨⟨2,0⟩,.binding,none⟩]
  let expected := if mixed then
    [⟨⟨0,0⟩,.legacy,some 0⟩, ⟨⟨0,0⟩,.pq,some 0⟩] ++ shield ++
    [⟨⟨3,0⟩,.action,some 0⟩, ⟨⟨3,0⟩,.binding,none⟩,
     ⟨⟨4,0⟩,.action,some 0⟩, ⟨⟨4,0⟩,.binding,none⟩] else shield
  unless ids = expected && (fields out.view).reassemble == raw do return false
  let lengths := if mixed then [52,100,2,0,2,0,2,0] else [2,0]
  unless rows.map (·.context.size) == lengths do return false
  let wrapped := rows.map fun row => Zcash.Primitives.Blake2b256.hash
    (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_"
        (by rw [String.toUTF8_eq_toByteArray]; rfl))
    (Meaning.preimage Zcash.Primitives.Blake2b256.hash out.result.txid coins row)
  return decide (out.result.signatures = wrapped)

#guard inspect true
#guard inspect false

/-- This consumer needs no assurance that unrelated requests can be served. -/
theorem fallible_signing_at {exchange q out coins site} {i : Nat}
    (truth : Staged.TruthfulOnSuccess Model.hash exchange)
    (done : construct (.checked exchange) q = .ok out)
    (op : q.operation = .sign coins .all) (atSite : (inventory out.view)[i]? = some site) :
    (fields out.view).reassemble = q.cursor.bytes.extract q.cursor.position q.cursor.limit ∧
    CoinsMatch out.view q.scope.occurrence coins ∧ site.info = ByteArray.mk #[0] ∧
    ∃ bytes, ContextBytes out.view coins site bytes ∧
      out.result.signatures[i]? = some (Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_"
        (by rw [String.toUTF8_eq_toByteArray]; rfl))
        (Meaning.preimage Model.hash out.result.txid coins ⟨site, bytes⟩)) := by
  have computed := construct_checked_sound Model.hash exchange truth q out done
  obtain ⟨associated, _, messages⟩ := computed.all_sites op
  exact ⟨computed.ready.original.reconstruct, associated, messages i site atSite⟩

private def rejectEmpty : Staged.Exchange
  | [] => .error ()
  | requests => concreteExchange requests

private theorem rejectEmpty_truthful : Staged.TruthfulOnSuccess Model.hash rejectEmpty := by
  intro requests replies received
  cases requests with
  | nil => simp [rejectEmpty] at received
  | cons request requests =>
    have same : Batch.ideal Zcash.Primitives.Blake2b256.hash (request :: requests) = replies := by
      simpa [rejectEmpty, concreteExchange, Batch.ideal] using received
    subst replies
    exact ideal_hash_truthful _

example : rejectEmpty [] = .error () := rfl

example : ¬ ∀ requests, ∃ replies, rejectEmpty requests = .ok replies ∧
    Batch.Truthful Model.hash requests replies := by
  intro total
  obtain ⟨replies, got, _⟩ := total []
  simp [rejectEmpty] at got

example (q out) (done : construct (.checked rejectEmpty) q = .ok out) :
    Computation Model.hash q out :=
  construct_checked_sound Model.hash rejectEmpty rejectEmpty_truthful q out done

private def rootsQuery : Query :=
  let raw := Envelope.append .empty ⟨⟨0x80000007,0x8787a320,1,0⟩, [], [], []⟩
  ⟨⟨raw,0,raw.size⟩,⟨2,9⟩,20000,some 1,.roots⟩

private def refuseRequired : Staged.Exchange := fun requests =>
  if requests.any (fun req => req.index == Staged.roleIndex .header) then .error ()
  else concreteExchange requests

private theorem refuseRequired_truthful : Staged.TruthfulOnSuccess Model.hash refuseRequired := by
  intro requests replies received
  unfold refuseRequired at received
  split at received
  · simp at received
  · have same : Batch.ideal Zcash.Primitives.Blake2b256.hash requests = replies := by
      simpa [concreteExchange, Batch.ideal] using received
    subst replies
    exact ideal_hash_truthful _

private def signedFallibleObservation : Bool := Id.run do
  let raw := sample false
  let coins : Coins := ⟨9,[],[]⟩
  let q : Query := ⟨⟨raw,0,raw.size⟩,⟨2,9⟩,20000,some 1,.sign coins .all⟩
  let .ok out := construct (.checked rejectEmpty) q | return false
  let some (_, rows) := out.work | return false
  let expected := rows.map fun row => Zcash.Primitives.Blake2b256.hash
    (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_"
        (by rw [String.toUTF8_eq_toByteArray]; rfl))
    (Meaning.preimage Zcash.Primitives.Blake2b256.hash out.result.txid coins row)
  return (fields out.view).reassemble == raw && decide (rows.length = 2) &&
    decide (out.result.signatures = expected)

private def fallibleObservation : Bool × Bool × Bool :=
  let positive := construct (.checked rejectEmpty) rootsQuery
  let exactBytes := match positive with
    | .ok out => (fields out.view).reassemble == rootsQuery.cursor.bytes
    | .error _ => false
  let succeeded := match positive with
    | .ok _ => true
    | .error _ => false
  let transport := match construct (.checked refuseRequired) rootsQuery with
    | .error (.provider .transport) => true
    | _ => false
  (succeeded, exactBytes, transport)

#guard fallibleObservation == (true, true, true)
#guard signedFallibleObservation
#eval do
  let emptyRefused := match rejectEmpty [] with | .error () => true | .ok _ => false
  IO.println s!"unrelated empty batch refused: {emptyRefused}"
  match construct (.checked rejectEmpty) rootsQuery with
  | .ok out =>
    IO.println "fallible roots success: true"
    IO.println s!"original bytes reconstructed: {(fields out.view).reassemble == rootsQuery.cursor.bytes}"
    IO.println s!"fallible signing exact bytes and two messages: {signedFallibleObservation}"
    IO.println s!"source bytes: {toString rootsQuery.cursor.bytes.data.toList}"
    IO.println s!"txid bytes: {toString out.result.txid.val.data.toList}"
    IO.println s!"auth bytes: {toString out.result.auth.val.data.toList}"
  | .error _ => IO.println "fallible roots success: false"
  let transport := match construct (.checked refuseRequired) rootsQuery with
    | .error (.provider .transport) => true
    | _ => false
  IO.println s!"required batch transport failure: {transport}"

example (q out) (done : construct (.checked refuseRequired) q = .ok out) :
    Computation Model.hash q out :=
  construct_checked_sound Model.hash refuseRequired refuseRequired_truthful q out done
end Downstream.V7Digests
