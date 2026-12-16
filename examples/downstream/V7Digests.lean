import Zcash.Experimental.NU8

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
      out.result.signatures[i]? = some (Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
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
    (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
    (Meaning.preimage Zcash.Primitives.Blake2b256.hash out.result.txid coins row)
  return decide (out.result.signatures = wrapped)

#guard inspect true
#guard inspect false
end Downstream.V7Digests
