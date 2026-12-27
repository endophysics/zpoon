module

public import Zcash.Pools.Sapling.Recovery.KeyDomains
public import Zcash.Pools.Orchard.Recovery.KeyDomains
meta import Zcash.Pools.Sapling.Recovery.KeyAgreement
meta import Zcash.Pools.Orchard.Recovery.KeyAgreement
meta import Zcash.Pools.Sapling.Statement.Coordinates

@[expose] public section

namespace RecoveryKeysClient

open Zcash.Pools.Sapling.Statement.Jubjub in
/-- The arithmetic caller can read back the same admitted bytes and prove
    that the reached integer multiplication used the cofactored scalar. -/
theorem saplingReadback {raw admitted : ByteArray}
    (ok : Zcash.Pools.Sapling.Recovery.admitBytes raw = some admitted)
    (s : Zcash.Pools.Sapling.Recovery.PrivateScalar) :
    ∃ p : Represented, encode p = raw ∧ admitted = raw ∧
      Zcash.Pools.Sapling.Recovery.mulBytes (Zcash.Pools.Sapling.Recovery.le 32 (8*s.val)) raw =
        some (encode (Zcash.Pools.Sapling.Recovery.agree s p)) ∧
      group.InSubgroup (Zcash.Pools.Sapling.Recovery.agree s p).val := by
  obtain ⟨p, _, rfl, rfl⟩ := Zcash.Pools.Sapling.Recovery.admitBytes_iff.mp ok
  exact ⟨p, rfl, rfl, Zcash.Pools.Sapling.Recovery.mulBytes_agree s p,
    Zcash.Pools.Sapling.Recovery.agree_inSubgroup s p⟩

open Zcash.Primitives.Pallas in
theorem ironwoodReadback {raw affine : ByteArray}
    (ok : Zcash.Pools.Orchard.Recovery.admitBytes raw = some affine) :
    ∃ p, p ≠ .identity ∧ encode p = raw ∧
      Zcash.Pools.Orchard.Recovery.number (Zcash.Pools.Orchard.Recovery.part affine 32 32) = p.coordinates.2.val := by
  obtain ⟨p, nz, repr, rfl⟩ := Zcash.Pools.Orchard.Recovery.admitBytes_iff.mp ok
  exact ⟨p, nz, repr, (Zcash.Pools.Orchard.Recovery.affineBytes_readback p).2⟩

open Zcash.Pools.Sapling.Recovery in
/-- The replay's own witness has both typed results, including the locally
    interpreted diversified base and the comparison to the original epk. -/
theorem saplingReached {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (truth : KeyResidual p.aead calls) (ok : checkKeys input calls = .ok note) :
    ∃ w, KeyDomains input note w := by
  obtain ⟨w, _, _, _, _, _, domains⟩ := (checkKeys_sound truth ok).keyDomains
  exact ⟨w, domains⟩

open Zcash.Pools.Orchard.Recovery Zcash.Pools.Orchard.Statement in
/-- The independently checked ephemeral field ties the interpreted base and
    both multiplication results to the nonidentity Pallas domain. -/
theorem ironwoodReached {p : Zcash.Pools.Orchard.Recovery.Primitives} {input : Input}
    {calls : List Call} {note : Note} {epk : Point}
    (truth : KeyResidual p calls) (ok : checkKeys input calls = .ok note)
    (checked : Point.Decodes input.ephemeralKey epk) (nonidentity : epk ≠ .identity) :
    ∃ w, KeyDomains p input note w := by
  obtain ⟨w, _, _, _, _, _, domains⟩ := (checkKeys_sound truth ok).keyDomains
    (.inr ⟨epk, checked, nonidentity⟩)
  exact ⟨w, domains⟩

end RecoveryKeysClient

public def main : IO Unit := do
  let j := Zcash.Pools.Sapling.Statement.Jubjub.group.spendBase.representation.toWireBytes
  let p := Zcash.Primitives.Pallas.encode Zcash.Primitives.Pallas.spendBase
  let le := Zcash.Pools.Sapling.Recovery.le 32
  unless Zcash.Pools.Sapling.Recovery.admitBytes j == some j &&
      Zcash.Pools.Sapling.Recovery.admitBytes (le 1) == none &&
      Zcash.Pools.Sapling.Recovery.mulBytes (le 0) j == some (le 1) &&
      Zcash.Pools.Sapling.Recovery.mulBytes (le 1) j == some j do
    throw (IO.userError "Sapling recipient or zero/one scalar mismatch")
  unless Zcash.Pools.Orchard.Recovery.admitBytes p ==
      some (Zcash.Pools.Orchard.Recovery.affineBytes Zcash.Primitives.Pallas.spendBase) &&
      Zcash.Pools.Orchard.Recovery.admitBytes (le 0) == none &&
      Zcash.Pools.Orchard.Recovery.mulBytes (le 0) p == none &&
      Zcash.Pools.Orchard.Recovery.mulBytes (le 1) p == some p do
    throw (IO.userError "Ironwood recipient or zero/one scalar mismatch")
  IO.println "ok: Sapling and Ironwood recipient and key operations"
