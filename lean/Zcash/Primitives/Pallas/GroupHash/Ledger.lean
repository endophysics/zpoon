module

public import Zcash.Primitives.Pallas.GroupHash.Named
public import Zcash.Primitives.Pallas.GroupHash.Sound
public import Zcash.Primitives.Pallas.GroupHash.Chunks

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash

open Zcash.Pools.Orchard.Statement Generators

/-- The protocol registry covers *every* ten-bit chunk, not a sample. -/
theorem ledger : Ledger hash where
  value := Certificate.value.sound
  randomness := Certificate.randomness.sound
  spend := Certificate.spend.sound
  k := Certificate.k.sound
  noteR := Certificate.noteR.sound
  ivkR := Certificate.ivkR.sound
  merkle := Certificate.merkle.sound
  note := Certificate.note.sound
  ivk := Certificate.ivk.sound
  s j := (Certificate.chunks j (Nat.zero_le _) j.isLt).sound

/-- The stronger nonidentity conclusion is limited to these sites. -/
inductive Site : List UInt8 → List UInt8 → Point → Prop
  | value : Site (bytes "z.cash:Orchard-cv") (bytes "v") valueBase
  | randomness : Site (bytes "z.cash:Orchard-cv") (bytes "r") randomnessBase
  | spend : Site (bytes "z.cash:Orchard") (bytes "G") spendBase
  | k : Site (bytes "z.cash:Orchard") (bytes "K") Generators.nullifierK
  | noteR : Site (bytes "z.cash:Orchard-NoteCommit-r") [] noteCommitR
  | ivkR : Site (bytes "z.cash:Orchard-CommitIvk-r") [] commitIvkR
  | merkle : Site (bytes "z.cash:SinsemillaQ") (bytes "z.cash:Orchard-MerkleCRH") merkleQ
  | note : Site (bytes "z.cash:SinsemillaQ") (bytes "z.cash:Orchard-NoteCommit-M") noteQ
  | ivk : Site (bytes "z.cash:SinsemillaQ") (bytes "z.cash:Orchard-CommitIvk-M") ivkQ
  | chunk (j : Fin 1024) : Site (bytes "z.cash:SinsemillaS") (le32 j) (S j)

theorem fixed {d m : List UInt8} {p : Point} (site : Site d m p) :
    hash d m = some p ∧ (hash d m).map encode = some (encode p) ∧
      p ≠ .identity ∧ Derives d m p := by
  have both : hash d m = some p ∧ p ≠ .identity := by
    cases site with
    | value => exact ⟨ledger.value, by decide⟩
    | randomness => exact ⟨ledger.randomness, by decide⟩
    | spend => exact ⟨ledger.spend, by decide⟩
    | k => exact ⟨ledger.k, by decide⟩
    | noteR => exact ⟨ledger.noteR, by decide⟩
    | ivkR => exact ⟨ledger.ivkR, by decide⟩
    | merkle => exact ⟨ledger.merkle, by decide⟩
    | note => exact ⟨ledger.note, by decide⟩
    | ivk => exact ⟨ledger.ivk, by decide⟩
    | chunk j => exact ⟨ledger.s j, S_ne_identity j⟩
  exact ⟨both.1, by rw [both.1]; rfl, both.2, hash_eq_some_iff.mp both.1⟩

end Zcash.Primitives.Pallas.GroupHash
