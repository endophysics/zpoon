import Zcash.Primitives.Ironwood.PostNu63

/-! Independent proof gate for the post-NU6.3 deployment. The caller derives
`Input` from the original occurrence and selects its revision from the validated
era and pool. No native observation, receipt, or caller-selected key enters here. -/
namespace Zcash.Validation.Historical.Ironwood.Local

open Zcash.Primitives.Ironwood Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (SourceProofLength)

/-- The selected key supports every positive count below the protocol limit.
The proof length is deliberately not a capability condition. -/
structure InDomain (b : Input) : Prop where
  revision : b.revision = .postNu63
  count : 0 < b.actions.length ∧ b.actions.length < 2 ^ 16
  rows : ∀ i ∈ b.actions, i.CircuitDomain .postNu63

instance (b : Input) : Decidable (InDomain b) :=
  decidable_of_iff
    (b.revision = .postNu63 ∧ (0 < b.actions.length ∧ b.actions.length < 2 ^ 16) ∧
      ∀ i ∈ b.actions, PublicInputs.CircuitDomain i .postNu63)
    ⟨fun ⟨r, c, d⟩ => ⟨r, c, d⟩, fun h => ⟨h.revision, h.count, h.rows⟩⟩

private theorem InDomain.supported {b : Input} (d : InDomain b)
    (len : SourceProofLength b.actions.length b.proof.size) : Supported b :=
  ⟨d.revision, d.count, len, d.rows⟩

private theorem domain_of_supported {b : Input} (h : Supported b) : InDomain b :=
  ⟨h.revision, h.count, h.domain⟩

/-- Legacy comparison admission includes the expected proof length, unlike
the local operation: a wrong length on a supported statement is invalid. -/
def supported? (b : Input) : Decidable (Supported b) :=
  letI : Decidable (SourceProofLength b.actions.length b.proof.size) :=
    inferInstanceAs (Decidable (b.proof.size = 2720 + 2272 * b.actions.length))
  decidable_of_iff (InDomain b ∧ SourceProofLength b.actions.length b.proof.size)
    ⟨fun ⟨h, len⟩ => h.supported len, fun h => ⟨domain_of_supported h, h.length⟩⟩

inductive Result where
  | unsupported | invalid | accepted
  deriving DecidableEq, Repr

/-- Complete local decision on typed inputs. Failure to execute this pure
operation (for example due to exhausted resources) is not any of its verdicts. -/
def check (b : Input) : Result :=
  if d : InDomain b then
    letI : Decidable (SourceProofLength b.actions.length b.proof.size) :=
      inferInstanceAs (Decidable (b.proof.size = 2720 + 2272 * b.actions.length))
    if len : SourceProofLength b.actions.length b.proof.size then
      if b.check (d.supported len) postNu63 then .accepted else .invalid
    else .invalid
  else .unsupported

theorem check_unsupported_iff {b : Input} : check b = .unsupported ↔ ¬ InDomain b := by
  unfold check
  split
  · rename_i d
    split
    · split <;> simp [d]
    · simp [d]
  · simp_all

theorem check_iff {b : Input} : check b = .accepted ↔ Supported b ∧ b.Accepted postNu63 := by
  unfold check
  split
  · rename_i d
    split
    · rename_i len
      have supported := d.supported len
      by_cases accept : b.check supported postNu63 = true
      · simp [accept, supported, (Input.check_iff supported postNu63).mp accept]
      · simp [accept, show ¬ b.Accepted postNu63 from fun h =>
          accept ((Input.check_iff supported postNu63).mpr h)]
    · rename_i noLength
      simp [show ¬ Supported b from fun h => noLength h.length]
  · rename_i unsupported
    simp [show ¬ Supported b from fun h => unsupported (domain_of_supported h)]

end Zcash.Validation.Historical.Ironwood.Local
