module

public import Zcash.Validation.Historical.SaplingGroth16.Comparison
import all Zcash.Validation.Historical.SaplingGroth16.Comparison
public import Zcash.Validation.Historical.RedJubjub.Composition
import all Zcash.Validation.Historical.RedJubjub.Composition

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span Cursor BytesSpec)
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization

private theorem compareList_member {verify : Verify valid ε} {projection jobs receipts xs job r}
    (ok : compareList verify projection jobs receipts = .ok xs) (paired : (job, r) ∈ jobs.zip receipts) :
    ∃ out, compareOne verify projection job r = .ok out := by
  induction jobs generalizing receipts xs with
  | nil => simp at paired
  | cons first jobs ih =>
    cases receipts with
    | nil => simp at paired
    | cons head tail =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at paired
      cases e : compareOne verify projection first head with
      | error err => simp [compareList, e, bind, Except.bind] at ok
      | ok v =>
        rcases paired with ⟨rfl, rfl⟩ | mem
        · exact ⟨v, e⟩
        · cases htail : compareList verify projection jobs tail with
          | error err => simp [compareList, e, htail, bind, Except.bind] at ok
          | ok ys => exact ih htail mem

/-- The gate cannot attribute a local failure to a substituted locator or
previous-output context, even when the native reply stops at that row. -/
theorem compareChecked_foreign {verify : Verify valid ε} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {index : Nat} {r : Receipt} (found : receipts[index]? = some r)
    (foreign : scope.prepared.jobs[index]? ≠ some r.job) :
    compareChecked verify scope receipts = .error .association := by
  unfold compareChecked
  split
  · rename_i ok
    exact (foreign (RedJubjub.scheduled_at ok found)).elim
  · rfl

/-- Proofs and signatures checked on the plan belonging to this precise
accepted source, receipt and ordered previous-output context. -/
structure Use (result : MixedBlockValidation.Accepted) (raw : ByteArray)
    (source : Occurrence) (receipt : Receipt) (checked : Inventory valid source) : Prop where
  signatureUse : RedJubjub.Use result raw source receipt checked.signatures

theorem useAt_of_comparison {verify : Verify valid ε} {scope : MixedBlockValidation.Prepared}
    {result : MixedBlockValidation.Accepted} {raw source receipt xs}
    (scopeEq : result.checked.scope = scope)
    (gate : compareChecked verify scope result.receipts = .ok xs)
    (original : source.Original result.prepared result.commitments.projection raw)
    (paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts)
    (shape : SourceReceiptShape result.prepared source.job receipt) :
    ∃ checked, Use result raw source receipt (valid := valid) checked := by
  have atPair : (source.job, receipt) ∈ scope.prepared.jobs.zip result.receipts := by
    simpa only [MixedBlockValidation.Accepted.prepared, scopeEq] using paired
  unfold compareChecked at gate
  split at gate
  case isFalse => contradiction
  obtain ⟨out, selected⟩ := compareList_member gate atPair
  have sel : select scope.commitments.projection source.job = some source := by
    simpa only [MixedBlockValidation.Accepted.commitments, scopeEq] using original.selected
  cases h : compareAssociated verify source receipt with
  | error err => simp [compareOne, sel, h, bind, Except.bind] at selected
  | ok c => exact ⟨c.val, ⟨original, paired, shape, c.property⟩⟩

namespace Use

variable {valid : ProofValidity} {result : MixedBlockValidation.Accepted} {raw : ByteArray}
  {source : Occurrence} {receipt : Receipt} {checked : Inventory valid source}

/-- The checked plan's indexed Spend proof is an exact slice of the original
block, not a byte string supplied as an observed SDK result. -/
theorem spendProof (use : Use result raw source receipt checked) {index : Nat} {i : SpendInputs}
    (found : checked.signatures.plan.spends[index]? = some i) :
    ∃ (proof : Span), source.component.spendProofs[index]? = some proof ∧ valid .spend i (proof.extract raw) := by
  obtain ⟨proof, hp, verified⟩ := checked.spends.atLeft found
  exact ⟨proof, hp, by simpa only [use.signatureUse.original.bytes] using verified⟩

/-- The checked plan's indexed Output proof, also for an output-only bundle. -/
theorem outputProof (use : Use result raw source receipt checked) {index : Nat} {i : OutputInputs}
    (found : checked.signatures.plan.outputs[index]? = some i) :
    ∃ (proof : Span), source.component.outputProofs[index]? = some proof ∧ valid .output i (proof.extract raw) := by
  obtain ⟨proof, hp, verified⟩ := checked.outputs.atLeft found
  exact ⟨proof, hp, by simpa only [use.signatureUse.original.bytes] using verified⟩

/-- Start from an original effect ordinal, not merely an index in a list of
successful proof checks. This identifies the original effect, proof and
signature, exact proof width and verified instance vector at that ordinal. -/
theorem originalSpend (use : Use result raw source receipt checked) {index : Nat} {view : WireV5.Spend.View}
    (found : source.component.spends[index]? = some view) :
    ∃ (i : SpendInputs) (proof signature : Span) (start next : Cursor),
      checked.signatures.plan.spends[index]? = some i ∧
      SpendSource RedJubjub.group (source.component.anchor.map Prod.fst) view i ∧
      source.component.spendProofs[index]? = some proof ∧ source.component.spendAuthSigs[index]? = some signature ∧
      BytesSpec WireV5.proofBytes start proof next ∧ start.bytes = raw ∧ valid .spend i (proof.extract raw) ∧
      Statement.RedJubjub.SpendValid RedJubjub.group RedJubjub.crypto i.rk checked.signatures.plan.message
        (signature.extract raw) := by
  obtain ⟨i, hi, related⟩ := checked.signatures.fields.spends.atLeft found
  obtain ⟨proof, signature, _, _, start, next, _, _, hp, hs, _, width, _, _, bytes, _⟩ :=
    Occurrence.spend_at use.signatureUse.original found
  obtain ⟨p, hfind, verified⟩ := use.spendProof hi
  obtain ⟨s, sfind, signed⟩ := use.signatureUse.spendSignature hi
  cases Option.some.inj (hfind.symm.trans hp)
  cases Option.some.inj (sfind.symm.trans hs)
  exact ⟨i, proof, signature, start, next, hi, related, hp, hs, width, bytes, verified, signed⟩

/-- Every original Output effect has its own checked proof, measured by
its source span rather than by equality of two serialized descriptions. -/
theorem originalOutput (use : Use result raw source receipt checked) {index : Nat} {view : WireV5.Output.View}
    (found : source.component.outputs[index]? = some view) :
    ∃ (i : OutputInputs) (proof : Span) (start next : Cursor),
      checked.signatures.plan.outputs[index]? = some i ∧ OutputSource RedJubjub.group view i ∧
      source.component.outputProofs[index]? = some proof ∧ BytesSpec WireV5.proofBytes start proof next ∧
      start.bytes = raw ∧ valid .output i (proof.extract raw) := by
  obtain ⟨i, hi, related⟩ := checked.signatures.fields.outputs.atLeft found
  obtain ⟨proof, _, _, start, next, hp, _, width, _, bytes⟩ := Occurrence.output_at use.signatureUse.original found
  obtain ⟨p, hfind, verified⟩ := use.outputProof hi
  cases Option.some.inj (hfind.symm.trans hp)
  exact ⟨i, proof, start, next, hi, related, hp, width, bytes, verified⟩

end Use
end Zcash.Validation.Historical.SaplingGroth16
