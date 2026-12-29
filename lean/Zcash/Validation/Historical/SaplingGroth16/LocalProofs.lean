module

public import Zcash.Primitives.Groth16.Verifier
public import Zcash.Validation.Historical.SaplingGroth16.Local
public import Zcash.Chain.Historical.SaplingCircuitBalance
public import Zcash.Validation.Historical.SaplingV4Meaning

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization (Plan Rows Witnesses Ordered)
open SaplingCircuit

/-- Apply the independent ZIP 243 source specification using the original
wire grammar already established by preparation. -/
theorem V4Inventory.sourcePlan {keys : Keys} {source : SaplingV4.Occurrence} (checked : V4Inventory keys source)
    (wire : Zcash.Transaction.V4.ViewWireSpec source.transaction.cursor source.transaction source.transaction.next) :
    SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash source checked.plan :=
  ⟨checked.fields, (SaplingV4.message_iff wire).mp checked.message⟩

/-- The extractor is indexed by the exact verification site: the complete
prepared job, original bytes and views, and the derived verification plan.
No observed native batch or fabricated receipt is part of this transcript. -/
inductive LocalTranscript where
  | v4 (source : SaplingV4.Occurrence) (plan : Plan)
  | modern (source : SaplingAuthorization.Occurrence) (plan : Plan)

namespace LocalSite

@[inline] def transcript : LocalSite keys → LocalTranscript
  | .v4 source checked => .v4 source checked.plan
  | .modern source checked => .modern source checked.signatures.plan

@[inline] def view : LocalSite keys → Zcash.Transaction.Supported.View
  | .v4 source _ => .v4 source.transaction
  | .modern source _ => source.transaction.supported

@[inline] def balance : LocalSite keys → Int
  | .v4 source _ => source.balance
  | .modern source _ => source.balance

@[inline] def proofBytes : LocalSite keys → ProofBytes
  | .v4 source _ => source.circuitProofBytes
  | .modern source _ => source.circuitProofBytes

def Original (scope : MixedBlockValidation.Prepared) (raw : ByteArray) : LocalSite keys → Prop
  | .v4 source _ => source.Original scope.prepared scope.commitments.projection raw
  | .modern source _ => source.Original scope.prepared scope.commitments.projection raw

/-- The selected message, with ZIP-243's original branch/context on V4 and
the authorized bundle digest on the actual prepared V5/V6 context. -/
def Message : LocalSite keys → Prop
  | .v4 source checked => Zcash.Transaction.SignatureDigest.V4.DigestSpec Blake2b256.hash
      source.transaction source.context checked.plan.message
  | .modern source checked => source.transaction.CommonMessage Blake2b256.hash
      source.job.previousOutputs checked.signatures.plan.message

theorem originalMessage (site : LocalSite keys) {scope raw} (original : site.Original scope raw) : site.Message := by
  cases site with
  | v4 source checked => exact (checked.sourcePlan (SaplingV4.Occurrence.Original.wire original)).message
  | modern source checked =>
    obtain ⟨tree, built, eq⟩ := checked.signatures.message
    change source.transaction.CommonMessage Blake2b256.hash source.job.previousOutputs checked.signatures.plan.message
    rw [← eq]
    exact SaplingAuthorization.signingTree_sound (SaplingAuthorization.Occurrence.Original.wire original) built

def BindingValid : LocalSite keys → Prop
  | .v4 source checked => SaplingV4.BindingValid source.policy Coordinates.group RedJubjub.crypto
      checked.plan.bindingKey checked.plan.message source.bindingSignature
  | .modern source checked => RedJubjub.Binding source checked.signatures.plan

theorem bindingValid (site : LocalSite keys) : site.BindingValid := by
  cases site with
  | v4 _ checked => exact checked.binding
  | modern _ checked => exact checked.signatures.binding

/-- Equations are indexed by the original proof slice, including equal-valued
slices at different indices. The range of the index is the checked input list. -/
theorem spendEquation (site : LocalSite keys) {index : Nat} {inputs : SpendInputs}
    (found : site.plan.spends[index]? = some inputs) :
    ∃ bytes, site.proofBytes.spends index = some bytes ∧ Groth16.SaplingProofEquation (keys.get .spend) inputs bytes := by
  cases site with
  | v4 source checked =>
    obtain ⟨span, atSpan, valid⟩ := checked.spendProofs.atLeft found
    have read := congrArg (Option.map (·.extract source.transaction.bytes)) atSpan
    exact ⟨span.extract source.transaction.bytes, by
      simpa only [proofBytes, SaplingV4.Occurrence.circuitProofBytes, List.getElem?_map,
        Option.map_map, Function.comp_def, Option.map_some] using read, Groth16.checkSaplingProof_iff.mp valid⟩
  | modern source checked =>
    obtain ⟨span, atSpan, valid⟩ := checked.spends.atLeft found
    exact ⟨span.extract source.transaction.bytes,
      by simp [proofBytes, SaplingAuthorization.Occurrence.circuitProofBytes, atSpan], Groth16.checkSaplingProof_iff.mp valid⟩

theorem outputEquation (site : LocalSite keys) {index : Nat} {inputs : OutputInputs}
    (found : site.plan.outputs[index]? = some inputs) :
    ∃ bytes, site.proofBytes.outputs index = some bytes ∧ Groth16.SaplingProofEquation (keys.get .output) inputs bytes := by
  cases site with
  | v4 source checked =>
    obtain ⟨span, atSpan, valid⟩ := checked.outputProofs.atLeft found
    have read := congrArg (Option.map (·.extract source.transaction.bytes)) atSpan
    exact ⟨span.extract source.transaction.bytes, by
      simpa only [proofBytes, SaplingV4.Occurrence.circuitProofBytes, List.getElem?_map,
        Option.map_map, Function.comp_def, Option.map_some] using read, Groth16.checkSaplingProof_iff.mp valid⟩
  | modern source checked =>
    obtain ⟨span, atSpan, valid⟩ := checked.outputs.atLeft found
    exact ⟨span.extract source.transaction.bytes,
      by simp [proofBytes, SaplingAuthorization.Occurrence.circuitProofBytes, atSpan], Groth16.checkSaplingProof_iff.mp valid⟩

/-- Exact SpendAuth bytes and role, including the V4 deployment's own policy. -/
def SpendSigned (site : LocalSite keys) (index : Nat) (i : SpendInputs) (signature : ByteArray) : Prop :=
  match site with
  | .v4 source checked => ∃ row, source.transaction.spends[index]? = some row ∧
      signature = row.spendAuthSigSpan.extract source.transaction.bytes ∧
      SaplingV4.SpendValid source.policy Coordinates.group RedJubjub.crypto i.rk checked.plan.message signature
  | .modern source checked => ∃ span, source.component.spendAuthSigs[index]? = some span ∧
      signature = span.extract source.transaction.bytes ∧
      Statement.RedJubjub.SpendValid Coordinates.group RedJubjub.crypto i.rk checked.signatures.plan.message signature

theorem spendSigned (site : LocalSite keys) {index : Nat} {i : SpendInputs}
    (found : site.plan.spends[index]? = some i) : ∃ signature, site.SpendSigned index i signature := by
  cases site with
  | v4 source checked =>
    obtain ⟨row, atRow, valid⟩ := checked.spendSignatures.atIndex found
    exact ⟨_, row, atRow, rfl, valid⟩
  | modern source checked =>
    obtain ⟨span, atSpan, valid⟩ := checked.signatures.spends.atLeft found
    exact ⟨_, span, atSpan, rfl, valid⟩

theorem checkedRows {system : ProofSystem} {selection : Selection system} (site : LocalSite keys)
    (equation : ∀ (kind : SaplingCircuitKind) (inputs : kind.Inputs) bytes,
      Groth16.SaplingProofEquation (keys.get kind) inputs bytes → selection.Checked kind inputs bytes) :
    CheckedRows selection site.plan site.proofBytes := by
  constructor
  · intro index i found
    obtain ⟨bytes, exactBytes, valid⟩ := site.spendEquation found
    exact ⟨bytes, exactBytes, equation .spend i bytes valid⟩
  · intro index i found
    obtain ⟨bytes, exactBytes, valid⟩ := site.outputEquation found
    exact ⟨bytes, exactBytes, equation .output i bytes valid⟩

/-- Input domains follow from the admitted original points, not from an
extractor that can choose or replace their public coordinates. -/
theorem ordered {artifact} (site : LocalSite keys) (c : Correspondence artifact) {a}
    (satisfied : SatisfiedRows artifact site.plan a) :
    Ordered Coordinates.group Concrete.primitives site.plan (c.project a) := by
  apply satisfied.ordered c
  · intro i mem
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    cases site with
    | v4 _ checked =>
      obtain ⟨_, _, r⟩ := checked.fields.spends.atIndex found
      exact ⟨r.cv.valid, r.rk.valid⟩
    | modern _ checked =>
      obtain ⟨_, _, r⟩ := checked.signatures.fields.spends.atIndex found
      exact ⟨r.cv.valid, r.rk.valid⟩
  · intro i mem
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    cases site with
    | v4 _ checked =>
      obtain ⟨_, _, r⟩ := checked.fields.outputs.atIndex found
      exact ⟨r.cv.valid, r.ephemeral.valid⟩
    | modern _ checked =>
      obtain ⟨_, _, r⟩ := checked.signatures.fields.outputs.atIndex found
      exact ⟨r.cv.valid, r.ephemeral.valid⟩

theorem bindingResidual (site : LocalSite keys) {w}
    (inventory : Ordered Coordinates.group Concrete.primitives site.plan w) :
    site.plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs site.balance)
      (totalRandomness w.spends w.outputs) := by
  cases site with
  | v4 source checked =>
    change Ordered Coordinates.group Concrete.primitives checked.plan w at inventory
    change checked.plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs source.balance)
      (totalRandomness w.spends w.outputs)
    rw [checked.fields.binding, inventory.openings.1, inventory.openings.2, bindingKey_residual Jubjub.laws]
  | modern source checked =>
    change Ordered Coordinates.group Concrete.primitives checked.signatures.plan w at inventory
    change checked.signatures.plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs source.balance)
      (totalRandomness w.spends w.outputs)
    rw [checked.signatures.fields.binding, inventory.openings.1, inventory.openings.2, bindingKey_residual Jubjub.laws]

/-- The conditional binding opening and exclusion of inconsistent openings
are scoped to the same assignment return as proof extraction. -/
structure BalanceSecurity {artifact} (site : LocalSite keys) (c : Correspondence artifact)
    (r : BalanceReturns LocalTranscript) : Prop where
  binding : site.BindingValid → ∃ k, r.binding site.transcript = some k ∧
    Coordinates.group.scale 8 site.plan.bindingKey =
      Coordinates.group.scale 8 (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)
  pair : ∀ a k, r.assignments site.transcript = some a → r.binding site.transcript = some k →
    r.paired site.transcript (c.project a) k
  noEquivocation : ∀ a k, r.assignments site.transcript = some a → r.binding site.transcript = some k →
    r.paired site.transcript (c.project a) k →
    ¬ DistinctValueOpenings Coordinates.group site.plan.bindingKey
      (residual (c.project a).spends (c.project a).outputs site.balance)
      (totalRandomness (c.project a).spends (c.project a).outputs) k

/-- The verification inventory gives the key residual and the original
integer balance after scoped extraction and opening assumptions. No
signature or proof soundness of a native operation occurs in this theorem. -/
theorem balance_of_extraction {system : ProofSystem} {sel : Selection system} (site : LocalSite keys)
    {scope raw} (original : site.Original scope raw) (c : Correspondence sel.artifact) (setup : sel.Setup)
    {r : BalanceReturns LocalTranscript} (security : site.BalanceSecurity c r)
    (extract : ProofExtraction sel r.assignments site.transcript site.plan site.proofBytes)
    (checks : CheckedRows sel site.plan site.proofBytes) :
    ∃ a, r.assignments site.transcript = some a ∧ SatisfiedRows sel.artifact site.plan a ∧
      Ordered Coordinates.group Concrete.primitives site.plan (c.project a) ∧ site.balance = (c.project a).net := by
  obtain ⟨a, returned, sat⟩ := extract setup checks
  have ordered := site.ordered c sat
  have key := site.bindingResidual ordered
  obtain ⟨k, atK, cleared⟩ := security.binding site.bindingValid
  have modular : residual (c.project a).spends (c.project a).outputs site.balance % (jubjubR : Int) = 0 := by
    by_contra nonzero
    exact security.noEquivocation a k returned atK (security.pair a k returned atK)
      (distinctOpenings_of_nonzero Jubjub.laws _ _ _ _ key k cleared nonzero)
  have ranges : (c.project a).spends.length < 2^64 ∧ (c.project a).outputs.length < 2^64 ∧ SignedBalance site.balance := by
    cases site with
    | v4 source checked =>
      change Ordered Coordinates.group Concrete.primitives checked.plan (c.project a) at ordered
      obtain ⟨spends, outputs, signed⟩ := SaplingV4.Occurrence.Original.ranges original
      rw [checked.fields.spends.lengths, ordered.spends.lengths] at spends
      rw [checked.fields.outputs.lengths, ordered.outputs.lengths] at outputs
      exact ⟨spends, outputs, signed⟩
    | modern source checked =>
      exact SaplingAuthorization.Occurrence.Original.ranges original
        ⟨checked.signatures.fields, (LocalSite.modern source checked).originalMessage original⟩ ordered
  have zero := residual_eq_zero_of_mod _ _ _ ranges.1 ranges.2.1 ranges.2.2 modular
  exact ⟨a, returned, sat, ordered, (Int.sub_eq_zero.mp zero).symm⟩

end LocalSite

theorem LocalChecked.atJob {keys scope} (checked : LocalChecked keys scope) {job : Job}
    (member : job ∈ scope.prepared.jobs) (kind : job.kind = .sapling) :
    ∃ (i : Nat) (site : LocalSite keys), checked.sites[i]? = some site ∧ site.Selected scope job := by
  have filtered : job ∈ scope.prepared.jobs.filter (fun j => j.kind == .sapling) :=
    List.mem_filter.mpr ⟨member, by rw [kind]; rfl⟩
  obtain ⟨i, found⟩ := List.getElem?_of_mem filtered
  obtain ⟨site, atSite, selecting⟩ := checked.selected.atLeft found
  exact ⟨i, site, atSite, selecting⟩

theorem LocalChecked.atSite {keys scope} (checked : LocalChecked keys scope) {i : Nat} {site : LocalSite keys}
    (found : checked.sites[i]? = some site) :
    ∃ (job : Job), (scope.prepared.jobs.filter fun j => j.kind == .sapling)[i]? = some job ∧
      site.Selected scope job :=
  checked.selected.atIndex found

end Zcash.Validation.Historical.SaplingGroth16
