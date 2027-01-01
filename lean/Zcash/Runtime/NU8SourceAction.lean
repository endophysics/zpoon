import Zcash.Runtime.NU8SourceActionRows
import Zcash.Runtime.NU8SourceActionConsumption
import Zcash.Experimental.NU8.Acceptance.ActionLocal
import Zcash.Runtime.Historical.LocalOriginalGatesActionProof

namespace Zcash.Runtime.NU8SourceAction
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8 Acceptance LocalActionCheck Authorization.Shielded
open Zcash.Primitives.Ironwood (Supported)
open Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates (ProofEquation)
open MixedShielded (ActionCommitments ActionFold)
open NU8SelectedEvidence (ActionInput Material)

/-- The selected post-NU6.3 statement uses the pinned parameters and consumes
its complete proof span. This is a mathematical acceptance relation with an
explicit domain, not the result of the worker, decoder, or local checker. -/
def ProofValid (rows : List (List Hash32)) (bytes : ByteArray) : Prop :=
  ∃ inputs, Ironwood.encodedRows inputs = rows ∧
    let input : Zcash.Primitives.Ironwood.Input := ⟨.postNu63, inputs, bytes⟩
    Supported input ∧ ProofEquation input

private theorem check_of_equation {input : Zcash.Primitives.Ironwood.Input}
    (supported : Supported input) (equation : ProofEquation input) :
    LocalDecision.check input = .accepted :=
  equation.check ⟨supported.count, by simpa only [supported.revision] using supported.domain⟩
    (by simpa only [supported.revision, Zcash.Primitives.Ironwood.Selected.SpanLength] using supported.length)

def CallValid : Call → Prop
  | ⟨.aggregateProof, .proof rows bytes⟩ => ProofValid rows bytes
  | ⟨.actionSignature _, .signature key msg bytes⟩ =>
    Zcash.Primitives.RedPallas.Valid .spendAuth key.toWireBytes msg.val bytes
  | ⟨.binding, .signature key msg bytes⟩ =>
    Zcash.Primitives.RedPallas.Valid .binding key.toWireBytes msg.val bytes
  | _ => False

/-- Compatibility in the direction needed for completeness on each exact
Action role. Other primitive meanings (and the Sapling key selection) are
left untouched. -/
structure Compatibility (m : Meaning) (j : MixedShielded.Job) : Prop where
  group : m.group = Zcash.Primitives.Pallas.group
  proof : ∀ rows bytes, ProofValid rows bytes → m.shielded.meaning j ⟨.aggregateProof,.proof rows bytes⟩
  spend : ∀ i key msg bytes, m.shielded.meaning j ⟨.actionSignature i,.signature key msg bytes⟩ ↔
    Zcash.Primitives.RedPallas.Valid .spendAuth key.toWireBytes msg.val bytes
  binding : ∀ key msg bytes, m.shielded.meaning j ⟨.binding,.signature key msg bytes⟩ ↔
    Zcash.Primitives.RedPallas.Valid .binding key.toWireBytes msg.val bytes

private theorem ProofValid.localCheck {rows bytes} (h : ProofValid rows bytes) :
    LocalActionCheck.ValidCall LocalDecision.check ⟨.aggregateProof, .proof rows bytes⟩ := by
  obtain ⟨inputs, encoded, supported, equation⟩ := h
  exact ⟨inputs, encoded, check_of_equation supported equation⟩

theorem Compatibility.selected (keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (native : Meaning) {j : MixedShielded.Job} (pool : j.pool ≠ .sapling) :
    Compatibility (ActionLocal.meaning LocalDecision.check keys native) j := by
  constructor
  · rfl
  · intro rows bytes valid
    cases hp : j.pool with
    | sapling => exact (pool hp).elim
    | orchard | ironwood =>
      simpa only [ActionLocal.meaning, ActionLocal.primitives, MixedShielded.Primitives.meaning, hp]
        using valid.localCheck
  · intro i key msg bytes
    cases hp : j.pool with
    | sapling => exact (pool hp).elim
    | orchard | ironwood => simp [ActionLocal.meaning, ActionLocal.primitives, MixedShielded.Primitives.meaning, hp]
  · intro key msg bytes
    cases hp : j.pool with
    | sapling => exact (pool hp).elim
    | orchard | ironwood => simp [ActionLocal.meaning, ActionLocal.primitives, MixedShielded.Primitives.meaning, hp]

private theorem Compatibility.interpreted {m j c} (compatibility : Compatibility m j)
    (valid : CallValid c) : m.shielded.meaning j c := by
  obtain ⟨role, args⟩ := c
  cases role <;> cases args <;>
    first | exact compatibility.proof _ _ valid | exact (compatibility.spend _ _ _ _).mpr valid |
      exact (compatibility.binding _ _ _).mpr valid | contradiction

/-- Primitive validity on original physical call arguments. In particular,
the folded key is fixed by the commitments and signed balance, not selected
from the Binding signature or a returned receipt. -/
def SourceValid (j : MixedShielded.Job) : Prop :=
  ∃ key calls, SourceArguments.Layout j key calls ∧
    j.KeyFold Zcash.Primitives.Pallas.group key ∧ j.EphemeralMeaning ∧
    ∀ c ∈ calls, CallValid c

structure ValidAt (m : Meaning) (j : MixedShielded.Job) : Prop where
  encoding : JobEncoding j
  source : SourceValid j
  compatibility : Compatibility m j

/-- Construct the source contract for the configured local interpretation
without supplying any compatibility assumptions about that interpretation. -/
theorem ValidAt.concrete (keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (native : Meaning) {j} (encoding : JobEncoding j) (valid : SourceValid j) :
    ValidAt (ActionLocal.meaning LocalDecision.check keys native) j :=
  ⟨encoding, valid, .selected keys native encoding.nonSapling⟩

/-- The same independent equations also supply the non-local source
inventory used by the source transition, without any checker-success premise. -/
theorem ValidAt.primitive {m j} (h : ValidAt m j) : PrimitiveSource m j := by
  obtain ⟨key,calls,layout,fold,epks,valid⟩ := h.source
  exact ⟨key,calls,layout,by rwa [h.compatibility.group],epks,
    fun c mem => h.compatibility.interpreted (valid c mem)⟩

private theorem inputs_eq {a b : List PublicInputs}
    (h : Ironwood.encodedRows a = Ironwood.encodedRows b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Ironwood.encodedRows]
  | cons x a ih =>
    cases b with
    | nil => simp [Ironwood.encodedRows] at h
    | cons y b =>
      injection h with row rows
      exact congrArg₂ List.cons (Ironwood.input_eq_of_encoded row) (ih rows)

private theorem points_eq {raws : List Hash32} {a b : List Point}
    (ha : ActionCommitments raws a) (hb : ActionCommitments raws b) : a = b := by
  induction raws generalizing a b with
  | nil => cases a <;> cases b <;> simp_all [ActionCommitments]
  | cons w raws ih =>
    cases a with
    | nil => contradiction
    | cons a as =>
      cases b with
      | nil => contradiction
      | cons b bs =>
        exact congrArg₂ List.cons (Zcash.Primitives.Pallas.representation_injective
          (ha.1.trans hb.1.symm)) (ih ha.2 hb.2)

private theorem fold_key {g raws balance k₁ k₂}
    (a : ActionFold g raws balance k₁) (b : ActionFold g raws balance k₂) : k₁ = k₂ := by
  obtain ⟨ps, hps, rfl⟩ := a
  obtain ⟨qs, hqs, rfl⟩ := b
  rw [points_eq hps hqs]

private theorem key_eq {j site key} {p : Prepared site} (selected : select j = .ok (some site))
    (encoding : JobEncoding j) (original : j.KeyFold Zcash.Primitives.Pallas.group key) :
    p.bindingPoint.representation = key := by
  have actual := prepared_keyFold p selected
  cases j with
  | old r pool =>
    cases pool with
    | sapling => contradiction
    | orchard | ironwood =>
      simp only [MixedShielded.Job.KeyFold] at original actual
      split at original <;> rename_i region
      · contradiction
      · rw [region] at actual
        dsimp only at actual
        split at original <;> rename_i tail
        · contradiction
        · rw [tail] at actual
          exact fold_key actual original
  | modern j =>
    cases atBundle : j.bundle with
    | sapling => simp [JobEncoding, atBundle] at encoding
    | protocol b =>
      simp only [MixedShielded.Job.KeyFold, atBundle] at original actual
      exact fold_key actual original

private theorem modern_pos {b key calls} (layout : SourceArguments.modernAction b key calls)
    (valid : ∀ c ∈ calls, CallValid c) : 0 < b.actions.length := by
  obtain ⟨flags,rows,_,_,matrix,_,rfl⟩ := layout
  have len := actionRowsValid_length matrix
  have proof := valid ⟨.aggregateProof,.proof rows (Ironwood.proofBytes b)⟩ (by
    simp [ActionPlan.callsWith, Ironwood.proofBytes])
  obtain ⟨inputs, encoded, supported, _⟩ := proof
  have inputLen : inputs.length = rows.length := by simpa [Ironwood.encodedRows] using congrArg List.length encoded
  have pos := supported.count.1
  change 0 < inputs.length at pos
  omega

private theorem prepareJob {j key calls} (encoding : JobEncoding j)
    (layout : SourceArguments.Layout j key calls) (epks : j.EphemeralMeaning)
    (valid : ∀ c ∈ calls, CallValid c) :
    ∃ (s : Site) (p : Prepared s), select j = .ok (some s) ∧
      LocalActionCheck.prepare s = .ok p ∧ preparedCalls p key = calls := by
  cases j with
  | old r pool =>
    cases pool with
    | sapling => contradiction
    | orchard =>
      obtain ⟨p, decoded, same⟩ := oldLayout (iron := false) layout (fun c hit => by
        change r.view.region .orchard = some c at hit
        simpa [MixedShielded.Job.EphemeralMeaning, hit] using epks)
      exact ⟨_,p,rfl,decoded,same⟩
    | ironwood =>
      obtain ⟨p, decoded, same⟩ := oldLayout (iron := true) layout (fun c hit => by
        change r.view.region .ironwood = some c at hit
        simpa [MixedShielded.Job.EphemeralMeaning, hit] using epks)
      exact ⟨_,p,rfl,decoded,same⟩
  | modern j =>
    cases atBundle : j.bundle with
    | sapling => simp [JobEncoding, atBundle] at encoding
    | protocol b =>
      simp only [JobEncoding, SourceArguments.Layout, MixedShielded.Job.EphemeralMeaning, atBundle] at encoding layout epks
      obtain ⟨p, decoded, same⟩ := modernLayout atBundle encoding layout epks (modern_pos layout valid)
      exact ⟨_,p,by simp [select, atBundle],decoded,same⟩

/-- The exact Action evidence needed by the selected worker, on the reached
job. All executable success equations are consequences of the source
representations and primitive equations above. -/
theorem ValidAt.realize {m j} (h : ValidAt m j) (owner : Owner) :
    ∃ x : ActionInput LocalDecision.check j,
      Material m j x.prepared.bindingPoint.representation (x.residual owner).calls := by
  obtain ⟨key,calls,layout,fold,epks,valid⟩ := h.source
  obtain ⟨s,p,selected,decoded,same⟩ := prepareJob h.encoding layout epks valid
  have keyAt := key_eq (p := p) selected h.encoding fold
  have all : ∀ c ∈ preparedCalls p p.bindingPoint.representation, CallValid c := by
    rw [keyAt, same]
    exact valid
  have proof : LocalDecision.check p.input = .accepted := by
    have proved := all ⟨.aggregateProof, .proof (Ironwood.encodedRows p.input.actions) p.input.proof⟩ (by
      simp [preparedCalls])
    obtain ⟨inputs, encoded, supported, equation⟩ := proved
    have eq := inputs_eq encoded
    subst inputs
    have exactInput : (⟨.postNu63, p.input.actions, p.input.proof⟩ : Zcash.Primitives.Ironwood.Input) =
        p.input := by rw [p.inputAt]
    exact exactInput ▸ check_of_equation supported equation
  have binding : ValidBinding (p.wire.bindingCall p.bindingPoint.representation) := by
    have signed := all (p.wire.bindingCall p.bindingPoint.representation) (by simp [preparedCalls])
    exact (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mpr signed
  have spends : ∀ a ∈ p.wire.actions, Zcash.Primitives.RedPallas.verify .spendAuth
      a.effect.rk.toWireBytes a.message.val (a.signature.extract a.raw) = true := by
    intro a mem
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
    have signed := all (a.spendCall i) (by
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(a,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)
    exact (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mpr signed
  let x : ActionInput LocalDecision.check j := ⟨s,selected,p,decoded,proof,spends,binding⟩
  have exactCalls : (x.residual owner).calls = calls := by
    change preparedCalls p p.bindingPoint.representation = calls
    rw [keyAt, same]
  refine ⟨x, ⟨?_, ?_, ?_⟩⟩
  · rw [exactCalls]
    exact keyAt.symm ▸ layout
  · exact keyAt.symm ▸ (h.compatibility.group.symm ▸ fold)
  · intro c mem
    rw [exactCalls] at mem
    exact h.compatibility.interpreted (valid c mem)

/-- Run the actual individual gate with its live owner; neither a different
checker nor a result from another occurrence can supply this evidence. -/
theorem ValidAt.run {m j} (h : ValidAt m j) (owner : Owner) :
    ∃ x : ActionInput LocalDecision.check j,
      Material m j x.prepared.bindingPoint.representation (x.residual owner).calls ∧
      LocalActionCheck.run LocalDecision.check owner j = .ok (some (x.evidence owner)) := by
  obtain ⟨x, material⟩ := h.realize owner
  exact ⟨x, material, x.run owner⟩

end Zcash.Runtime.NU8SourceAction
