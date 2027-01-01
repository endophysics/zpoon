import Zcash.Runtime.NU8SourceActionOriginal
import Zcash.Runtime.NU8SourceActionConsumption
import Zcash.Experimental.NU8.Acceptance.ActionLocal
import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Coverage
import Zcash.Runtime.Historical.LocalOriginalGatesActionProof

namespace Zcash.Runtime.NU8SourceAction
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8 Acceptance LocalActionCheck Authorization.Shielded
open Zcash.Primitives.Ironwood (Supported)
open Zcash.Pools.Orchard.Historical (SourceProofLength)
open Zcash.Validation.Historical.ActionAuthorization (ActionUse SourceRows)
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

/-- Internal call-level inventory derived from `OriginalSource`. The folded
key and full layout are exposed for the existing checker correspondence. -/
def SourceValid (j : MixedShielded.Job) : Prop :=
  ∃ key calls, SourceArguments.Layout j key calls ∧
    j.KeyFold Zcash.Primitives.Pallas.group key ∧ j.EphemeralMeaning ∧
    ∀ c ∈ calls, CallValid c

/-- The selected V7 equations over typed inputs and the original signing
sites. Signature indices belong to the bundle, while messages are per site. -/
structure ModernEquations (b : ActionPlan) (inputs : List PublicInputs) : Prop where
  proof : ProofEquation ⟨.postNu63, inputs, Ironwood.proofBytes b⟩
  spend : ∀ (i : Nat) a, b.actions[i]? = some a →
    Zcash.Primitives.RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature
  binding : Zcash.Primitives.RedPallas.Valid .binding
    (sourceBindingKey inputs b.source.owner.balance).toWireBytes b.binding.message.val b.binding.signature

/-- The selected V5/V6 equations read the original proof and signature spans
and share the mixed transaction's resolved message. -/
structure HistoricalEquations (r : MixedShielded.OldRow) (c : Zcash.Pools.Orchard.WireV5.View)
    (t : Zcash.Pools.Orchard.WireV5.Tail.View) (uses : List ActionUse) : Prop where
  proof : ProofEquation ⟨.postNu63, uses.map ActionUse.inputs, t.proof.extract r.view.bytes⟩
  spend : ∀ (i : Nat) a sig, c.actions[i]? = some a → t.actionSigs[i]? = some sig →
    Zcash.Primitives.RedPallas.Valid .spendAuth a.rk.toWireBytes r.message.val (sig.extract r.view.bytes)
  binding : Zcash.Primitives.RedPallas.Valid .binding
    (sourceBindingKey (uses.map ActionUse.inputs) t.balance).toWireBytes r.message.val
    (t.bindingSig.extract r.view.bytes)

/-- Source-facing Action contract. The original job fixes the pool, message
context and proof/signature spans. Only represented rows, byte-format facts
and mathematical verification equations are inputs; no layout or checker
success is required. -/
inductive OriginalSource : MixedShielded.Job → Prop where
  | old {r iron c t anchor uses}
      (region : r.view.region (if iron then .ironwood else .orchard) = some c)
      (tail : c.tail = some t) (atAnchor : decodeBase t.anchor = some anchor)
      (flags : t.flags.toNat < (if iron then 8 else 4))
      (count : 0 < c.actions.length ∧ c.actions.length < 65536)
      (rows : SourceRows anchor t.flags (some (oldRestriction iron t.flags)) c.actions t.actionSigs uses)
      (span : SourceProofLength c.actions.length (t.proof.extract r.view.bytes).size)
      (equations : HistoricalEquations r c t uses) :
      OriginalSource (.old r (if iron then .ironwood else .orchard))
  | modern {j b flags inputs} (atBundle : j.bundle = .protocol b) (encoding : VariantZero b)
      (atFlags : b.source.body.effects.flags = some flags)
      (shape : Zcash.Transaction.V7.Shielded.Protocol.FlagsShape b.pool flags)
      (count : 0 < b.actions.length ∧ b.actions.length < 65536)
      (rows : OrderedActions (Ironwood.RowSource b flags) b.actions inputs)
      (epks : MixedShielded.ActionEphemerals (b.actions.map (·.effect.ephemeralKey)))
      (span : SourceProofLength b.actions.length (Ironwood.proofBytes b).size)
      (equations : ModernEquations b inputs) : OriginalSource (.modern j)

open Zcash.Transaction.Digest.V7 Zcash.Transaction.V7.Shielded in
/-- For an original V7 bundle already in the independent signing inventory,
read its variant bytes, count and full proof extent from that inventory and
its physical wire. Only the canonical rows and verification equations are new. -/
theorem OriginalSource.modern_of_planned {profile request plan ordinal occurrence resolved view roots signed bs b flags inputs}
    (planned : Authorization.Shielded.Planned profile request plan ordinal occurrence resolved view roots signed bs)
    (member : Bundle.protocol b ∈ bs) (atFlags : b.source.body.effects.flags = some flags)
    (rows : OrderedActions (Ironwood.RowSource b flags) b.actions inputs)
    (epks : MixedShielded.ActionEphemerals (b.actions.map (·.effect.ephemeralKey)))
    (equations : ModernEquations b inputs) :
    OriginalSource (.modern (job request.parent.economics.cut signed (.protocol b))) := by
  have src := Ironwood.planSource_of_planned planned member
  obtain ⟨_, _, wire⟩ := src.envelopeWire
  have key := (src.owner.records wire).2.2.1
  have info (u : SignedSite) (hit : u ∈ (Bundle.protocol b).signed) :
      u.site.record.info.extract u.site.owner.authCursor.bytes = ByteArray.mk #[0] := by
    have inSites : u.site ∈ (bs.flatMap Bundle.signed).map SignedSite.site :=
      List.mem_map.mpr ⟨u, List.mem_flatMap.mpr ⟨_, member, hit⟩, rfl⟩
    rw [planned.inventory.sites] at inSites
    have reached : shieldedSite u.site ∈ Zcash.Transaction.Digest.V7.inventory view := by
      rw [inventory_split]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, inSites, rfl⟩)
    obtain ⟨n, index⟩ := List.mem_iff_getElem?.mp reached
    have all := planned.bound.computation.all_sites (coins := Coins.signingCoins resolved) (by
      simp only [Coins.signingQuery, planned.bound.selection])
    simp only [planned.bound.view, Coins.signingQuery, planned.bound.ordinal] at all
    exact (all.2.2 n _ index).1
  have shape := src.wire.2.1.2
  rw [atFlags] at shape
  refine .modern rfl ⟨congrArg (·.typeId) key, congrArg (·.variant) key, ?_, ?_⟩
    atFlags shape src.count rows epks src.proofLength equations
  · intro a hit
    exact info a.auth (List.mem_append_left _ (List.mem_map.mpr ⟨a, hit, rfl⟩))
  · exact info b.binding (List.mem_append_right _ List.mem_cons_self)

theorem OriginalSource.encoding {j} (h : OriginalSource j) : JobEncoding j := by
  cases h with
  | @old _ iron => cases iron <;> trivial
  | modern atBundle encoding => simpa [JobEncoding, atBundle] using encoding

private theorem modernCallsValid {b inputs} (valid : ModernEquations b inputs)
    (supported : Supported ⟨.postNu63, inputs, Ironwood.proofBytes b⟩) :
    ∀ c ∈ b.callsWith (Ironwood.encodedRows inputs) (sourceBindingKey inputs b.source.owner.balance),
      CallValid c := by
  intro c mem
  rw [ActionPlan.callsWith, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | spends | binding
  · exact ⟨inputs, rfl, supported, valid.proof⟩
  · obtain ⟨⟨a,i⟩, hit, rfl⟩ := List.mem_map.mp spends
    exact valid.spend i a (List.mk_mem_zipIdx_iff_getElem?.mp hit)
  · rcases List.mem_singleton.mp binding with rfl
    exact valid.binding

private theorem historicalCallsValid {r c t uses} (valid : HistoricalEquations r c t uses)
    (supported : Supported ⟨.postNu63, uses.map ActionUse.inputs, t.proof.extract r.view.bytes⟩) :
    ∀ call ∈ historicalCalls r c t uses, CallValid call := by
  intro call mem
  rw [historicalCalls, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | spends | binding
  · exact ⟨uses.map ActionUse.inputs, rfl, supported, valid.proof⟩
  · obtain ⟨⟨⟨a,sig⟩,i⟩, hit, rfl⟩ := List.mem_map.mp spends
    have indexed := List.mk_mem_zipIdx_iff_getElem?.mp hit
    simp only [List.zip, List.getElem?_zipWith] at indexed
    cases atAction : c.actions[i]? <;> cases atSig : t.actionSigs[i]? <;>
      simp only [atAction, atSig, Option.some.injEq, Prod.mk.injEq] at indexed
    · contradiction
    · contradiction
    · contradiction
    · obtain ⟨rfl,rfl⟩ := indexed
      exact valid.spend i _ _ atAction atSig
  · rcases List.mem_singleton.mp binding with rfl
    exact valid.binding

/-- Construct the source inventory before any Action decoder, checker or
worker runs. This also fixes the binding key to the same typed row vector. -/
theorem OriginalSource.sourceValid {j} (h : OriginalSource j) : SourceValid j := by
  cases h with
  | @old r iron c t anchor uses region tail atAnchor flags count rows span equations =>
    obtain ⟨_, cv, epks⟩ := oldMatrix atAnchor rows
    have len := rows.lengths.1
    have supported : Supported ⟨.postNu63, uses.map ActionUse.inputs, t.proof.extract r.view.bytes⟩ := by
      refine ⟨rfl, by simpa [len] using count, by simpa [len] using span, ?_⟩
      intro input mem
      obtain ⟨u, hit, rfl⟩ := List.mem_map.mp mem
      obtain ⟨n, atUse⟩ := List.mem_iff_getElem?.mp hit
      obtain ⟨_,_,_,_,src⟩ := rows.atIndex atUse
      simp [PublicInputs.CircuitDomain, src.crossAddress]
    have valid := historicalCallsValid equations supported
    have layout := oldLayout_of_source region tail atAnchor flags count rows
    have fold : ActionFold Zcash.Primitives.Pallas.group (c.actions.map (·.cv)) t.balance
        (sourceBindingKey (uses.map ActionUse.inputs) t.balance) :=
      ⟨uses.map (·.inputs.cv), cv, by simp [sourceBindingKey, List.map_map, Function.comp_def]⟩
    cases iron <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at region <;>
      exact ⟨_, _, layout,
        by simpa [MixedShielded.Job.KeyFold, region, tail] using fold,
        by simpa [MixedShielded.Job.EphemeralMeaning, region] using epks, valid⟩
  | @modern j b flags inputs atBundle _ atFlags shape count rows epks span equations =>
    let m : Ironwood.Matrix b flags b.actions (Ironwood.encodedRows inputs) := ⟨inputs, rows, rfl⟩
    have supported : Supported ⟨.postNu63, inputs, Ironwood.proofBytes b⟩ :=
      ⟨rfl, rows.length_eq ▸ count, rows.length_eq ▸ span, m.domain⟩
    have layout := modernLayout_of_source atFlags shape rows
    refine ⟨_, _, by simpa [SourceArguments.Layout, atBundle] using layout, ?_,
      by simpa [MixedShielded.Job.EphemeralMeaning, atBundle] using epks,
      modernCallsValid equations supported⟩
    simp only [MixedShielded.Job.KeyFold, atBundle]
    exact ⟨inputs.map (·.cv), (modernMatrix rows).2, rfl⟩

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

/-- Apply the selected interpretation directly to the independent source
contract. No compatibility or layout premise is added by the facade. -/
theorem OriginalSource.selected (keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (native : Meaning) {j} (h : OriginalSource j) :
    ValidAt (ActionLocal.meaning LocalDecision.check keys native) j :=
  ValidAt.concrete keys native h.encoding h.sourceValid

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

/-- Realize an original source occurrence at the actual individual gate. -/
theorem OriginalSource.run (keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (native : Meaning) {j} (h : OriginalSource j) (owner : Owner) :
    ∃ x : ActionInput LocalDecision.check j,
      Material (ActionLocal.meaning LocalDecision.check keys native) j
        x.prepared.bindingPoint.representation (x.residual owner).calls ∧
      LocalActionCheck.run LocalDecision.check owner j = .ok (some (x.evidence owner)) :=
  (h.selected keys native).run owner

-- A mixed V5/V6/V7 source schedule supplies the actual individual gate at
-- each physical job position, without a manually supplied prepared input.
example (p : Policy.Prepared) (old5 old6 : MixedShielded.OldRow)
    (tx5 : Zcash.Transaction.V5.View) (tx6 : Zcash.Transaction.V6.View)
    (modern : Authorization.Shielded.Job) (native : Meaning) (session : Nat)
    (h5 : OriginalSource (.old {old5 with view := .v5 tx5, pools := [.orchard]} .orchard))
    (h6 : OriginalSource (.old {old6 with view := .v6 tx6, pools := [.ironwood]} .ironwood))
    (h7 : OriginalSource (.modern modern)) :
    let r5 := {old5 with view := .v5 tx5, pools := [.orchard]}
    let r6 := {old6 with view := .v6 tx6, pools := [.ironwood]}
    let plan : MixedShielded.Plan := ⟨p, [.old r5, .old r6, .modern [modern]]⟩
    ∀ (i : Nat) j, (MixedShielded.jobs plan)[i]? = some j →
      ∃ x : ActionInput LocalDecision.check j,
        let owner := LocalSaplingCheck.owner session p i
        LocalActionCheck.run LocalDecision.check owner j = .ok (some (x.evidence owner)) := by
  intro r5 r6 plan i j hit
  have mem : j ∈ ([.old r5 .orchard, .old r6 .ironwood, .modern modern] : List MixedShielded.Job) :=
    List.mem_of_getElem? hit
  have source : OriginalSource j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact h5
    · exact h6
    · exact h7
  obtain ⟨x, _, actual⟩ := source.run none native (LocalSaplingCheck.owner session p i)
  exact ⟨x, actual⟩

end Zcash.Runtime.NU8SourceAction
