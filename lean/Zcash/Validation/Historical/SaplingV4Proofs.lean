module

public import Zcash.Validation.Historical.SaplingV4Exec
public import Zcash.Validation.Historical.SaplingConstructionProofs
public import Zcash.Transaction.SignatureDigest.ScriptZipProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Pools.Sapling.Statement.Balance

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Encoding.Fields Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256 Zcash.Upgrades.Historical
open SaplingAuthorization (Error Fields Plan Rows assemble_exact readPoint_exact)
open Zcash.Transaction.SignatureDigest hiding Plan

attribute [local simp] bind pure Option.bind Except.bind Except.pure Except.mapError

private theorem candidate_iff {projection : MixedBlockProjection.Projection} {job : Job}
    {tx : Zcash.Transaction.V4.View} :
    candidate projection job = some tx ↔
      job.kind = .sapling ∧ projection.view.transactions[job.txIndex]? = some (.v4 tx) := by
  by_cases kind : job.kind = .sapling
  · cases h : projection.view.transactions[job.txIndex]? with
    | none => simp [candidate, kind, h]
    | some view => cases view <;> simp [candidate, kind, h]
  · simp [candidate, kind]

theorem select_iff {prepared projection job source} :
    select prepared projection job = some source ↔
      source.job = job ∧ source.Selected prepared projection := by
  constructor
  · intro selected
    cases hc : candidate projection job with
    | none => simp [select, hc] at selected
    | some tx =>
      have indexed := (candidate_iff.mp hc).2
      cases he : eraAt prepared.before.profile.consensus (prepared.before.height + 1) with
      | none => simp [select, preflight, hc, he] at selected
      | some era =>
        cases hs : tx.bindingSig with
        | none => simp [select, preflight, hc, he, hs] at selected
        | some sig =>
          simp only [select, hc, bind, Option.bind, preflight, he, hs] at selected
          split at selected
          · rename_i good
            cases Option.some.inj selected
            exact ⟨rfl, indexed, good.1, good.2.1, good.2.2.1, he, good.2.2.2.1, rfl,
              good.2.2.2.2.1, good.2.2.2.2.2.1, good.2.2.2.2.2.2, hs⟩
          · cases selected
  · rintro ⟨rfl, selected⟩
    have kind : source.job.kind = .sapling := by rw [selected.job]; rfl
    have hc := candidate_iff.mpr ⟨kind, selected.indexed⟩
    have hJob := selected.job
    have hEra := selected.era
    have hSig := selected.signature
    have policy := selected.policy
    cases source with
    | mk job tx era policyField sig =>
      dsimp only at hJob hEra hSig policy
      simp only [select, bind, hc, Option.bind, preflight, selected.deployment, hSig]
      rw [ite_eq_left ⟨hJob, selected.blockHash, selected.rawSha256, hEra, selected.format,
        selected.admitted, selected.nonempty⟩, policy]

theorem Occurrence.Selected.selected {prepared projection source}
    (site : source.Selected prepared projection) : select prepared projection source.job = some source :=
  select_iff.mpr ⟨rfl, site⟩

theorem Occurrence.Selected.no_previous_outputs {prepared projection} {source : Occurrence}
    (site : source.Selected prepared projection) : source.job.previousOutputs = [] := by
  rw [site.job]
  rfl

theorem Occurrence.Selected.signing_context {prepared projection} {source : Occurrence}
    (site : source.Selected prepared projection) :
    source.context.branchId.toNat = Zcash.Upgrades.Historical.branchId prepared.era ∧
      source.context.rawHashType = 1 ∧ source.context.target = .noTransparentInput := by
  refine ⟨?_, rfl, rfl⟩
  have bounded : source.branchId < UInt32.size := by
    unfold Occurrence.branchId
    cases source.era <;> decide
  exact (UInt32.toNat_ofNat_of_lt' bounded).trans (congrArg Zcash.Upgrades.Historical.branchId site.era)

theorem Occurrence.Selected.original {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {source : Occurrence} {cursor next : Cursor}
    (site : source.Selected prepared projection)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor projection.view next) :
    source.Original prepared projection cursor.bytes := by
  obtain ⟨txWire, bytes, _, _⟩ := wire.transaction_at site.indexed
  exact ⟨site, txWire, bytes⟩

theorem Occurrence.Original.ranges {prepared projection raw} {source : Occurrence}
    (site : source.Original prepared projection raw) :
    source.transaction.spends.length < 2^64 ∧ source.transaction.saplingOutputs.length < 2^64 ∧
      SignedBalance source.balance := by
  obtain ⟨_, _, _, _, _, _, body⟩ := site.wire
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, balance, spends, outputs, _, _, _⟩ := body
  have ss := spends.length_bound
  have os := outputs.length_bound
  refine ⟨by simpa [maxCompactSize64] using Nat.lt_succ_of_le ss,
    by simpa [maxCompactSize64] using Nat.lt_succ_of_le os, ?_⟩
  exact I64Spec_value_range balance

theorem Occurrence.Original.balance_bytes {prepared projection raw} {source : Occurrence}
    (site : source.Original prepared projection raw) :
    source.balanceSpan.ValidFor raw ∧
      source.balanceSpan.stop = source.balanceSpan.start + 8 ∧
      source.balance = signedI64Value raw source.balanceSpan.start := by
  obtain ⟨_, _, balance, bytes, _, span, valid, _, _⟩ := site.wire.valueBalance_original
  have rawEq : source.transaction.cursor.bytes = raw := site.bytes
  refine ⟨?_, rfl, ?_⟩
  · rw [← rawEq]
    exact valid
  · change source.transaction.saplingBalance = signedI64Value raw source.transaction.balanceSpan.start
    rw [span]
    exact balance.2.trans (congrArg (fun raw => signedI64Value raw _) (bytes.trans rawEq))

theorem Occurrence.Original.spendSpans {prepared projection raw} {source : Occurrence}
    (site : source.Original prepared projection raw) {index : Nat} {row : WireV4.Spend.View}
    (found : source.transaction.spends[index]? = some row) :
    row.proofSpan.ValidFor raw ∧ (row.proofSpan.extract raw).size = 192 ∧
      row.spendAuthSigSpan.ValidFor raw ∧ (row.spendAuthSigSpan.extract raw).size = 64 ∧
      row.proofSpan.stop = row.spendAuthSigSpan.start := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    proofValid, sigValid, _, _⟩ := site.wire.saplingSpend_original_at found
  have rawEq : source.transaction.cursor.bytes = raw := site.bytes
  rw [rawEq] at proofValid sigValid
  refine ⟨proofValid, ?_, sigValid, ?_, rfl⟩
  · rw [Span.extract_size proofValid]
    simp only [Span.length, WireV4.Spend.View.proofSpan]
    omega
  · rw [Span.extract_size sigValid]
    simp only [Span.length, WireV4.Spend.View.spendAuthSigSpan]
    omega

theorem Occurrence.Original.outputSpan {prepared projection raw} {source : Occurrence}
    (site : source.Original prepared projection raw) {index : Nat} {row : WireV4.Output.View}
    (found : source.transaction.saplingOutputs[index]? = some row) :
    row.proofSpan.ValidFor raw ∧ (row.proofSpan.extract raw).size = 192 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, valid, _⟩ :=
    site.wire.saplingOutput_original_at found
  have rawEq : source.transaction.cursor.bytes = raw := site.bytes
  rw [rawEq] at valid
  refine ⟨valid, ?_⟩
  rw [Span.extract_size valid]
  simp only [Span.length, WireV4.Output.View.proofSpan]
  omega

theorem Occurrence.Original.bindingSpan {prepared projection raw} {source : Occurrence}
    (site : source.Original prepared projection raw) :
    source.bindingSig.ValidFor raw ∧ source.bindingSig.Within source.transaction.span ∧
      source.bindingSig.stop = source.transaction.span.stop ∧ (source.bindingSig.extract raw).size = 64 := by
  obtain ⟨_, _, _, _, _, _, _, footprints⟩ := site.wire.footprints
  obtain ⟨valid, within, endpoint, _⟩ := footprints source.bindingSig site.signature
  have rawEq : source.transaction.cursor.bytes = raw := site.bytes
  rw [rawEq] at valid
  refine ⟨valid, within, endpoint, ?_⟩
  obtain ⟨_, _, _, _, _, _, body⟩ := site.wire
  obtain ⟨_, _, _, _, _, _, _, _, afterAuth, _, _, _, _, _, _, _, _, _, _, _, binding⟩ := body
  have wire : BytesSpec 64 afterAuth source.bindingSig source.transaction.next := by
    have nonempty : decide (source.transaction.spends.length + source.transaction.saplingOutputs.length ≠ 0) = true :=
      decide_eq_true (Nat.ne_of_gt site.nonempty)
    simpa only [Zcash.Transaction.V4.BindingWireSpec, nonempty, site.signature] using binding
  rw [Span.extract_size valid, Span.length, wire.2.2, wire.2.1, wire.1.position_eq]
  exact Nat.add_sub_cancel_left _ _

theorem Occurrence.Original.contextValid {prepared projection raw} {source : Occurrence}
    (site : source.Original prepared projection raw) : V4.ContextValid source.transaction source.context := by
  refine ⟨?_, trivial⟩
  by_cases none : source.transaction.joinSplits = []
  · exact Or.inl (by simp [none])
  · exact Or.inr (site.wire.authorization_iff_nonempty.mpr none)

theorem spend_exact {g : GroupOps} {s : WireV4.Spend.View} {i : SpendInputs}
    (source : SpendSource g s i) : spend g s (i.instanceValues.map Fin.val) = .ok ⟨i, source⟩ := by
  have key := readPoint_exact source.rk
  have value := readPoint_exact source.cv
  cases i with
  | mk a cv nf rk =>
    have anchor : decodeBase s.anchor = some a := source.anchor
    have nullifier : nf = s.nullifier := source.nullifier
    simp [spend, SpendInputs.instanceValues, key, value, nullifier]
    split <;> simp_all

theorem output_exact {g : GroupOps} {o : WireV4.Output.View} {i : OutputInputs}
    (source : OutputSource g o i) : output g o (i.instanceValues.map Fin.val) = .ok ⟨i, source⟩ := by
  have value := readPoint_exact source.cv
  have ephemeral := readPoint_exact source.ephemeral
  cases i with
  | mk cv cmu epk =>
    have decoded : decodeBase o.cmu = some cmu := source.cmu
    simp [output, OutputInputs.instanceValues, value, ephemeral]
    split <;> simp_all

theorem buildFields_exact {g source fields} (related : SourceFields g source fields) :
    buildFields g source (fields.spends.map fun i => i.instanceValues.map Fin.val)
      (fields.outputs.map fun i => i.instanceValues.map Fin.val) = .ok ⟨fields, related⟩ := by
  cases fields with
  | mk ss os key =>
    have spending := assemble_exact (spend g) (fun i => i.instanceValues.map Fin.val)
      (fun _ _ h => spend_exact h) related.spends
    have outputting := assemble_exact (output g) (fun i => i.instanceValues.map Fin.val)
      (fun _ _ h => output_exact h) related.outputs
    simp [buildFields, spending, outputting]
    simpa [GroupOps.bindingKey] using related.binding.symm

private theorem rows_of_domain {α β : Type} {R : α → β → Prop} (xs : List α)
    (domain : ∀ x ∈ xs, ∃ y, R x y) : ∃ ys, Rows R xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := domain x (by simp)
    obtain ⟨ys, tail⟩ := ih (fun z hz => domain z (by simp [hz]))
    exact ⟨y :: ys, .cons head tail⟩

theorem message_iff {hash source digest}
    (wire : Zcash.Transaction.V4.ViewWireSpec source.transaction.cursor source.transaction source.transaction.next) :
    message hash source = .ok digest ↔ V4.DigestSpec hash source.transaction source.context digest := by
  rw [← V4.digest_iff hash source.transaction source.context wire digest]
  cases h : V4.digest hash source.transaction source.context <;> simp [message, h]

theorem buildPlan_sound {g hash source spends outputs plan}
    (wire : Zcash.Transaction.V4.ViewWireSpec source.transaction.cursor source.transaction source.transaction.next)
    (built : buildPlan g hash source spends outputs = .ok plan) : SourcePlan g hash source plan := by
  cases hf : buildFields g source spends outputs with
  | error e => simp [buildPlan, hf] at built
  | ok f =>
    cases hd : message hash source with
    | error e => simp [buildPlan, hf, hd] at built
    | ok d =>
      have eq : Plan.mk f.val d = plan := by simpa [buildPlan, hf, hd] using built
      subst plan
      exact ⟨f.property, (message_iff wire).mp hd⟩

/-- Availability is about the computation of input fields and the common
message, including when none of the opaque proof/signature bytes verify. -/
theorem buildPlan_complete (g : GroupOps) (hash : Interpretation) {prepared projection raw source}
    (site : source.Original prepared projection raw) (domain : Domain g source) :
    ∃ plan : Plan, SourcePlan g hash source plan ∧
      buildPlan g hash source (plan.spends.map fun i => i.instanceValues.map Fin.val)
        (plan.outputs.map fun i => i.instanceValues.map Fin.val) = .ok plan := by
  obtain ⟨ss, spends⟩ := rows_of_domain source.transaction.spends domain.spends
  obtain ⟨os, outputs⟩ := rows_of_domain source.transaction.saplingOutputs domain.outputs
  let fields : Fields := ⟨ss, os, g.bindingKey (ss.map (·.cv)) (os.map (·.cv)) source.balance⟩
  have derived : SourceFields g source fields := ⟨spends, outputs, rfl⟩
  obtain ⟨zip, planned⟩ := (V4.plan_context_iff source.transaction source.context).mpr site.contextValid
  obtain ⟨bytes, assembled⟩ := V4.plan_finalMessage hash planned
  have digest : message hash source = .ok (hash zip.finalPerson bytes) := by
    simp [message, V4.digest, planned, assembled]
  let plan : Plan := ⟨fields, hash zip.finalPerson bytes⟩
  exact ⟨plan, ⟨derived, (message_iff site.wire).mp digest⟩, by
    simp [plan, buildPlan, buildFields_exact derived, digest]⟩

end Zcash.Validation.Historical.SaplingV4
