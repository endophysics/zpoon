module

public import Zcash.Validation.Historical.SaplingBalanceSpec
public import Zcash.Validation.Historical.SaplingAuthorizationProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Encoding.Fields Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical

/-- The converse of `Rows.atIndex`. Neither direction uses value membership. -/
theorem Rows.atLeft {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys)
    {index : Nat} {x : α} (atX : xs[index]? = some x) :
    ∃ y, ys[index]? = some y ∧ R x y := by
  have lt := (List.getElem?_eq_some_iff.mp atX).choose
  rw [rows.lengths] at lt
  have found := List.getElem?_eq_getElem lt
  obtain ⟨_, same, rel⟩ := rows.atIndex found
  cases Option.some.inj (same.symm.trans atX)
  exact ⟨_, found, rel⟩

theorem Rows.collect {R : α → β → Prop} {xs : List α}
    (every : ∀ (i : Nat) x, xs[i]? = some x → ∃ y, R x y) : ∃ ys, Rows R xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := every 0 x rfl
    obtain ⟨ys, tail⟩ := ih fun i a h => every (i + 1) a h
    exact ⟨y :: ys, .cons head tail⟩

/-- Pure existence only. This theorem does not supply extractor returns. -/
theorem Statements.ordered {g p red raw source plan} (valid : Statements g p red raw source plan) :
    ∃ w, Ordered g p plan w := by
  obtain ⟨spends, hs⟩ := Rows.collect (xs := plan.spends) (R := SpendMeaning g p) fun i x hx => by
    obtain ⟨_, _, _, _, _, meaning, _⟩ := valid.spend i x hx
    exact meaning
  obtain ⟨outputs, ho⟩ := Rows.collect (xs := plan.outputs) (R := OutputMeaning g p) fun i x hx => by
    obtain ⟨_, _, _, meaning⟩ := valid.output i x hx
    exact meaning
  exact ⟨⟨spends, outputs⟩, hs, ho⟩

private theorem Rows.map_eq {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys)
    (f : α → γ) (k : β → γ) (eq : ∀ x y, R x y → f x = k y) : xs.map f = ys.map k := by
  induction rows with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, eq _ _ h, ih]

theorem Ordered.openings {g p plan w} (ordered : Ordered g p plan w) :
    plan.spends.map SpendInputs.cv = w.spends.map (fun x => g.valueCommit x.value x.valueRandomness) ∧
    plan.outputs.map OutputInputs.cv = w.outputs.map (fun x => g.valueCommit x.value x.valueRandomness) :=
  ⟨ordered.spends.map_eq _ _ fun _ _ h => h.2.2.valueCommitment,
   ordered.outputs.map_eq _ _ fun _ _ h => h.2.2.valueCommitment⟩

/-- This is a consequence of openings, not of canonical decoding or non-smallness. -/
theorem Ordered.commitmentsInSubgroup {g p plan w} (ordered : Ordered g p plan w) (laws : GroupLaws g) :
    (∀ i ∈ plan.spends, g.InSubgroup i.cv) ∧ (∀ i ∈ plan.outputs, g.InSubgroup i.cv) := by
  constructor
  · intro i mem
    obtain ⟨_, h⟩ := List.getElem?_of_mem mem
    obtain ⟨x, _, meaning⟩ := ordered.spends.atLeft h
    rw [meaning.2.2.valueCommitment]
    exact laws.commitSubgroup (Int.ofNat x.value.toNat) (Int.ofNat x.valueRandomness.val)
  · intro i mem
    obtain ⟨_, h⟩ := List.getElem?_of_mem mem
    obtain ⟨x, _, meaning⟩ := ordered.outputs.atLeft h
    rw [meaning.2.2.valueCommitment]
    exact laws.commitSubgroup (Int.ofNat x.value.toNat) (Int.ofNat x.valueRandomness.val)

theorem SourcePlan.bindingResidual {g hash source plan p w} (inputs : SourcePlan g hash source plan)
    (laws : GroupLaws g) (ordered : Ordered g p plan w) :
    plan.bindingKey = g.commitInt (residual w.spends w.outputs source.balance)
      (totalRandomness w.spends w.outputs) := by
  rw [inputs.binding, ordered.openings.1, ordered.openings.2, bindingKey_residual laws]

/-- The original shared V5/V6 grammar gives two CompactSize bounds and the
signed wire range, independently of contextual money limits. -/
theorem Occurrence.Original.ranges {source : Occurrence} {prepared projection raw g hash plan p w}
    (original : source.Original prepared projection raw) (inputs : SourcePlan g hash source plan)
    (ordered : Ordered g p plan w) :
    w.spends.length < 2^64 ∧ w.outputs.length < 2^64 ∧ SignedBalance source.balance := by
  obtain ⟨_, _, ns, no, _, _, _, _, _, _, _, signed, _⟩ := Occurrence.materialized_wellFormed original
  simp only [WireV5.View.materialize, List.length_map, maxCompactSize64] at ns no
  rw [← ordered.spends.lengths, ← ordered.outputs.lengths, ← inputs.spends.lengths, ← inputs.outputs.lengths]
  refine ⟨by omega, by omega, ?_⟩
  simp only [WireV5.View.materialize, original.balance, Option.map, I64InRange, minI64, maxI64] at signed
  unfold SignedBalance
  omega

/-- Only this canonical transcript is consumed by the accepted-use reduction. -/
def transcript (source : Occurrence) (receipt : Receipt) (plan : Plan) : Transcript :=
  ⟨source, receipt, plan, plan.batch source, Coordinates.group.randomnessBase⟩

theorem AcceptedUse.verifiedProofs {hash result raw source receipt plan native alg}
    (use : AcceptedUse hash result raw source receipt plan) (adapter : AdapterMeaning native receipt)
    (sound : BatchSound native alg source.job (plan.batch source)) :
    VerifiedProofs alg (transcript source receipt plan) := by
  obtain ⟨queued, validated⟩ := use.operations adapter
  constructor
  · intro index i found
    obtain ⟨_, _, _, _, _, _, _, _, _, _, related, _, _, _, _, _, _, _, _, row, explicit, _⟩ :=
      use.inputs.spendAt use.original found
    exact ⟨_, row, explicit, (sound.spend queued validated index _ i plan.message row explicit
      related.rk.valid rfl rfl).1⟩
  · intro index i found
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, row, explicit⟩ := use.inputs.outputAt use.original found
    exact ⟨_, row, explicit, sound.output queued validated index _ i row explicit⟩

/-- No security premise is needed to obtain the alternative opening in the
nonzero case. Only the two actual returns can be used to exclude that case. -/
theorem Returned.modular {g : GroupOps} {e t w k} (pair : Returned e t w k)
    (laws : GroupLaws g) (security : NoEquivocation g e t)
    (key : t.plan.bindingKey = g.commitInt (residual w.spends w.outputs t.source.balance)
      (totalRandomness w.spends w.outputs))
    (cleared : g.scale 8 t.plan.bindingKey = g.scale 8 (g.scale (Int.ofNat k.val) g.randomnessBase)) :
    residual w.spends w.outputs t.source.balance % (jubjubR : Int) = 0 := by
  by_cases zero : residual w.spends w.outputs t.source.balance % (jubjubR : Int) = 0
  · exact zero
  · exact (security _ _ pair (distinctOpenings_of_nonzero laws _ _ _ _ key k cleared zero)).elim

structure HiddenBalance (model : BalanceModel) (raw : ByteArray) (source : Occurrence)
    (receipt : Receipt) (plan : Plan) (w : Witnesses) : Prop where
  verified : VerifiedProofs model.algorithms (transcript source receipt plan)
  statements : Statements Coordinates.group model.primitives model.red raw source plan
  ordered : Ordered Coordinates.group model.primitives plan w
  extracted : ∃ k, Returned model.extraction (transcript source receipt plan) w k ∧
    Coordinates.group.scale 8 plan.bindingKey = Coordinates.group.scale 8
      (Coordinates.group.scale (Int.ofNat k.val) Coordinates.group.randomnessBase)
  key : plan.bindingKey = Coordinates.group.commitInt (residual w.spends w.outputs source.balance)
    (totalRandomness w.spends w.outputs)
  subgroup : Coordinates.group.InSubgroup plan.bindingKey
  modular : residual w.spends w.outputs source.balance % (jubjubR : Int) = 0
  balance : source.balance = w.net

/-- Exact source-derived no-wrap, after cofactor cancellation and the scoped
commitment event. The witness lists are the returned ones, not a choice from
`Statements.ordered`. -/
theorem AcceptedUse.hiddenBalance {hash result raw source receipt plan} {model : BalanceModel}
    (use : AcceptedUse hash result raw source receipt plan) (protocol : model.Protocol Coordinates.group)
    (events : model.Events Coordinates.group (transcript source receipt plan)) :
    ∃ w, HiddenBalance model raw source receipt plan w := by
  have verified := use.verifiedProofs events.adapter events.sound
  have statements := use.statements events.adapter events.sound protocol.group protocol.verifier
  obtain ⟨w, pw, ordered⟩ := events.extraction.proofs verified
  have signature : RedJubjub.BindingValid Coordinates.group model.red plan.bindingKey plan.message
      (plan.batch source).bindingSignature := by
    rw [(use.inputs.inventory use.original).2.2.2.2.1]
    exact statements.binding
  obtain ⟨k, pk, cleared⟩ := events.extraction.binding signature
  have pair : Returned model.extraction (transcript source receipt plan) w k :=
    ⟨pw, pk, events.extraction.associate _ _ pw pk⟩
  have key := use.inputs.bindingResidual protocol.group ordered
  have modular := pair.modular protocol.group events.security key cleared
  obtain ⟨ns, no, signed⟩ := use.original.ranges use.inputs ordered
  have zero := residual_eq_zero_of_mod _ _ _ ns no signed modular
  refine ⟨w, verified, statements, ordered, ⟨k, pair, cleared⟩, key, ?_, modular, ?_⟩
  · rw [key]; exact protocol.group.commitSubgroup _ _
  · exact (Int.sub_eq_zero.mp zero).symm

end Zcash.Validation.Historical.SaplingAuthorization
