module

public import Zcash.Experimental.NU8.Fees.LegacyExec
public import Zcash.Validation.Historical.V5ProjectionProofs
public import Zcash.Validation.Historical.V6ProjectionProofs
public import Zcash.Validation.Historical.PoolEffectsProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Fees

open Zcash.Encoding.Fields (Cursor)
open Zcash.Network.Historical (Consensus)
open Zcash.Accounting.PoolEffects
open Zcash.Validation.Historical
open Zcash.Validation.Historical.PoolEffects

theorem legacyBody_iff (co : Consensus) (height : Nat) (b : LegacyBody)
    (previous : List Previous) (l : Legacy) :
    legacyBody co height b previous = .ok l ↔
      (b.coinbase = true ∨ PreviousMatches height b.inputs previous) ∧
      (b.coinbase = true ∨ (b.inputs.map TxInput.point).Nodup) ∧
      LegacyAmounts co b previous l.fee ∧ l.version = b.version ∧
      l.coinbase = b.coinbase ∧ l.flows = b.flows previous := by
  cases l with
  | mk version coinbase fee flows =>
    cases cb : b.coinbase with
    | false =>
      by_cases good : PreviousMatches height b.inputs previous ∧ (b.inputs.map TxInput.point).Nodup
      · cases tiEq : sourceSumMoney co (previous.map Previous.value) with
        | none => simp [legacyBody, LegacyAmounts, cb, good, tiEq]
        | some ti =>
          cases siEq : legacyShieldedIn co b with
          | none => simp [legacyBody, LegacyAmounts, cb, good, tiEq, siEq]
          | some si =>
            cases voEq : legacyValueOut co b with
            | none => simp [legacyBody, LegacyAmounts, cb, good, tiEq, siEq, voEq]
            | some vo =>
              cases viEq : sourceCheckedAdd co ti si with
              | none => simp [legacyBody, LegacyAmounts, cb, good, tiEq, siEq, voEq, viEq]
              | some vi =>
                simp [legacyBody, LegacyAmounts, cb, good, tiEq, siEq, voEq, viEq, SourceMoney,
                  and_assoc, and_left_comm, and_comm]
                split
                · simp_all
                  constructor
                  · rintro ⟨a, c, f, d⟩
                    exact ⟨c, f.symm, by omega, by omega, d.symm, a.symm⟩
                  · rintro ⟨c, f, _, _, d, a⟩
                    exact ⟨a.symm, c, f.symm, d.symm⟩
                · simp_all
                  intros
                  omega
      · simp [legacyBody, LegacyAmounts, cb, good]
        simp_all
    | true =>
      by_cases good : previous = [] ∧ b.noCoinbaseSpends = true
      · cases q : legacyCoinbaseValue co b <;>
        cases vo : legacyValueOut co b <;>
        cases si : legacyShieldedIn co b <;>
        simp [legacyBody, LegacyAmounts, cb, good, q, vo, si,
          and_assoc, and_left_comm, and_comm] <;>
            simp only [eq_comm, implies_true]
      · simp [legacyBody, LegacyAmounts, cb, good]
        simp_all

theorem legacy_iff (co : Consensus) (height : Nat) (c : Cursor)
    (previous : List Previous) (l : Legacy) :
    legacy co height c previous = .ok l ↔ LegacySource co height c previous l := by
  cases h5 : V5Projection.decodeExact c with
  | ok b =>
    have src5 := (V5Projection.decodeExact_iff c b).mp h5
    have unique5 : ∀ b', V5Projection.ExactSource c b' → b' = b := by
      intro b' src
      have := (V5Projection.decodeExact_iff c b').mpr src
      rw [h5] at this
      exact Except.ok.inj this |>.symm
    simp only [legacy, h5]
    rw [legacyBody_iff]
    constructor
    · intro h
      exact ⟨.v5 b, src5, h⟩
    · rintro ⟨body, source, rest⟩
      cases body with
      | v5 b' =>
        have same := unique5 b' source
        subst b'
        exact rest
      | v6 b' => exact False.elim (source.2 ⟨b, src5⟩)
  | error e =>
    have no5 : ¬ ∃ b, V5Projection.ExactSource c b := by
      rintro ⟨b, src⟩
      have parsed := (V5Projection.decodeExact_iff c b).mpr src
      rw [h5] at parsed
      contradiction
    cases h6 : V6Projection.decodeExact c with
    | ok b =>
      have src6 := (V6Projection.decodeExact_iff c b).mp h6
      have unique6 : ∀ b', V6Projection.ExactSource c b' → b' = b := by
        intro b' src
        have parsed := (V6Projection.decodeExact_iff c b').mpr src
        rw [h6] at parsed
        exact Except.ok.inj parsed |>.symm
      simp only [legacy, h5, h6]
      rw [legacyBody_iff]
      constructor
      · intro h
        exact ⟨.v6 b, ⟨src6, no5⟩, h⟩
      · rintro ⟨body, source, rest⟩
        cases body with
        | v5 b' => exact False.elim (no5 ⟨b', source⟩)
        | v6 b' =>
          have same := unique6 b' source.1
          subst b'
          exact rest
    | error e =>
      have no6 : ¬ ∃ b, V6Projection.ExactSource c b := by
        rintro ⟨b, src⟩
        have parsed := (V6Projection.decodeExact_iff c b).mpr src
        rw [h6] at parsed
        contradiction
      simp only [legacy, h5, h6, reduceCtorEq, false_iff]
      rintro ⟨body, source, rest⟩
      cases body with
      | v5 b => exact no5 ⟨b, source⟩
      | v6 b => exact no6 ⟨b, source.1⟩

theorem LegacySource.paid {co height c previous l}
    (s : LegacySource co height c previous l) : 0 ≤ l.fee := by
  obtain ⟨b, _, _, _, amounts, _, _, _⟩ := s
  unfold LegacyAmounts at amounts
  split at amounts
  · simp [amounts.2.2.1]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, money⟩ := amounts
    exact money.1

private theorem legacyStage_eq (co : Consensus) (part : Int → Int) (zero : part 0 = 0)
    (before after : Int) (orchard ironwood : Option Int)
    (h : legacyStage co part before orchard ironwood = some after) :
    after = before + part (orchard.getD 0) + part (ironwood.getD 0) := by
  cases orchard with
  | none =>
    cases ironwood with
    | none => simpa [legacyStage, zero] using h.symm
    | some i =>
      have add : sourceCheckedAdd co before (part i) = some after := by
        simpa [legacyStage] using h
      simpa [zero] using checkedAdd_eq add
  | some o =>
    cases ironwood with
    | none =>
      have add : sourceCheckedAdd co before (part o) = some after := by
        simpa [legacyStage] using h
      simpa [zero] using checkedAdd_eq add
    | some i =>
      simp only [legacyStage, bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, first, last⟩ := h
      rw [checkedAdd_eq last, checkedAdd_eq first]
      rfl

private theorem legacyValueOut_eq {co : Consensus} {b : LegacyBody} {value : Int}
    (h : legacyValueOut co b = some value) :
    value = (b.outputs.map Output.value).sum +
      (if b.sapling < 0 then -b.sapling else 0) +
      max (-b.orchard.getD 0) 0 + max (-b.ironwood.getD 0) 0 := by
  simp only [legacyValueOut, bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, z, hz, s, hs, p, hp, last⟩ := h
  have tEq := checkedSum_eq ht
  have zEq := checkedSum_eq hz
  have sEq := checkedAdd_eq hs
  have pEq := checkedAdd_eq hp
  have endEq := legacyStage_eq co (fun x => max (-x) 0) (by simp) p value
    b.orchard b.ironwood last
  simp only [List.sum_nil] at zEq
  omega

private theorem legacyShieldedIn_eq {co : Consensus} {b : LegacyBody} {value : Int}
    (h : legacyShieldedIn co b = some value) :
    value = (if b.sapling > 0 then b.sapling else 0) +
      max (b.orchard.getD 0) 0 + max (b.ironwood.getD 0) 0 := by
  simp only [legacyShieldedIn, bind, Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, p, hp, last⟩ := h
  have zEq := checkedSum_eq hz
  have pEq := checkedAdd_eq hp
  have endEq := legacyStage_eq co (fun x => max x 0) (by simp) p value
    b.orchard b.ironwood last
  simp only [List.sum_nil] at zEq
  omega

private theorem checkedRange {co a b value}
    (h : sourceCheckedAdd co a b = some value) : SourceMoney co value := by
  unfold sourceCheckedAdd at h
  dsimp only at h
  split at h
  · rename_i valid
    simp only [Option.some.injEq] at h
    rw [← h]
    simp [SourceMoney, Bool.and_eq_true] at valid ⊢
    exact ⟨valid.1.2,valid.2⟩
  · contradiction

private theorem legacyStage_range {co part before orchard ironwood value}
    (initial : SourceMoney co before)
    (last : legacyStage co part before orchard ironwood = some value) : SourceMoney co value := by
  cases orchard with
  | none =>
    cases ironwood with
    | none => cases last; exact initial
    | some i => exact checkedRange last
  | some o =>
    simp only [legacyStage, bind, Option.bind_eq_some_iff] at last
    obtain ⟨mid, step, rest⟩ := last
    cases ironwood with
    | none => cases rest; exact checkedRange step
    | some i => exact checkedRange rest

private theorem legacyValueOut_range {co b value}
    (stage : legacyValueOut co b = some value) : SourceMoney co value := by
  simp only [legacyValueOut, bind, Option.bind_eq_some_iff] at stage
  obtain ⟨_,_,_,_,_,_,_,last,added⟩ := stage
  exact legacyStage_range (checkedRange last) added

private theorem legacyShieldedIn_range {co b value}
    (stage : legacyShieldedIn co b = some value) : SourceMoney co value := by
  simp only [legacyShieldedIn, bind, Option.bind_eq_some_iff] at stage
  obtain ⟨_,_,_,last,added⟩ := stage
  exact legacyStage_range (checkedRange last) added

/-- Pre-V7 turnover bounds follow from the historical checked stages
themselves, including the separately checked coinbase flows. -/
theorem LegacyAmounts.turnover {co b previous fee}
    (amounts : LegacyAmounts co b previous fee) :
    SourceMoney co (Deltas.total ((b.flows previous).map Flow.release)) ∧
    SourceMoney co (Deltas.total ((b.flows previous).map Flow.deposit)) := by
  have output {vo} (out : legacyValueOut co b = some vo) :
      SourceMoney co (Deltas.total ((b.flows previous).map Flow.deposit)) := by
    have eq := legacyValueOut_eq out
    have same : Deltas.total ((b.flows previous).map Flow.deposit) = vo := by
      simp only [LegacyBody.flows, Coordinates.map, Deltas.total, Flow.ofBalance, Int.add_zero]
      rw [eq]
      by_cases neg : b.sapling < 0 <;> simp [neg, Int.max_def] <;> omega
    rw [same]
    exact legacyValueOut_range out
  have shielded {si} (sh : legacyShieldedIn co b = some si) :
      Deltas.total ((b.flows previous).map Flow.release) = (previous.map Previous.value).sum + si := by
    simp only [LegacyBody.flows, Coordinates.map, Deltas.total, Flow.ofBalance, Int.add_zero]
    rw [legacyShieldedIn_eq sh]
    by_cases pos : 0 < b.sapling <;> simp [pos, Int.max_def] <;> omega
  unfold LegacyAmounts at amounts
  split at amounts
  · obtain ⟨empty,_,_,_,_,out,sh⟩ := amounts
    obtain ⟨vo,out⟩ := Option.isSome_iff_exists.mp out
    obtain ⟨si,sh⟩ := Option.isSome_iff_exists.mp sh
    refine ⟨?_,output out⟩
    rw [shielded sh, empty]
    simpa using legacyShieldedIn_range sh
  · obtain ⟨ti,si,_,vo,ins,sh,added,out,_,_,_⟩ := amounts
    refine ⟨?_,output out⟩
    rw [shielded sh, ← checkedSum_eq ins, ← checkedAdd_eq added]
    exact checkedRange added

/-- The arithmetic does not depend on where the previous outputs originated. -/
theorem LegacyAmounts.cancel {co b previous fee}
    (amounts : LegacyAmounts co b previous fee) (noncb : b.coinbase = false) :
    (b.flows previous).deltas.total = -fee := by
  simp only [LegacyAmounts, noncb, Bool.false_eq_true, ↓reduceIte] at amounts
  obtain ⟨ti, si, vi, vo, tiStage, siStage, viStage, voStage, _, feeEq, _⟩ := amounts
  have tiEq := checkedSum_eq tiStage
  have siEq := legacyShieldedIn_eq siStage
  have viEq := checkedAdd_eq viStage
  have voEq := legacyValueOut_eq voStage
  change ((b.outputs.map Output.value).sum - (previous.map Previous.value).sum) +
    (0 - 0) + (Flow.ofBalance b.sapling).delta +
    (Flow.ofBalance (b.orchard.getD 0)).delta +
    (Flow.ofBalance (b.ironwood.getD 0)).delta = -fee
  rw [Flow.ofBalance_delta, Flow.ofBalance_delta, Flow.ofBalance_delta]
  simp only [Int.max_def] at siEq voEq
  split at siEq <;> split at siEq <;>
    split at voEq <;> split at voEq <;> split at voEq <;> split at siEq <;> omega

theorem LegacySource.cancel {co height c previous l}
    (s : LegacySource co height c previous l) (o : l.coinbase = false) :
    l.flows.deltas.total = -l.fee := by
  obtain ⟨b, _, _, _, amounts, _, cb, flow⟩ := s
  rw [flow]
  exact amounts.cancel (cb ▸ o)

theorem historicalReadback5 (roles : V5Projection.Roles) (scope : V5Projection.Scope)
    (b : V5Projection.Body) (admission : V5Projection.DTOAdmission b)
    (bound : V5Projection.Scope.FromBody scope b) :
    HistoricalReadback (.v5 b) (V5Projection.assemble roles scope b admission bound) := by
  constructor <;> rfl

theorem historicalReadback6 (roles : V6Projection.Roles) (scope : V6Projection.Scope)
    (b : V6Projection.Body) (admission : V6Projection.DTOAdmission b)
    (bound : V6Projection.Scope.FromBody scope b) :
    HistoricalReadback (.v6 b) (V6Projection.assemble roles scope b admission bound) := by
  constructor <;> rfl

theorem legacyExact_unique {c : Cursor} {a b : LegacyBody}
    (sa : LegacyExact c a) (sb : LegacyExact c b) : a = b := by
  cases a with
  | v5 a =>
    cases b with
    | v5 b =>
      have ha := (V5Projection.decodeExact_iff c a).mpr sa
      have hb := (V5Projection.decodeExact_iff c b).mpr sb
      rw [ha] at hb
      exact congrArg LegacyBody.v5 (Except.ok.inj hb)
    | v6 b => exact False.elim (sb.2 ⟨a, sa⟩)
  | v6 a =>
    cases b with
    | v5 b => exact False.elim (sa.2 ⟨b, sb⟩)
    | v6 b =>
      have ha := (V6Projection.decodeExact_iff c a).mpr sa.1
      have hb := (V6Projection.decodeExact_iff c b).mpr sb.1
      rw [ha] at hb
      exact congrArg LegacyBody.v6 (Except.ok.inj hb)

/-- The actual ordered historical resolution and matching original projection
refine the adapter's checked stages to the inherited source schedule. No
identity is synthesized, and the historical theorem supplies cancellation. -/
theorem legacy_resolution_bridge {co : Consensus} {height : Nat} {c : Cursor}
    {tx : Transaction} {table after : UtxoTable} {prior : List Output}
    {total : Int} {spentCoinbase : Bool} {previous : List Previous} {l : Legacy}
    {original : LegacyBody}
    (source : LegacySource co height c previous l)
    (ordinary : l.coinbase = false)
    (originalSource : LegacyExact c original)
    (readback : HistoricalReadback original tx)
    (resolved : SourceResolvedInputs co height table tx.inputs after prior total spentCoinbase)
    (same : previous.map Previous.output = prior) :
    SourceCheckedSchedule co total tx l.fee ∧
      l.flows = sourceContributions tx prior ∧
      total = (previous.map Previous.value).sum ∧ l.flows.deltas.total = -l.fee := by
  obtain ⟨b, exactSource, _, _, amounts, _, cb, flow⟩ := source
  have sameBody := legacyExact_unique exactSource originalSource
  subst original
  have rb := readback
  have sums : (prior.map Output.value).sum = (previous.map Previous.value).sum := by
    rw [← same]
    simp [Previous.output, List.map_map, Function.comp_def]
  have totalEq := PoolEffects.SourceResolvedInputs.total_readback resolved
  have noncb : b.coinbase = false := cb ▸ ordinary
  simp only [LegacyAmounts, noncb, Bool.false_eq_true, ↓reduceIte] at amounts
  obtain ⟨ti, si, vi, vo, tiStage, siStage, viStage, voStage, order, fee, money⟩ := amounts
  have tiEq := checkedSum_eq tiStage
  have tiTotal : ti = total := by omega
  have shieldedEq : sourceShieldedIn co tx = legacyShieldedIn co b := by
    cases rb with
    | mk inputs outputs sprout sapling orchard ironwood =>
      unfold sourceShieldedIn legacyShieldedIn
      rw [← orchard, ← ironwood]
      cases tx.orchard <;> cases tx.ironwood <;>
        simp [legacyStage, sprout, sapling]
  have outEq : sourceValueOut co tx = legacyValueOut co b := by
    cases rb with
    | mk inputs outputs sprout sapling orchard ironwood =>
      unfold sourceValueOut legacyValueOut
      rw [← orchard, ← ironwood]
      cases tx.orchard <;> cases tx.ironwood <;>
        simp [legacyStage, outputs, sprout, sapling]
  have schedule : SourceCheckedSchedule co total tx l.fee := by
    exact ⟨si, vi, vo, shieldedEq ▸ siStage, tiTotal ▸ viStage,
      outEq ▸ voStage, order, fee, money⟩
  have contributions : b.flows previous = sourceContributions tx prior := by
    cases rb with
    | mk inputs outputs sprout sapling orchard ironwood =>
      simp only [LegacyBody.flows, sourceContributions, outputs, sprout, sapling, sums,
        ← orchard, ← ironwood]
      cases tx.orchard <;> cases tx.ironwood <;>
        simp [Zcash.Pools.Orchard.Historical.balance]
  refine ⟨schedule, flow.trans contributions, totalEq.trans sums, ?_⟩
  rw [flow, contributions]
  exact sourceContributions_cancel_fee sourceContributions_sound schedule totalEq

end Zcash.Experimental.NU8.Fees
