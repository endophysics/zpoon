module

public import Zcash.Experimental.NU8.Zip219.BatchExec
public import Zcash.Experimental.NU8.Zip219.RuleProofs
public import Zcash.Experimental.NU8.Zip219.ModernProofs
public import Zcash.Experimental.NU8.Zip219.LegacyBlockProofs
public import Zcash.Experimental.NU8.Zip219.BalanceProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Encoding.Fields

theorem extractFacts_iff (c : Cursor) (f : Facts) :
    extractFacts c = .ok f ↔ Original c f := by
  simp only [Original, ← readLE_iff, ← decode5_iff, ← decode6_iff, ← decode7_iff]
  unfold extractFacts
  cases readLE 4 c with
  | error e => simp
  | ok pair =>
    obtain ⟨w,n⟩ := pair
    simp only [Except.ok.injEq, Prod.mk.injEq]
    by_cases h5 : w = 0x80000005 <;> by_cases h6 : w = 0x80000006 <;>
      by_cases h7 : w = 0x80000007 <;> simp_all

theorem inspectOne_iff (active : Bool) (c : Cursor) (i : Nat) (f : Facts) :
    (inspectOne active c i).accepted = some f ↔ Original c f ∧ Permitted active f := by
  rw [← extractFacts_iff]
  cases h : extractFacts c with
  | error e => simp [inspectOne, h, Except.map, Row.accepted]
  | ok x =>
    cases d : (decidePolicy active x).passes <;>
      simp [inspectOne, h, Except.map, Row.accepted, d, ← decidePolicy_iff] <;> grind

private theorem ordered_cons (active : Bool) (c : Cursor) (cs : List Cursor) (fs : List Facts) :
    Ordered active (c :: cs) fs ↔ ∃ f rest, Original c f ∧ Permitted active f ∧
      Ordered active cs rest ∧ fs = f :: rest := by
  constructor
  · intro h; cases h with | cons a b d => exact ⟨_,_,a,b,d,rfl⟩
  · rintro ⟨_,_,a,b,d,rfl⟩; exact .cons a b d

theorem inspectAll_iff (active : Bool) (cs : List Cursor) (fs : List Facts) (i : Nat) :
    (inspectAll active cs i).mapM Row.accepted = some fs ↔ Ordered active cs fs := by
  induction cs generalizing fs i with
  | nil =>
    constructor
    · intro h; have : [] = fs := Option.some.inj h; subst fs; exact .nil
    · intro h; cases h; rfl
  | cons c cs ih =>
    have step : inspectAll active (c :: cs) i = inspectOne active c i :: inspectAll active cs (i+1) := by
      simp [inspectAll, List.zipIdx_cons]
    rw [step, List.mapM_cons, ordered_cons]
    simp only [← and_assoc, ← inspectOne_iff active c i, ← ih _ (i+1)]
    cases (inspectOne active c i).accepted <;>
      cases (inspectAll active cs (i+1)).mapM Row.accepted <;> simp <;> grind

theorem run_result {p : Profile} {cut : CandidateContext} {start : Int} {cs : List Cursor} {r : Report}
    (ok : run p cut start cs = .ok r) :
    Context p cut r.active ∧ r.rows = inspectAll r.active cs ∧
    r.amount = r.accepted.map (transition p.consensus start) := by
  unfold run at ok
  cases h : resolve p cut with
  | error e => rw [h] at ok; contradiction
  | ok a =>
    rw [h] at ok
    cases ok
    exact ⟨(resolve_iff ..).1 h,rfl,rfl⟩

/-- Occurrence identity is retained even for failures and equal-valued inputs. -/
theorem run_coverage {p : Profile} {cut : CandidateContext} {start : Int} {cs : List Cursor} {r : Report}
    (ok : run p cut start cs = .ok r) :
    r.rows.length = cs.length ∧ ∀ i c, cs[i]? = some c →
      r.rows[i]? = some (inspectOne r.active c i) := by
  rw [(run_result ok).2.1]
  exact ⟨by simp [inspectAll], fun i c h => by simp [inspectAll, List.getElem?_zipIdx, h]⟩

/-- Policy success is independent of the subsequent amount admission. -/
theorem run_iff (p : Profile) (cut : CandidateContext) (start : Int) (cs : List Cursor)
    (active : Bool) (fs : List Facts) :
    (∃ r, run p cut start cs = .ok r ∧ r.active = active ∧ r.accepted = some fs) ↔
    Component p cut active cs fs := by
  constructor
  · rintro ⟨r,ok,rfl,accepted⟩
    obtain ⟨ctx,rows,_⟩ := run_result ok
    unfold Report.accepted at accepted
    rw [rows] at accepted
    exact ⟨ctx, (inspectAll_iff ..).1 accepted⟩
  · rintro ⟨ctx,ordered⟩
    unfold run
    rw [(resolve_iff ..).2 ctx]
    exact ⟨_,rfl,rfl,(inspectAll_iff ..).2 ordered⟩

theorem Ordered.every {active : Bool} {cs : List Cursor} {fs : List Facts}
    (ordered : Ordered active cs fs) : ∀ f ∈ fs, Permitted active f := by
  induction ordered with
  | nil => simp
  | cons _ allowed _ ih => exact List.forall_mem_cons.mpr ⟨allowed,ih⟩

/-- A successful *amount* check on an active report recovers the very same
ordered source effects, not a separately supplied sum or a history claim. -/
theorem run_nonIncrease {p : Profile} {cut : CandidateContext} {start : Int} {cs : List Cursor}
    {r : Report} {after : List Int} (ok : run p cut start cs = .ok r) (active : r.active = true)
    (checked : r.amount = some (.ok after)) :
    ∃ fs, r.accepted = some fs ∧ Component p cut true cs fs ∧
      (∀ f ∈ fs, f.flow.delta ≤ 0 ∧ (f.coinbase = true → f.outputs = 0)) ∧
      Transition p.consensus start fs after ∧ NonIncreasing p.consensus start fs after := by
  rw [(run_result ok).2.2] at checked
  cases accepted : r.accepted with
  | none => simp [accepted] at checked
  | some fs =>
    have meaning := (run_iff p cut start cs true fs).1 ⟨r,ok,active,accepted⟩
    have transitionOk := (transition_iff p.consensus start fs after).1
      (by simpa [accepted] using checked)
    exact ⟨fs,rfl,meaning,fun f mem => (meaning.2.every f mem).effect.2,transitionOk,
      transitionOk.nonIncreasing (fun f mem => (meaning.2.every f mem rfl).1)⟩

end Zcash.Experimental.NU8.Zip219
