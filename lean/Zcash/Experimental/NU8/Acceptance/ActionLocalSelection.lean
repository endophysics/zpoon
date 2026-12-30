module

public import Zcash.Experimental.NU8.Acceptance.Ready

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

open MixedShielded
open Zcash.Validation.Historical

/-- A returned Sapling row is either the result of the gate at the live
position or absent. In the latter case the position cannot be Sapling when
local keys were selected. This is a property of the collector, not a law
about the meaning of native verdicts. -/
def SaplingAt (keys : Option SaplingGroth16.Keys) (session : Nat) (p : Plan)
    (i : Nat) (j : Job) : Option LocalSaplingCheck.Evidence → Prop
  | none => keys.isSome = true → j.pool ≠ .sapling
  | some a => ∃ k, keys = some k ∧
      LocalSaplingCheck.run k (LocalSaplingCheck.owner session p.prepared i) j = .ok (some a)

def SaplingSource (keys : Option SaplingGroth16.Keys) (session : Nat) (p : Plan)
    (es : List Evidence) : Prop :=
  ∀ i j e, (jobs p)[i]? = some j → es[i]? = some e → SaplingAt keys session p i j e.local?

/-- The selected collector may not downgrade any covered job or attach
local Action evidence to a non-Action job. Session ownership is checked
against the live selector, not read from the answer. -/
def selected (p : Policy.Prepared) (session : Nat) (i : Nat) (j : Job)
    (a : Option ActionEvidence) : Bool :=
  LocalActionCheck.covers j == a.isSome && actionOwned p (some session) i j a

private def checkSchedule (p : Policy.Prepared) (session : Nat) (read : α → Option ActionEvidence)
    (permitted : α → Bool) : Nat → List Job → List α → Bool
  | _, [], [] => true
  | i, j :: js, row :: rows => permitted row && selected p session i j (read row) &&
      checkSchedule p session read permitted (i+1) js rows
  | _, _, _ => false

private def individual : Evidence → Bool
  | .conditionalAction .. => false
  | _ => true

@[no_expose] def check (session : Nat) (plan : Plan) (rows : List Evidence) : Except Failure Unit :=
  if checkSchedule plan.prepared session Evidence.action? individual 0 (jobs plan) rows then .ok ()
  else .error (.provider "selected Action authorization")

private def batchPermitted (mode : Parallel.SpendBatch.Mode) : Batch.Reply p → Bool
  | .individual e _ => individual e
  | .aggregate .. => false
  | .localAggregate .. => decide (mode = .conditional)

@[no_expose] def checkBatch (mode : Parallel.SpendBatch.Mode) (plan : Parallel.Plan) (rows : List (Batch.Reply plan)) : Except Failure Unit :=
  if checkSchedule plan.mixed.prepared plan.owner.session Batch.Reply.action? (batchPermitted mode) 0 plan.shielded rows then .ok ()
  else .error (.provider "selected Action authorization")

private theorem scan_accepted {p session read permitted n js} {rs : List α}
    (ok : checkSchedule p session read permitted n js rs = true) : js.length = rs.length ∧
      ∀ i j r, js[i]? = some j → rs[i]? = some r →
        permitted r = true ∧ selected p session (n+i) j (read r) = true := by
  induction js generalizing n rs with
  | nil => cases rs <;> simp_all [checkSchedule]
  | cons j js ih =>
    cases rs with
    | nil => simp [checkSchedule] at ok
    | cons r rs =>
      simp only [checkSchedule, Bool.and_eq_true] at ok
      obtain ⟨len,tail⟩ := ih ok.2
      refine ⟨by simp [len],?_⟩
      intro i j' r' atJob atReply
      cases i with
      | zero =>
        cases Option.some.inj atJob
        cases Option.some.inj atReply
        simpa using ok.1
      | succ i =>
        simpa only [show n+1+i = n+(i+1) by omega] using tail i j' r' atJob atReply

private theorem check_scan {session plan rows} (ok : check session plan rows = .ok ()) :
    checkSchedule plan.prepared session Evidence.action? individual 0 (jobs plan) rows = true := by
  unfold check at ok
  split at ok <;> simp_all

private theorem checkBatch_scan {mode plan rows} (ok : checkBatch mode plan rows = .ok ()) :
    checkSchedule plan.mixed.prepared plan.owner.session Batch.Reply.action? (batchPermitted mode) 0 plan.shielded rows = true := by
  unfold checkBatch at ok
  split at ok <;> simp_all

theorem check_length {session plan rows} (ok : check session plan rows = .ok ()) :
    (jobs plan).length = rows.length := (scan_accepted (check_scan ok)).1

theorem checkBatch_length {mode plan rows} (ok : checkBatch mode plan rows = .ok ()) :
    plan.shielded.length = rows.length := (scan_accepted (checkBatch_scan ok)).1

theorem check_at {session plan rows i j r} (ok : check session plan rows = .ok ())
    (atJob : (jobs plan)[i]? = some j) (atRow : rows[i]? = some r) :
    (∀ a, r.action? = some a → ∃ e, r = .localAction e ∧ a = .individual e) ∧
      selected plan.prepared session i j r.action? = true := by
  have selectedAt := (scan_accepted (check_scan ok)).2 i j r atJob atRow
  refine ⟨?_,by simpa only [Nat.zero_add] using selectedAt.2⟩
  intro a hit
  cases r with
  | mk | localSapling => cases hit
  | localAction e => exact ⟨e,rfl,(Option.some.inj hit).symm⟩
  | conditionalAction => cases selectedAt.1

theorem uncovered {p session i j} (h : selected p session i j none = true) : j.pool = .sapling := by
  simpa [selected,LocalActionCheck.covers,actionOwned] using h

theorem checkBatch_at {mode plan rows i j r} (ok : checkBatch mode plan rows = .ok ())
    (atJob : plan.shielded[i]? = some j) (atRow : rows[i]? = some r) :
    selected plan.mixed.prepared plan.owner.session i j r.action? = true := by
  simpa only [Nat.zero_add] using ((scan_accepted (checkBatch_scan ok)).2 i j r atJob atRow).2

theorem checkBatch_reply {mode plan rows r} (ok : checkBatch mode plan rows = .ok ()) (mem : r ∈ rows) :
    (∃ e audited, r = .individual e audited ∧ (∀ a, e.action? = some a → ∃ x, a = .individual x)) ∨
      ∃ g a positive, mode = .conditional ∧ r = .localAggregate g a positive := by
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp mem
  have within := (List.getElem?_eq_some_iff.mp atRow).1
  rw [← checkBatch_length ok] at within
  have atJob := List.getElem?_eq_getElem within
  have allowed := ((scan_accepted (checkBatch_scan ok)).2 i _ r atJob atRow).1
  cases r with
  | individual e audited =>
    refine .inl ⟨e,audited,rfl,?_⟩
    intro a atAction
    cases e with
    | mk | localSapling => cases atAction
    | localAction x => exact ⟨x,(Option.some.inj atAction).symm⟩
    | conditionalAction => cases allowed
  | aggregate => cases allowed
  | localAggregate g a positive =>
    exact .inr ⟨g,a,positive,of_decide_eq_true allowed,rfl⟩

theorem audit_no_entries {plan rows} (ok : checkBatch .strict plan rows = .ok ()) :
    rows.flatMap Batch.Reply.entries = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro r mem
  rcases checkBatch_reply ok mem with ⟨_,_,rfl,_⟩ | ⟨_,_,_,impossible,_⟩
  · rfl
  · cases impossible

theorem selected_present {p session i j a} (ok : selected p session i j a = true)
    (covered : LocalActionCheck.covers j = true) :
    ∃ evidence, a = some evidence ∧ evidence.residual.owner = LocalActionCheck.owner session p i ∧
      evidence.residual.associated j = true := by
  cases a with
  | none => simp [selected,covered] at ok
  | some evidence =>
    simp [selected,covered,actionOwned] at ok
    exact ⟨evidence,rfl,ok⟩

theorem selected_owner {p session i j a} (ok : selected p session i j (some a) = true) :
    LocalActionCheck.covers j = true ∧ a.residual.owner = LocalActionCheck.owner session p i ∧
      a.residual.associated j = true := by
  simpa [selected, actionOwned, Bool.and_eq_true, and_assoc] using ok

/-- The issued inventory is the ordered projection of the actual answers.
For batch results `es` can be the proof-only counterfactual view; its
provenance and owners come from the original typed charged replies. -/
structure Used {q : Scope} (out : Ready q) (session : Nat) (p : Plan) (es : List Evidence) : Prop where
  inventory : out.localActions = es.filterMap Evidence.action?
  length : (jobs p).length = es.length
  indexed : ∀ i j e, (jobs p)[i]? = some j → es[i]? = some e →
    selected p.prepared session i j e.action? = true

theorem Used.atJob {q out session p es i j} (h : Used (q := q) out session p es)
    (atJob : (jobs p)[i]? = some j) (covered : LocalActionCheck.covers j = true) :
    ∃ r a, es[i]? = some r ∧ r.action? = some a ∧ a ∈ out.localActions ∧
      a.residual.owner = LocalActionCheck.owner session p.prepared i ∧ a.residual.associated j = true := by
  have within := (List.getElem?_eq_some_iff.mp atJob).1
  rw [h.length] at within
  have atRow := List.getElem?_eq_getElem within
  obtain ⟨a,localAt,owner,associated⟩ := selected_present (h.indexed i j _ atJob atRow) covered
  refine ⟨_,a,atRow,localAt,?_,owner,associated⟩
  rw [h.inventory]
  exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? atRow,localAt⟩

theorem Used.owner {q out session p es} (h : Used (q := q) out session p es) {a}
    (mem : a ∈ out.localActions) :
    ∃ i j r, (jobs p)[i]? = some j ∧ es[i]? = some r ∧ r.action? = some a ∧
      a.residual.owner = LocalActionCheck.owner session p.prepared i ∧ a.residual.associated j = true := by
  obtain ⟨r,seen,localAt⟩ := List.mem_filterMap.mp (h.inventory ▸ mem)
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp seen
  have within := (List.getElem?_eq_some_iff.mp atRow).1
  rw [← h.length] at within
  have atJob := List.getElem?_eq_getElem within
  have indexed := h.indexed i _ r atJob atRow
  rw [localAt] at indexed
  exact ⟨i,_,r,atJob,atRow,localAt,(selected_owner indexed).2⟩

theorem used_ordinary {q out session p es} (checked : check session p es = .ok ())
    (inventory : (out : Ready q).localActions = es.filterMap Evidence.action?) :
    Used out session p es :=
  ⟨inventory,check_length checked,fun _ _ _ a b => (check_at checked a b).2⟩

theorem used_batch {q out mode p rows} (checked : checkBatch mode p rows = .ok ())
    (inventory : (out : Ready q).localActions = rows.filterMap Batch.Reply.action?) :
    Used out p.owner.session p.mixed (rows.map Batch.Reply.counterfactual) := by
  refine ⟨?_,?_,?_⟩
  · rw [inventory,List.filterMap_map]
    congr 1
    funext r
    exact (Batch.Reply.counterfactual_action r).symm
  · rw [List.length_map]
    exact checkBatch_length checked
  · intro i j e atJob atRow
    obtain ⟨r,hit,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using atRow)
    rw [Batch.Reply.counterfactual_action]
    exact checkBatch_at checked atJob hit

end Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
