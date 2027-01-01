module

public import Zcash.Runtime.NU8CapacityCharged
public import Zcash.Runtime.NU8LocalBatchSlots
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Acceptance
open Parallel.SpendBatch (OwnedSession OwnedEntry TranscriptBad)
open NU8BatchPublication NU8BatchOwner

private theorem count_between {xs : List Charge} {lo hi : Nat}
    (order : xs.Pairwise (fun a b => a.ticket.sequence < b.ticket.sequence))
    (bounds : ∀ c ∈ xs, lo ≤ c.ticket.sequence ∧ c.ticket.sequence < hi) :
    xs.length ≤ hi - lo := by
  induction order generalizing lo with
  | nil => simp
  | @cons a xs order _ ih =>
    have first := bounds a List.mem_cons_self
    have tail := ih (lo := a.ticket.sequence + 1) (fun c mem =>
      ⟨Nat.succ_le_of_lt (order c mem), (bounds c (List.mem_cons_of_mem _ mem)).2⟩)
    simp only [List.length_cons]
    omega

/-- Command debits count distinct tickets in the actual issue interval.
The interval may include other legal owner work; no such gap restores credit. -/
theorem charge_count {d : Deployment} {origin exit : World} {cs : List Charge}
    (paid : (d.lock.state origin).Charges (d.lock.state exit) cs) :
    cs.length ≤ (d.lock.state exit).owner.issued.size - (d.lock.state origin).owner.issued.size := by
  apply count_between paid.ordered
  intro c mem
  exact ⟨paid.lower c mem, by simpa using
    (List.getElem?_eq_some_iff.mp (paid.issued c mem).2).choose⟩

/-- At the returned cut and at the final readback of that same deployed
owner, even a debit with no positive response has its original ticket and
frozen request. EOF, an audit mode change, or retirement between the two
cuts does not change the trace or the cap. -/
structure SessionDebits (d : Deployment) (origin exit : World) (cs : List Charge)
    {owner : OwnedSession cap} (path : owner.Coordinates) : Prop where
  returned : (d.lock.state origin).Charges (d.lock.state exit) cs
  closed : (d.lock.state origin).Charges (d.lock.state d.last) cs
  interval : cs.length ≤ (d.lock.state exit).owner.issued.size - (d.lock.state origin).owner.issued.size
  entries : ∀ c ∈ cs, ∃ entry : OwnedEntry, path.entries[c.ticket.sequence]? = some entry ∧
    entry.request = c.request

/-- Close the returned debits, rather than a replay of the successful calls. -/
theorem sessionDebits {d : Deployment} {origin exit : World} {cs : List Charge}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (returned : (d.lock.state origin).Charges (d.lock.state exit) cs)
    (ledger : Closed d path) (later : OwnerContinues d exit d.last) :
    SessionDebits d origin exit cs path :=
  ⟨returned, returned.frame .same later, charge_count returned,
    fun c mem => ledger.charged later (returned.issued c mem).2⟩

/-- Use the chronological recorded projection, including the zero-charge
stale slots and the paid calls of failed completions or private suffixes. -/
theorem RecordedPrefix.sessionDebits {d m root action old memo book xs origin exit trace}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (history : RecordedPrefix d m root action old memo book xs origin exit trace)
    (ledger : Closed d path) (later : OwnerContinues d exit d.last) :
    ∃ cs, RecordedPrefixCharges d action trace cs ∧ SessionDebits d origin exit cs path := by
  obtain ⟨cs,observed,returned⟩ := history.accounted
  exact ⟨cs,observed,Selection.sessionDebits returned ledger later⟩

/-- Security is a separate premise over the original owner's full closed
lifetime. In particular later audit identification is not used to erase
any earlier positive row. The same readback can be part of a larger lifetime. -/
theorem paid_excludes {d : Deployment} {owner : OwnedSession cap} {path : owner.Coordinates}
    {entries : List OwnedEntry} {lifetime : List Parallel.SpendBatch.Observation}
    (ledger : Closed d path) (earlier : path.observations ⊆ lifetime)
    (paid : ∀ entry ∈ entries, d.Paid entry) (safe : ¬ TranscriptBad lifetime) :
    ¬ TranscriptBad (entries.map OwnedEntry.observation) := by
  rintro ⟨_,mem,bad⟩
  obtain ⟨entry,atRow,rfl⟩ := List.mem_map.mp mem
  exact safe ⟨_,earlier (ledger.embedded (paid entry atRow)).2,bad⟩

end Zcash.Runtime.NU8Capacity.Selection

namespace Zcash.Runtime.NU8LocalBatch

open Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity NU8BatchWire
open Parallel.SpendBatch NU8BatchOwner

/-- Source-valid eligible members enter the real conditional wire and get
its positive certificate. The wire still executes the source-associated
local proof/Binding gate; no individual SpendAuth run or bad-event
exclusion is required for this direction. -/
theorem valid_conditional_group {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log s} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (source : GroupSlot check g) (slot : r.group = some g) (position : r.position = g.position)
    (job : r.job = .modern g.modern) (covered : LocalActionCheck.covers r.job = true)
    (eligible : Batch.eligible g = true) (opened : Idle lock token .conditional s) (hs : live s)
    (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) :
    At (selectedVisit h token check observe sapling r) s (fun result z => live z ∧ Idle lock token .conditional z ∧
      (lock.state s).Continues (lock.state z) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ cert,
        let row := Batch.Reply.localAggregate g (source.action.input.residual (actionOwner bp g.position)) cert
        result = .ok row ∧ BatchSlot .conditional bp r.position r.job row ∧ PositiveUse lock token row z) := by
  apply (group_visit io owner source slot position job covered eligible opened hs session room quota).weaken
  rintro _ _ ⟨live, idle, history, count, row, rfl, selected, use, positive⟩
  obtain ⟨cert,rfl⟩ := positive rfl
  exact ⟨live,idle,history,count,cert,rfl,selected,use⟩

end Zcash.Runtime.NU8LocalBatch
