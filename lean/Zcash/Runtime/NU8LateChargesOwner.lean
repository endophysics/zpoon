module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Runtime.NU8LateChargesPrimitives
public import Zcash.Runtime.NU8LateChargesPrimitives

public section
namespace Zcash.Runtime.NU8BatchOwner
open Zcash.Experimental.NU8 Parallel.SpendBatch Acceptance NU8Capacity
open Authorization.Shielded (Receipt)

/-- The issued token has been removed. This fact is about the owner's actual
returned cut, not about a different token for the same plan. -/
def Retired {h : Handle} (lock : LockModel h) (s : World) : Prop := (lock.state s).live = none

theorem Retired.frame {h : Handle} {lock : LockModel h} (retired : Retired lock s)
    (same : lock.state z = lock.state s) : Retired lock z := by
  simpa only [Retired,same] using retired

/-- The selected owner's original chunk partition. -/
def Handle.groupChunks (h : Handle) (g : Parallel.SpendBatch.Group p) : List (List Member) := g.chunks h.config.width

theorem LockModel.checked_strict_quota {h : Handle} (lock : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Except Failure (CheckedSpends g)}
    (strict : StrictStart h t s) (short : h.groupQuota < g.members.length)
    (ran : runChecked h t g s = .ok result z) :
    ReachedCharges h t g s [] ∧ (lock.state s).Charges (lock.state z) [] :=
  lock.runChecked_preflight (fun mode _ _ started ⟨_, funded⟩ =>
    Nat.not_le_of_lt short (funded (strict mode _ _ started))) ran

/-- The actual local aggregate completed on this allocation. Admissibility
and the selected mathematical equation are read through the evaluator law. -/
def AggregateRead (request : ReservedChunk) (row : TicketReadback) (accepted : Bool) : Prop :=
  ∃ (bytes : ByteArray) (extent : 16 * request.opportunity.drawCount = bytes.size) (reply : SamplerReply),
    row.allocation = .bytes bytes ∧ row.aggregate = .reply reply ∧
    reply = request.opportunity.evaluate (request.opportunity.rawOfAllocation bytes extent) ⟨.available,.exact⟩ ∧
    reply.verdict = .ok accepted

/-- A positive row ran no individual checks; a negative row stores the exact
canonical ordered decisions and identifies the first rejected original Action. -/
inductive ConditionalRow (request : ReservedChunk) (row : TicketReadback) : Option Nat → Prop where
  | positive (aggregate : AggregateRead request row true) (individual : row.individual = .notRun) :
      ConditionalRow request row none
  | negative (aggregate : AggregateRead request row false)
      (individual : row.individual = .reply
        ((serialReceipts Member.individual request.opportunity.members).map Receipt.accepted))
      (failure : firstRejected (serialReceipts Member.individual request.opportunity.members) = some position) :
      ConditionalRow request row (some position)

/-- Terminal rows in the selected width partition order, with the first
rejected original Action across the actual funded negative chunks. -/
inductive ConditionalRows (ledger : List (ReservedChunk × TicketReadback)) :
    Nat → List (List Member) → Option Nat → Prop where
  | nil : ConditionalRows ledger seq [] none
  | cons (atRow : ledger[seq]? = some (request, row))
      (owned : request.mode = .conditional ∧ request.opportunity.members = members)
      (head : ConditionalRow request row own)
      (tail : ConditionalRows ledger (seq + 1) rest first) :
      ConditionalRows ledger seq (members :: rest) (own.or first)

/-- An independent sufficient negative aggregate condition at an original
partition chunk. Coefficients and their prior history are those admitted at
that chunk; the condition is the negation of the exact aggregate equation,
not a worker receipt or a checker failure. -/
def ForcesFallback (members : List Member) : Prop :=
  ∀ (o : Opportunity), o.members = members → ∀ raw : o.Raw,
    Admitted o.prior.values raw → ¬ o.idealEquation raw

/-- For an invalid singleton, the existing exact-group theorem rules out a
positive aggregate on every admitted draw. The premise is the original
individual decision, not a returned aggregate receipt. -/
theorem singleton_forcesFallback {m : Member} (invalid : m.individual = false) :
    ForcesFallback [m] := by
  intro o singleton raw admitted equation
  exact o.singleton_no_error raw singleton ⟨admitted,equation,by simp [singleton,invalid]⟩

/-- A published conditional-positive certificate is not an individual
verdict. The familiar bad-event exclusion applies to the actual observations
returned by the owner; valid-input progress needs no such assumption. -/
theorem LockModel.conditional_positive {h : Handle} (lock : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {s z} {cert : Positive g}
    (ran : runChecked h t g s = .ok (.ok (.inr cert)) z) :
    (lock.state s).Continues (lock.state z) ∧
      (∀ e ∈ cert.entries, (lock.state z).HasEntry e) ∧
      (¬ TranscriptBad cert.observations → g.members.all Member.individual = true) := by
  obtain ⟨path, entries⟩ := lock.runChecked_entries ran
  exact ⟨path,entries,cert.all_individual⟩

private theorem State.Continues.lookupTrace {s z : State session cap} {i : Nat} (path : s.Continues z)
    (atRow : s.trace[i]? = some (request,row)) : z.trace[i]? = some (request,row) := by
  obtain ⟨issued, terminal⟩ := List.getElem?_zip_eq_some.mp atRow
  exact List.getElem?_zip_eq_some.mpr ⟨lookup_prefix path.monotone.1 issued, lookup_prefix path.monotone.2 terminal⟩

private theorem ConditionalRows.mono {s z : State session cap} (path : s.Continues z)
    (rows : ConditionalRows s.trace seq chunks first) : ConditionalRows z.trace seq chunks first := by
  induction rows with
  | nil => exact .nil
  | cons atRow owned head _ ih => exact .cons (path.lookupTrace atRow) owned head ih

private theorem ConditionalRows.forced (rows : ConditionalRows ledger seq chunks first)
    (negative : ∃ members ∈ chunks, ForcesFallback members) : first.isSome = true := by
  induction rows with
  | nil => simp at negative
  | @cons seq request row members own rest first _ owned head _ ih =>
    cases head with
    | negative => rfl
    | positive aggregate =>
      obtain ⟨target, mem, forces⟩ := negative
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨bytes,extent,reply,_,_,eval,yes⟩ := aggregate
        have completed := request.opportunity.completed (eval ▸ yes)
        exact (forces _ owned.2 _ completed.1 (completed.2.1.mpr rfl)).elim
      · exact ih ⟨target,later,forces⟩

private theorem ConditionalRows.allPositive (rows : ConditionalRows ledger seq chunks first)
    (empty : first = none) (lower : seq ≤ i) (upper : i < seq + chunks.length)
    (found : ledger[i]? = some (request,row)) : AggregateRead request row true := by
  induction rows generalizing i with
  | nil => simp at upper; omega
  | @cons seq a b members own rest first atRow _ head _ ih =>
    cases head with
    | negative => cases empty
    | positive checked =>
      by_cases same : i = seq
      · subst i
        cases Option.some.inj (found.symm.trans atRow)
        exact checked
      · simp only [List.length_cons] at upper
        exact ih empty (by omega) (by omega) found

/-- A negative aggregate actually reached inside this command cannot be
read back as part of a conditional-positive group result. This direction
needs no universal hypothesis about the outcome of other admissible draws. -/
theorem ConditionalRows.negative (rows : ConditionalRows ledger seq chunks first)
    (lower : seq ≤ i) (upper : i < seq + chunks.length)
    (found : ledger[i]? = some (request,row)) (negative : AggregateRead request row false) :
    first.isSome = true := by
  cases first with
  | some => rfl
  | none =>
    obtain ⟨_,_,reply,_,atReply,_,yes⟩ := rows.allPositive rfl lower upper found
    obtain ⟨_,_,other,_,atOther,_,no⟩ := negative
    have same := AggregateReadback.reply.inj (atReply.symm.trans atOther)
    have impossible := Except.ok.inj (yes.symm.trans ((congrArg SamplerReply.verdict same).trans no))
    cases impossible

private def ChunkAnswer.rejected : {mode : Mode} → ChunkAnswer o mode → Option Nat
  | _, .fallback i => some i
  | _, .positive .. | _, .audit .. => none

private theorem ChunkAnswer.rejected_cast {mode other : Mode} (same : mode = other) (answer : ChunkAnswer o mode) :
    (same ▸ answer : ChunkAnswer o other).rejected = answer.rejected := by
  cases same
  rfl

private theorem complete_conditional {r : ReservedChunk} {seq : Nat} {i : ChunkInput r history seq}
    (conditional : r.mode = .conditional) (funded : r.opportunity.members.length ≤ left) :
    ∃ done, (i.compute left).2 = .ok done ∧
      ConditionalRow r (i.compute left).1 done.answer.rejected := by
  classical
  let o := r.opportunity
  let raw := o.rawOfAllocation i.bytes i.extent
  let reply := evaluateLocalCore o.members o.drawCount o.prior (localDraws i.bytes o.drawCount i.extent) exactOps
  have semantics : reply = o.evaluate raw exactOps := o.evaluateLocal_eq_evaluate raw exactOps
  have screen : Admitted o.prior.values raw := i.screen
  have extent : 16 * r.opportunity.drawCount = i.bytes.size := i.extent
  have decided : reply.verdict = .ok (decide (o.idealEquation raw)) := by
    rw [semantics]
    simp [Opportunity.evaluate,exactOps,screen]
  have noShort := Nat.not_lt_of_ge funded
  simp only [ChunkInput.compute,complete,Id.run]
  rw [dite_eq_left extent]
  split
  · rename_i result
    change reply.verdict = .error _ at result
    rw [decided] at result
    cases result
  · rename_i accepted result
    have read (row : TicketReadback) (allocation : row.allocation = .bytes i.bytes)
        (aggregate : row.aggregate = .reply reply) : AggregateRead r row accepted :=
      ⟨i.bytes,i.extent,reply,allocation,aggregate,semantics,result⟩
    split <;> rename_i mode
    · cases conditional.symm.trans mode
    · cases accepted with
      | true =>
        simp only [↓reduceDIte]
        refine ⟨_,rfl,?_⟩
        rw [ChunkAnswer.rejected_cast]
        exact .positive (read _ rfl rfl) i.notRun
      | false =>
        simp only [Bool.false_eq_true,↓reduceDIte,ite_eq_right noShort]
        split <;> rename_i rejected
        · refine ⟨_,rfl,?_⟩
          rw [ChunkAnswer.rejected_cast]
          exact .negative (read _ rfl rfl) rfl rejected
        · have valid := (firstRejected_none Member.individual o.members).mp rejected
          have positive := semantics.trans (o.all_valid_positive raw i.screen valid)
          cases Except.ok.inj (result.symm.trans (congrArg SamplerReply.verdict positive))

private theorem ChunkAnswer.cost_bound {mode : Mode} (answer : ChunkAnswer o mode) :
    answer.individualCost ≤ o.members.length := by
  cases answer <;> simp [individualCost]

private def Collected.rejected {g : Parallel.SpendBatch.Group p} (a : Collected g .conditional chunks) : Option Nat :=
  match a with
  | .error i => some i
  | .ok _ => none

private theorem Collected.rejected_cons {g : Parallel.SpendBatch.Group p} {o : Opportunity}
    (same : o.plan = p ∧ o.group.position = g.position) (head : ChunkAnswer o .conditional)
    (tail : Collected g .conditional chunks) :
    (Collected.cons same head tail).rejected = head.rejected.or tail.rejected := by
  cases head with
  | fallback => rfl
  | positive => cases tail <;> rfl

set_option maxHeartbeats 800000 in
private theorem LocalOperations.walkConditional {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p} {admitted : g.WorkerAdmitted}
    {invocation funded before chunks exact prior fits history left s}
    (opened : OpenGroup lock t .conditional s) (hs : live s)
    (room : (lock.state s).owner.issued.size + chunks.length ≤ h.cap)
    (quota : chunks.flatten.length ≤ left) :
    At (walk h t g admitted .conditional invocation funded before chunks exact prior fits history left) s
      (fun a z => live z ∧ OpenGroup lock t .conditional z ∧
        (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + chunks.length ∧
        ∃ out, a = .ok out ∧
          ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size chunks out.rejected) := by
  induction chunks generalizing before prior history left s with
  | nil => exact At.pure ⟨hs,opened,rfl,_,rfl,.nil⟩
  | cons head rest ih =>
    let o : Opportunity := ⟨p,g,h.config.width,before,head,rest,exact,admitted.withinWorker,
      admitted.admittedKeys,prior,fits⟩
    let r : ReservedChunk := ⟨o,.conditional,h.config.quota,.local,invocation,ByteArray.empty,admitted,funded⟩
    have enough : (lock.state s).owner.issued.size < h.cap := by simp at room; omega
    have fitsHead : head.length ≤ left := by simp at quota; omega
    simp only [NU8BatchOwner.walk]
    apply (io.chunkResolved (r := r) opened hs enough (fun no => Mode.noConfusion no.1)
      (fun i => (complete_conditional (i := i) rfl fitsHead).imp fun _ h => h.1)).bind
    intro a u ⟨hu,marked,count,input,done,doneEq,computation,seen⟩
    have row : ConditionalRow r (input.compute left).1 done.answer.rejected := by
      obtain ⟨d,computed,read⟩ := complete_conditional (i := input) rfl fitsHead
      exact Except.ok.inj (computed.symm.trans computation) ▸ read
    have enoughTail : rest.flatten.length ≤ left - done.answer.individualCost := by
      have cost : done.answer.individualCost ≤ head.length := done.answer.cost_bound
      simp only [List.flatten_cons,List.length_append] at quota
      omega
    rw [doneEq]
    have nextFits : done.next.size ≤ (before ++ [head]).flatten.length := by
      have draws : o.drawCount ≤ head.length := encodingPrefixLength_le head
      simp only [done.grows,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append]
      exact Nat.add_le_add fits draws
    obtain ⟨tail,z,ran,hz,active,paid,out,outEq,rows⟩ :=
      ih (before := before ++ [head]) (prior := done.next) (history := done.bytes) (fits := nextFits)
        (exact := by simpa only [List.append_assoc,List.singleton_append] using exact)
        marked hu (by simp at room ⊢; omega) enoughTail
    have history := (lock.walk_charges ran).choose_spec.2.1.history
    subst tail
    refine ⟨_,z,bind_run ran rfl,hz,active,by simp only [List.length_cons] at paid ⊢; omega,_,rfl,?_⟩
    rw [Collected.rejected_cons]
    have reached : (lock.state z).trace[(lock.state s).owner.issued.size]? = some (r,(input.compute left).1) :=
      (congrArg (fun seq : Nat => (lock.state z).trace[seq]? = some (r,(input.compute left).1))
        input.number).mp (history.lookupTrace seen)
    exact .cons reached ⟨rfl,rfl⟩ row (by rw [← count]; exact rows)

set_option maxHeartbeats 900000 in
/-- The selected conditional owner, with sufficient lifetime and individual
quota, runs the whole original partition and returns either a positive
certificate or an ordered individual fallback rejection. A negative chunk
does not bypass later chunks or the real retirement callback. -/
theorem LocalOperations.conditional_group {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t .conditional s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted) :
    At (runChecked h t g) s (fun a z => live z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ((∃ cert, a = .ok (.inr cert) ∧ Idle lock t .conditional z ∧
        ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size (h.groupChunks g) none) ∨
      ∃ site, a = .error (.rejected (.actionSpend g.occurrence .ironwood site)) ∧ Retired lock z ∧
        ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size (h.groupChunks g) (some site))) := by
  unfold runChecked runWith
  apply (io.start session opened hs).bind
  rintro a u ⟨hu,opened,count,invocation,rfl⟩
  have keys : g.members.all NU8SpendBatch.keyAdmitted = true :=
    List.all_eq_true.mpr fun m hm => (NU8SpendBatch.keyAdmitted_iff m).mpr (admitted.admittedKeys m hm)
  have sizes : g.members.all (fun m => decide (m.signature.size = 64)) = true :=
    List.all_eq_true.mpr fun m hm => decide_eq_true (admitted.signatureSize m hm)
  have funded : Mode.conditional = .strict → g.members.length ≤ h.config.quota.val := fun no => nomatch no
  have collect : ∃ (v : World) (out : Collected g .conditional (h.groupChunks g)),
      collectWithResult h t g id .conditional invocation u =
        .ok (Collected.result g h.config.width id .conditional out) v ∧
      live v ∧ OpenGroup lock t .conditional v ∧
      (lock.state v).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ConditionalRows (lock.state v).trace (lock.state s).owner.issued.size (h.groupChunks g) out.rejected := by
    have groupQuota : (g.chunks h.config.width).flatten.length ≤ h.config.quota.val := by
      simpa only [Group.chunks,partition_exact, Handle.groupQuota] using quota
    obtain ⟨a,v,walked,hv,still,paid,out,rfl,rows⟩ :=
      io.walkConditional (g := g) (admitted := admitted) (funded := funded)
        (before := []) (exact := rfl) (prior := DrawHistory.empty) (fits := Nat.le_refl 0)
        (history := ByteArray.empty) opened hu (by rw [count]; exact room) groupQuota
    refine ⟨v,out,?_,hv,still,by rw [paid,count]; rfl,count ▸ rows⟩
    unfold collectWithResult
    simp only [admitted.nonempty,admitted.withinWorker,keys,sizes,dite_eq_left funded,↓reduceDIte]
    exact bind_run walked rfl
  obtain ⟨v,out,collected,hv,⟨modeAt,current,isLive,ok,_,settled⟩,spent,rows⟩ := collect
  cases out with
  | ok positive =>
    let cert : Positive g := ⟨positive.observations,
      positive.ordered.trans (partition_exact h.config.width g.members),
      positive.bound,positive.positive,positive.matching,positive.entries,positive.entriesExact⟩
    have completed : collectWithResult h t g id .conditional invocation u = .ok (.ok (.inr cert)) v := collected
    obtain ⟨answer,z,finished,hz,value,ended⟩ :=
      io.mutex false (fun s l => (true,some (s.finishGroup l))) (fun _ _ h => State.Transition.finishGroup h)
        v current hv isLive ok
    change answer = true at value
    subst answer
    change lock.state z = (lock.state v).finishGroup current at ended
    refine ⟨.ok (.inr cert),z,?_,hz,by rw [ended]; exact spent,Or.inl ⟨cert,rfl,?_,?_⟩⟩
    · apply bind_run
      · apply without_handler
        exact bind_run completed (bind_run finished rfl)
      · rfl
    · exact ⟨by rw [ended]; exact modeAt,{current with busy := false},by rw [ended]; rfl,ok,rfl,settled⟩
    · simpa only [ended,State.finishGroup,State.trace,Collected.rejected] using rows
  | error site =>
    obtain ⟨⟨⟩,z,finished,hz,_,ended⟩ :=
      io.mutex () (fun s _ => ((),some (s.retire .cancelled))) (fun _ _ _ => State.Transition.cancel)
        v current hv isLive ok
    change lock.state z = (lock.state v).retire .cancelled at ended
    have noPending : lock.state z = {lock.state v with live := none} := by
      simp [ended,State.retire,isLive,settled]
    refine ⟨_,z,?_,hz,by rw [noPending]; exact spent,Or.inr ⟨site,rfl,?_,?_⟩⟩
    · apply bind_run
      · apply without_handler
        exact bind_run collected (bind_run finished rfl)
      · rfl
    · simp [Retired,noPending]
    · simpa only [noPending,State.trace,Collected.rejected] using rows

/-- Under adequate resources and an independently negative completed chunk,
the actual checked owner refuses with the ordered individual result. Its
issued attempts and terminal rows remain on the returned owner. -/
theorem LocalOperations.conditional_fallback {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t .conditional s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (negative : ∃ members ∈ h.groupChunks g, ForcesFallback members) :
    At (runChecked h t g) s (fun a z => live z ∧ Retired lock z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ site, a = .error (.rejected (.actionSpend g.occurrence .ironwood site)) ∧
        ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size (h.groupChunks g) (some site)) := by
  apply (io.conditional_group session opened hs room quota admitted).weaken
  rintro a z ⟨hz,charges,⟨_,_,_,rows⟩ | ⟨site,eq,retired,rows⟩⟩
  · cases rows.forced negative
  · exact ⟨hz,retired,charges,site,eq,rows⟩

/-- Absence at the stale start's mutex read. In addition to lock/entropy
availability of a live token, an unmatched callback returns its stale
default without installing a write. No conclusion assumes a retry verdict. -/
structure RetiredOperations (live : World → Prop) {h : Handle} (lock : LockModel h) (t : Token p) where
  private missing : ∀ {α : Type} (refused : α) (step : State h.session h.cap → Live → Update h.session h.cap α)
    s, live s → Retired lock s →
    At (withLive h t refused step) s (fun a z => live z ∧ a = refused ∧ lock.state z = lock.state s)

/-- At the returned retired cut, retrying the same token issues nothing;
even an identical plan cannot reuse that token's completed reservation. -/
theorem RetiredOperations.stale_retry {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : RetiredOperations live lock t) (retired : Retired lock s) (hs : live s)
    (g : Parallel.SpendBatch.Group p) :
    At (runChecked h t g) s (fun result z => live z ∧ Retired lock z ∧
      result = .error (.stale "SpendAuth batch stale generation") ∧
      ReachedCharges h t g s [] ∧ lock.state z = lock.state s) := by
  obtain ⟨a,z,started,hz,result,same⟩ :=
    io.missing (.error stale) (fun state l => state.startGroup l p.owner.session) s hs retired
  subst a
  exact ⟨.error stale,z,bind_run started rfl,hz,by simpa only [Retired,same] using retired,
    rfl,.inl ⟨stale,z,started,rfl⟩,same⟩

/-- The actual rejected funded command and its stale retry run on the same
returned owner. The first call's reservations remain charged; the retry
issues no reservation and leaves every terminal row intact. -/
theorem LocalOperations.fallback_then_stale {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) (retry : RetiredOperations live lock t)
    {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t .conditional s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (negative : ∃ members ∈ h.groupChunks g, ForcesFallback members) :
    ∃ (site : Nat) (u z : World) (cs : List Charge),
      runChecked h t g s = .ok (.error (.rejected (.actionSpend g.occurrence .ironwood site))) u ∧
      runChecked h t g u = .ok (.error (.stale "SpendAuth batch stale generation")) z ∧
      ReachedCharges h t g s cs ∧ ReachedCharges h t g u [] ∧
      (lock.state s).Charges (lock.state z) cs ∧ live z ∧ Retired lock z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size (h.groupChunks g) (some site) := by
  obtain ⟨_,u,refused,hu,retired,count,site,rfl,rows⟩ :=
    io.conditional_fallback session opened hs room quota admitted negative
  obtain ⟨_,z,stale,hz,still,rfl,none,same⟩ := retry.stale_retry retired hu g
  obtain ⟨cs,observed,paid,_⟩ := lock.runChecked_charges refused
  refine ⟨site,u,z,cs,refused,stale,observed,none,?_,hz,still,?_⟩
  · rw [same]; exact paid
  · rw [same]; exact ⟨count,rows⟩

end Zcash.Runtime.NU8BatchOwner
