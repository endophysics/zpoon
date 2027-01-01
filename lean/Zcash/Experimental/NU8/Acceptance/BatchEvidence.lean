module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Publication

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Batch

open Parallel.SpendBatch Authorization.Shielded Zcash.Types
open Zcash.Transaction.V7.Shielded
open MixedShielded (Evidence association ActionEvidence)

abbrev Group := Parallel.SpendBatch.Group

/-- The residual provider can report only the two reached non-SpendAuth
roles. In particular, its reply cannot stand in for a complete bundle. -/
structure Residual where
  derived : Hash32
  proof : Receipt
  binding : Receipt

def Residual.proofCall (g : Group p) (rows : List (List Hash32)) : Call :=
  ⟨.aggregateProof, .proof rows
    (g.bundle.source.body.auth.proof.extract g.bundle.source.owner.authCursor.bytes)⟩

def Residual.bindingCall (g : Group p) (derived : Hash32) : Call :=
  ⟨.binding, .signature derived g.bundle.binding.message g.bundle.binding.signature⟩

def Residual.associated (g : Group p) (e : Residual) : Bool :=
  match e.proof.call.args, g.bundle.source.body.effects.flags with
  | .proof rows _, some flags =>
    decide (Protocol.FlagsShape g.bundle.pool flags) &&
    actionRowsValid g.bundle flags g.bundle.actions rows &&
    decide (e.proof.call = proofCall g rows ∧ e.binding.call = bindingCall g e.derived)
  | _, _ => false

def Residual.accepted (e : Residual) : Bool := e.proof.accepted && e.binding.accepted

/-- These rows are distinct evidence constructors; no synthetic native
receipt is introduced by collecting or authenticating an aggregate. -/
inductive Reply (p : Parallel.Plan) where
  | individual (evidence : Evidence) (audited : Bool := false)
  | aggregate (group : Group p) (residual : Residual) (positive : Positive group)
  | localAggregate (group : Group p) (residual : LocalActionCheck.Residual) (positive : Positive group)

def localBatchView (a : LocalActionCheck.Residual) : Residual :=
  ⟨a.bindingKey, ⟨a.proofCall,true⟩, ⟨a.bindingCall,true⟩⟩

def Reply.observations : Reply p → List Observation
  | .individual .. => []
  | .aggregate _ _ positive => positive.observations
  | .localAggregate _ _ positive => positive.observations

def Reply.entries : Reply p → List OwnedEntry
  | .individual .. => []
  | .aggregate _ _ positive => positive.entries
  | .localAggregate _ _ positive => positive.entries

def Reply.audited : Reply p → Bool
  | .individual _ yes => yes
  | _ => false

def Reply.observed : Reply p → Evidence
  | .individual e _ => e
  | .aggregate _ e _ => .mk e.derived [e.proof,e.binding]
  | .localAggregate _ a _ => .conditionalAction a [] (by simp)

def Reply.local? : Reply p → Option LocalSaplingCheck.Evidence
  | .individual e _ => e.local?
  | _ => none

def Reply.action? : Reply p → Option ActionEvidence
  | .individual e _ => e.action?
  | .aggregate .. => none
  | .localAggregate _ a _ => some (.conditional a)

structure Answers (p : Parallel.Plan) where
  scripts : Policy.Answers
  old : OldScript.Transcript
  shielded : List (Reply p)
  recovery : Economics.Replies

def Answers.observations (r : Answers p) : List Observation :=
  r.shielded.flatMap Reply.observations

def Answers.entries (r : Answers p) : List OwnedEntry := r.shielded.flatMap Reply.entries

theorem Answers.entries_exact (r : Answers p) :
    r.entries.map OwnedEntry.observation = r.observations := by
  simp only [Answers.entries,Answers.observations,List.map_flatMap]
  congr 1
  funext reply
  cases reply with
  | individual => rfl
  | aggregate _ _ positive => exact positive.entriesExact
  | localAggregate _ _ positive => exact positive.entriesExact

theorem Answers.entries_positive (r : Answers p) (e : OwnedEntry) (found : e ∈ r.entries) :
    e.trial.sample.reply.verdict = .ok true := by
  obtain ⟨answer,_,mem⟩ := List.mem_flatMap.mp found
  cases answer with
  | individual => simp [Reply.entries] at mem
  | aggregate _ _ positive =>
    apply positive.positive e.observation
    rw [← positive.entriesExact]
    exact List.mem_map_of_mem mem
  | localAggregate _ _ positive =>
    apply positive.positive e.observation
    rw [← positive.entriesExact]
    exact List.mem_map_of_mem mem

def Answers.audited (r : Answers p) : Bool := r.shielded.any Reply.audited

def eligible (g : Group p) : Bool := !g.members.isEmpty && g.members.length ≤ 16

/-- Association consumes the exact source order. The dependent group has the
same plan as the whole vector; its physical slot must equal the slot that
is being discharged even if two bundles have the same encoded payload. -/
def check (i : Nat) (j : MixedShielded.Job) : Reply p → Except MixedShielded.Failure Unit
  | .individual e _ =>
    if association j e then
      if e.receipts.all Receipt.accepted then .ok () else .error (.invalid j.occurrence)
    else .error .association
  | .aggregate g e _ =>
    if g.position == i && eligible g && Residual.associated g e then
      if e.accepted then .ok () else .error (.invalid j.occurrence)
    else .error .association
  | .localAggregate g a _ =>
    if g.position == i && eligible g && Residual.associated g (localBatchView a) &&
      decide (a.spendCalls = g.members.map Member.call) then .ok () else .error .association

def scan : Nat → List MixedShielded.Job → List (Reply p) → Except MixedShielded.Failure Unit
  | _, [], [] => .ok ()
  | i, j :: js, r :: rs => check i j r >>= fun _ => scan (i+1) js rs
  | _, _, _ => .error .association

def finish (p : Parallel.Plan) (r : List (Reply p)) : Except MixedShielded.Failure Unit := do
  let _ ← scan 0 p.shielded r
  if MixedShielded.owners p.mixed.prepared Reply.local? 0 p.shielded r &&
      MixedShielded.actionOwners p.mixed.prepared (some p.owner.session) Reply.action? 0 p.shielded r then .ok ()
  else .error .association

theorem finish_scan {p : Parallel.Plan} {r : List (Reply p)} (ok : finish p r = .ok ()) :
    scan 0 p.shielded r = .ok () := by
  cases h : scan 0 p.shielded r with
  | ok u => cases u; rfl
  | error f => simp [finish,h,bind,Except.bind] at ok

theorem finish_owners {p : Parallel.Plan} {r : List (Reply p)} (ok : finish p r = .ok ()) :
    MixedShielded.owners p.mixed.prepared Reply.local? 0 p.shielded r = true := by
  have scanned := finish_scan ok
  have both : MixedShielded.owners p.mixed.prepared Reply.local? 0 p.shielded r &&
      MixedShielded.actionOwners p.mixed.prepared (some p.owner.session) Reply.action? 0 p.shielded r := by
    simpa [finish,scanned,bind,Except.bind] using ok
  exact (Bool.and_eq_true_iff.mp both).1

theorem finish_actionOwners {p : Parallel.Plan} {r : List (Reply p)} (ok : finish p r = .ok ()) :
    MixedShielded.actionOwners p.mixed.prepared (some p.owner.session) Reply.action? 0 p.shielded r = true := by
  have scanned := finish_scan ok
  have both : MixedShielded.owners p.mixed.prepared Reply.local? 0 p.shielded r &&
      MixedShielded.actionOwners p.mixed.prepared (some p.owner.session) Reply.action? 0 p.shielded r := by
    simpa [finish,scanned,bind,Except.bind] using ok
  exact (Bool.and_eq_true_iff.mp both).2

theorem member_meaning (g : Group p) (r : Receipt)
    (mem : r ∈ g.members.map (fun m => m.receipt m.individual)) (yes : r.accepted = true) :
    LocalActionCheck.ValidSpend r.call := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp mem
  exact yes

/-- Strict fallback supplies its genuinely returned, ordered decisions.
    Conditional success supplies the funded positive journal, not a row
    of asserted individual decisions. Neither branch reruns verification. -/
def localOwnerReply (g : Group p) (a : LocalActionCheck.Residual)
    (owned : Sum {rs : List Receipt // rs = serialReceipts Member.individual g.members} (Positive g)) :
    Except MixedShielded.Failure (Reply p) :=
  match owned with
  | .inr positive => .ok (.localAggregate g a positive)
  | .inl actual =>
    if decide (a.owner = LocalActionCheck.owner p.owner.session p.mixed.prepared g.position) then
      if same : a.spendCalls = g.members.map Member.call then
        if accepted : actual.val.all Receipt.accepted = true then
          .ok (.individual (.localAction ⟨a, by
            intro c mem
            rw [same] at mem
            obtain ⟨m, atMember, rfl⟩ := List.mem_map.mp mem
            have seen : m.receipt m.individual ∈ actual.val := by
              rw [actual.property]
              exact List.mem_map_of_mem atMember
            exact List.all_eq_true.mp accepted _ seen⟩) true)
        else
          let first := firstRejected actual.val
          have reached : first.isSome = true := by
            cases found : first with
            | some _ => rfl
            | none =>
              have absent : firstRejected (serialReceipts Member.individual g.members) = none := by
                simpa only [first, actual.property] using found
              have all := (firstRejected_none Member.individual g.members).mp absent
              exact (accepted (by
                simpa only [actual.property, serialReceipts, List.all_map, Function.comp_def, Member.receipt]
                  using all)).elim
          .error (.invalidSpend g.occurrence (first.get reached))
      else .error .association
    else .error .association

/-- Used exclusively in propositions: what the serial SpendAuth verifier
would have reported at the covered sites. The byte-level worker never calls
this function or emits these counterfactual rows. -/
noncomputable def Reply.counterfactual : Reply p → Evidence
  | .individual e _ => e
  | .aggregate g e _ => .mk e.derived
    (e.proof :: g.members.map (fun m => m.receipt m.individual) ++ [e.binding])
  | .localAggregate g a _ =>
    .conditionalAction a (g.members.map (fun m => m.receipt m.individual)) (member_meaning g)

theorem Reply.counterfactual_local (r : Reply p) : r.counterfactual.local? = r.local? := by
  cases r <;> rfl

theorem Reply.counterfactual_action (r : Reply p) : r.counterfactual.action? = r.action? := by
  cases r <;> rfl

private theorem member_calls (xs : List Member) :
    (xs.map (fun m => m.receipt m.individual)).map (·.call) = xs.map Member.call := by
  simp [List.map_map, Function.comp_def, Member.receipt]

private theorem member_accepts (xs : List Member) :
    (xs.map (fun m => m.receipt m.individual)).all Receipt.accepted = xs.all Member.individual := by
  simp [List.all_map, Function.comp_def, Member.receipt]

theorem group_at (g : Group p) : p.shielded[g.position]? = some (.modern g.modern) := by
  obtain ⟨j, hit, eq⟩ := (Parallel.Plan.at_exact (p := p) (f := .shielded) (xs := p.shielded) rfl).mp g.original
  have input := congrArg (fun t : Parallel.Task .shielded => t.input) eq
  change g.task.input = j at input
  change p.shielded[g.position]? = some j at hit
  rw [← input,g.modernAt] at hit
  exact hit

private theorem residual_association {g : Group p} {e : Residual} {cert : Positive g}
    (checked : Residual.associated g e = true) :
    association (.modern g.modern) (Reply.aggregate g e cert).counterfactual = true := by
  change (Authorization.Shielded.Answer.mk g.modern e.derived _).checked = true
  rw [Authorization.Shielded.Answer.checked, g.bundleAt]
  cases args : e.proof.call.args with
  | signature => simp [Residual.associated,args] at checked
  | proof rows bytes =>
    cases flag : g.bundle.source.body.effects.flags with
    | none => simp [Residual.associated,args,flag] at checked
    | some flags =>
      simp only [Residual.associated,args,flag,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨shape,valid⟩,hp,hb⟩ := checked
      apply checkAction_iff.mpr
      refine ⟨flags,rows,flag,?_,shape,valid,?_⟩
      · change actionReceiptRows (e.proof :: _) = some rows
        rw [← actionCallRows_map]
        simp [actionCallRows,hp,Residual.proofCall]
      · simp only [Reply.counterfactual,Evidence.receipts,List.map_cons,List.map_append,member_calls]
        have padded := g.calls rows e.derived
        rw [hp,hb]
        rw [ActionPlan.calls]
        -- The rows are read back by exact positions from a vector of the same length.
        have len := actionRowsValid_length valid
        have reproduce : g.bundle.actions.zipIdx.map
            (fun (a, i) => (actionAdapterFromRows rows e.derived).row g.bundle i a) = rows := by
          apply List.ext_getElem?
          intro i
          simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add,Option.map_map]
          by_cases h : i < g.bundle.actions.length
          · have h' : i < rows.length := len ▸ h
            simp [List.getElem?_eq_getElem h,List.getElem?_eq_getElem h',actionAdapterFromRows]
          · have h' : rows.length ≤ i := len ▸ Nat.le_of_not_gt h
            simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h),List.getElem?_eq_none_iff.mpr h']
        rw [reproduce]
        change _ = g.bundle.callsWith rows e.derived
        rw [padded]
        rfl

private theorem local_residual_association {g : Group p} {a : LocalActionCheck.Residual}
    {cert : Positive g} (checked : Residual.associated g (localBatchView a) = true) :
    association (.modern g.modern) (Reply.localAggregate g a cert).counterfactual = true := by
  have observed := residual_association (cert := cert) checked
  exact observed

/-- Inversion of the ordered collector uses the decisive slot equality,
not equality of encoded payloads supplied by a foreign provider. -/
theorem scan_sound {p : Parallel.Plan} {i : Nat} {js : List MixedShielded.Job} {rs : List (Reply p)}
    (original : ∀ k j, js[k]? = some j → p.shielded[i+k]? = some j)
    (done : scan i js rs = .ok ()) (safe : ¬ TranscriptBad (rs.flatMap Reply.observations)) :
    MixedShielded.Covered js (rs.map Reply.counterfactual) := by
  induction js generalizing i rs with
  | nil => cases rs <;> simp_all [scan, MixedShielded.Covered.nil]
  | cons j js ih =>
    cases rs with
    | nil => simp [scan] at done
    | cons r rs =>
      have later : ∀ k j, js[k]? = some j → p.shielded[(i+1)+k]? = some j := by
        intro k j atK
        simpa [Nat.add_comm k 1,Nat.add_assoc] using original (k+1) j (by simpa using atK)
      have safeTail : ¬ TranscriptBad (rs.flatMap Reply.observations) := by
        rintro ⟨o,seen,bad⟩
        exact safe ⟨o,List.mem_append_right _ seen,bad⟩
      simp only [scan, Zcash.Transaction.V7.Shielded.Laws.bind_ok] at done
      obtain ⟨_,head,tail⟩ := done
      cases r with
      | individual e _ =>
        simp only [check] at head
        split at head
        · rename_i associated
          split at head
          · exact .cons associated (by assumption) (ih later tail safeTail)
          · contradiction
        · contradiction
      | aggregate g e cert =>
        simp only [check] at head
        split at head
        · rename_i checked
          split at head
          · rename_i accepted
            simp only [Bool.and_eq_true] at checked
            have same : g.position = i := beq_iff_eq.mp checked.1.1
            have jEq : j = .modern g.modern := by
              have atJ := original 0 j rfl
              rw [Nat.add_zero,← same,group_at g] at atJ
              exact (Option.some.inj atJ).symm
            subst j
            refine .cons (residual_association (cert := cert) checked.2) ?_ (ih later tail safeTail)
            have safeHead : ¬ TranscriptBad cert.observations := by
              rintro ⟨o,seen,bad⟩
              exact safe ⟨o,List.mem_append_left _ seen,bad⟩
            simp only [Reply.counterfactual,Evidence.receipts,List.all_cons,List.all_append,List.all_nil,Bool.and_true,
              member_accepts,cert.all_individual safeHead, Bool.and_eq_true]
            exact Bool.and_eq_true_iff.mp accepted
          · contradiction
        · contradiction
      | localAggregate g a cert =>
        simp only [check] at head
        split at head
        · rename_i checked
          simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
          have same : g.position = i := beq_iff_eq.mp checked.1.1.1
          have jEq : j = .modern g.modern := by
            have atJ := original 0 j rfl
            rw [Nat.add_zero,← same,group_at g] at atJ
            exact (Option.some.inj atJ).symm
          subst j
          refine .cons (local_residual_association (cert := cert) checked.1.2) ?_ (ih later tail safeTail)
          have safeHead : ¬ TranscriptBad cert.observations := by
            rintro ⟨o,seen,bad⟩
            exact safe ⟨o,List.mem_append_left _ seen,bad⟩
          simp only [Reply.counterfactual,Evidence.receipts,List.all_cons,List.all_append,List.all_nil,
            member_accepts,cert.all_individual safeHead,Bool.and_true]
        · contradiction

theorem scan_individual {p : Parallel.Plan} (mark : Evidence → Bool)
    (i : Nat) (js : List MixedShielded.Job) (es : List Evidence) :
    scan i js (es.map fun e => (Reply.individual e (mark e) : Reply p)) =
      MixedShielded.scan js es := by
  induction js generalizing es i with
  | nil => cases es <;> rfl
  | cons j js ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [List.map_cons,scan,check,MixedShielded.scan]
      split
      · split
        · exact ih (i+1) es
        · rfl
      · rfl

theorem Covered.finish {js es} (ok : MixedShielded.Covered js es) :
    MixedShielded.scan js es = .ok () := by
  induction ok with
  | nil => rfl
  | cons assoc yes _ later => simp [MixedShielded.scan,assoc,yes,later]

theorem finish_counterfactual {p : Parallel.Plan} {rs : List (Reply p)}
    (done : finish p rs = .ok ()) (safe : ¬ TranscriptBad (rs.flatMap Reply.observations)) :
    MixedShielded.finish p.mixed (rs.map Reply.counterfactual) = .ok () := by
  have own := finish_owners done
  have read : Evidence.local? ∘ (@Reply.counterfactual p) = @Reply.local? p :=
    funext Reply.counterfactual_local
  have ordered := Covered.finish
    (scan_sound (fun k j h => by simpa only [Nat.zero_add] using h) (finish_scan done) safe)
  change MixedShielded.scan (MixedShielded.jobs p.mixed) _ = _ at ordered
  have bound : MixedShielded.owners p.mixed.prepared Evidence.local? 0
      (MixedShielded.jobs p.mixed) (rs.map Reply.counterfactual) = true := by
    change MixedShielded.owners p.mixed.prepared Evidence.local? 0 p.shielded (rs.map Reply.counterfactual) = true
    simpa only [MixedShielded.owners_map,read] using own
  have actionRead : Evidence.action? ∘ (@Reply.counterfactual p) = @Reply.action? p :=
    funext Reply.counterfactual_action
  have actionBound : MixedShielded.actionOwners p.mixed.prepared none Evidence.action? 0
      (MixedShielded.jobs p.mixed) (rs.map Reply.counterfactual) = true := by
    change MixedShielded.actionOwners p.mixed.prepared none Evidence.action? 0 p.shielded
      (rs.map Reply.counterfactual) = true
    simpa only [MixedShielded.actionOwners_map,actionRead] using
      MixedShielded.actionOwners_any_session (finish_actionOwners done)
  simp [MixedShielded.finish,ordered,bound,actionBound,bind,Except.bind]

end Zcash.Experimental.NU8.Acceptance.Batch
