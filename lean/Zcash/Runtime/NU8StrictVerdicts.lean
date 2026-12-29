module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.BatchEvidence
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.ReadyProofs
import all Zcash.Experimental.NU8.Acceptance.BatchAuditIO
import all Zcash.Experimental.NU8.Parallel.Plan
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8MixedShieldedWire
import Zcash.Primitives.EthLib.Base.Proofs.MapM
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8StrictOwner
public import Zcash.Experimental.NU8.Acceptance.BatchAuditIO
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Trace
public import Zcash.Runtime.NU8BatchPublication
public import Zcash.Runtime.NU8StrictCollector
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8StrictCollector
import all Zcash.Runtime.NU8RedPallas
import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

public section
namespace Zcash.Runtime.NU8StrictVerdicts

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Authorization.Shielded (Call Receipt)
open NU8BatchWire (Request OwnerCall Visit Visits World)
open NU8MixedShieldedWire (decodeEvidence decodeResidual)

/-- The two local RedPallas diagnostics name the same shielded authorization
rejection as the ordinary native finisher. No provider, resource, transport,
unsupported, or stale result is normalized, even when it mentions RedPallas. -/
@[expose] def verdict : Failure → Failure
  | .rejected "RedPallas signature" | .rejected "shielded aggregate proof" => mixedError .invalid
  | other => other

/-- The comparison retains the complete consensus state, not just its root,
height, tip, or a successful status. Audit metadata is not consensus state. -/
@[expose] def result (r : Except Failure (Ready q)) : Except Failure State :=
  (r.map Ready.after).mapError verdict

/-- Agreement of primitive replies at this physical position. The residual
provider does not supply SpendAuth bits; the ordinary provider's separate
spend decisions are compared only when the owner completes that call. -/
structure RowPrimitives (r : Request p) (packet : Json) (serial : MixedShielded.Evidence) : Prop where
  full : ∀ e, r.group = none → decodeEvidence packet = .ok e → serial = e
  residual : ∀ g e proof binding, r.group = some g → decodeResidual packet = .ok e →
    e.receipts = [proof,binding] → ∃ spends, serial = ⟨e.derived,proof :: spends ++ [binding]⟩ ∧
      spends.map Receipt.call = g.members.map Member.call
  individual : ∀ (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (call : OwnerCall h live) e proof binding spends rs,
    r.group = some call.group → decodeResidual packet = .ok e → e.receipts = [proof,binding] →
    serial = ⟨e.derived,proof :: spends ++ [binding]⟩ → call.result = .ok (.inl rs) →
    spends.map Receipt.accepted = call.group.members.map Member.individual

private theorem receipts_equal {xs ys : List Receipt}
    (calls : xs.map Receipt.call = ys.map Receipt.call)
    (bits : xs.map Receipt.accepted = ys.map Receipt.accepted) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at calls
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at calls bits
      have head : x = y := by cases x; cases y; simp_all
      rw [head,ih calls.2 bits.2]

private theorem residualAssociated {p : Parallel.Plan} {g : Batch.Group p} {e : Batch.Residual} {spends}
    (checked : e.associated g = true) (order : spends.map Receipt.call = g.members.map Member.call) :
    MixedShielded.association (.modern g.modern) ⟨e.derived,e.proof :: spends ++ [e.binding]⟩ = true := by
  open Zcash.Experimental.NU8.Authorization.Shielded in
  change (Answer.mk g.modern e.derived _).checked = true
  rw [Answer.checked,g.bundleAt]
  cases args : e.proof.call.args with
  | signature => simp [Batch.Residual.associated,args] at checked
  | proof rows bytes =>
    cases flag : g.bundle.source.body.effects.flags with
    | none => simp [Batch.Residual.associated,args,flag] at checked
    | some flags =>
      simp only [Batch.Residual.associated,args,flag,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨shape,valid⟩,hp,hb⟩ := checked
      apply checkAction_iff.mpr
      refine ⟨flags,rows,flag,?_,shape,valid,?_⟩
      · rw [← actionCallRows_map]
        simp [actionCallRows,hp,Batch.Residual.proofCall]
      · simp only [List.map_cons,List.map_append,order]
        rw [hp,hb,ActionPlan.calls]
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
        exact (g.calls rows e.derived).symm

private theorem serialReceipts_calls (ms : List Member) :
    (serialReceipts Member.individual ms).map Receipt.call = ms.map Member.call := by
  simp [serialReceipts,List.map_map,Function.comp_def,Member.receipt]

private theorem serialReceipts_bits (ms : List Member) :
    (serialReceipts Member.individual ms).map Receipt.accepted = ms.map Member.individual := by
  simp [serialReceipts,List.map_map,Function.comp_def,Member.receipt]

/-- A stop at an unpaired operation is not a verdict comparison. Its full
failure is retained separately from a negative authorization decision. -/
inductive Lane where
  | requests | exchange | decoder | association | extra | owner
  deriving DecidableEq

/-- The operation that refused to supply a paired shielded verdict. In
particular, the post-owner Boolean check is not a refusal when its
associated receipt is negative. -/
inductive WireRefusal (p : Parallel.Plan) : Lane → Failure → Prop
  | request (found : NU8BatchWire.requestsFor p limits = .error e) :
      WireRefusal p .requests (NU8BatchWire.wireFailure "unsupported")
  | exchange {trace : IO.Ref (List Json)}
      (found : NU8MixedShieldedWire.collectWithTrace limits native packets trace s = .ok (.error e) t) :
      WireRefusal p .exchange (NU8BatchWire.wireFailure e)
  | fullDecoder (found : decodeEvidence packet = .error e) :
      WireRefusal p .decoder (NU8BatchWire.wireFailure e)
  | residualDecoder (found : decodeResidual packet = .error e) :
      WireRefusal p .decoder (NU8BatchWire.wireFailure e)
  | residualCardinality {e : MixedShielded.Evidence} (found : decodeResidual packet = .ok e)
      (cards : ¬ ∃ x y, e.receipts = [x,y]) :
      WireRefusal p .decoder (.provider "residual cardinality")
  | association (found : Batch.check i j (row : Batch.Reply p) = .error .association) :
      WireRefusal p .association (mixedError .association)
  | residualAssociation (found : Batch.Residual.associated (g : Batch.Group p) e = false) :
      WireRefusal p .association (mixedError .association)
  | extra {action : NU8BatchWire.ExtraCheck} (found : action i j e s = .ok (.error f) t) :
      WireRefusal p .extra f
  | owner {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p} (call : OwnerCall h live)
      (found : call.result = .error f) : WireRefusal p .owner f

/-- Classification of a reached row, before any equality of scans or final
verdicts. `negative` records an associated false receipt. -/
private inductive RowVerdict (p : Parallel.Plan) (e : MixedShielded.Evidence) (j : MixedShielded.Job) :
    Except Failure (Batch.Reply p) → Prop
  | good (associated : MixedShielded.association j e = true)
      (positive : e.receipts.all Receipt.accepted = true) : RowVerdict p e j (.ok (.individual e mark))
  | negative (associated : MixedShielded.association j e = true)
      (negative : e.receipts.all Receipt.accepted = false) : RowVerdict p e j (.error (mixedError .invalid))
  | stopped (refusal : WireRefusal p lane f) : RowVerdict p e j (.error f)

private theorem check_individual {p : Parallel.Plan} {r : Request p} {e mark} :
    RowVerdict p e r.job (NU8BatchWire.checkedReply r (.individual e mark)) := by
  unfold NU8BatchWire.checkedReply Batch.check
  cases associated : MixedShielded.association r.job e with
  | false =>
    simp [associated,Except.map,Except.mapError]
    exact .stopped (.association (i := r.position) (j := r.job) (row := .individual e mark)
      (by simp [Batch.check,associated]))
  | true =>
    cases positive : e.receipts.all Receipt.accepted with
    | false => simp [associated,positive,Except.map,Except.mapError]; exact .negative associated positive
    | true => simp [associated,positive,Except.map,Except.mapError]; exact .good associated positive

private theorem residualFalse {e : Batch.Residual} {spends : List Receipt} (negative : e.accepted = false) :
    (e.proof :: spends ++ [e.binding]).all Receipt.accepted = false := by
  cases hp : e.proof.accepted <;> cases hb : e.binding.accepted <;>
    simp_all [Batch.Residual.accepted,List.all_append]

set_option maxHeartbeats 700000 in
private theorem compareVisit {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t out calls serial}
    (ran : Visit h live full residual r packet s t out calls)
    (primitive : RowPrimitives r packet serial)
    (onStart : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld)
    (groupSlot : ∀ g, r.group = some g → r.job = .modern g.modern) :
    RowVerdict p serial r.job out := by
  cases ran with
  | fullDecode slot decoded => exact .stopped (.fullDecoder decoded)
  | residualDecode slot decoded => exact .stopped (.residualDecoder decoded)
  | residualCards slot decoded cards => exact .stopped (.residualCardinality decoded cards)
  | residualForeign slot decoded cards associated => exact .stopped (.residualAssociation associated)
  | residualCheck slot decoded cards associated reached => exact .stopped (.extra reached)
  | fullCheck slot decoded reached =>
    rw [primitive.full _ slot decoded]
    rename_i e decision
    cases decision with
    | error => exact .stopped (.extra reached)
    | ok u => cases u; exact check_individual
  | residualNegative slot decoded cards associated reached negative =>
    obtain ⟨spends,same,order⟩ := primitive.residual _ _ _ _ slot decoded cards
    rw [same,groupSlot _ slot]
    have assoc := residualAssociated associated order
    have no := residualFalse (spends := spends) negative
    exact .negative assoc no
  | owner call slot decoded cards associated reached accepted =>
    cases outcome : call.result with
    | error => exact .stopped (.owner call outcome)
    | ok answer =>
      have actual : NU8BatchOwner.run h live call.group call.atWorld = .ok (.ok answer) call.afterWorld :=
        outcome ▸ call.returned
      have exactReceipts := NU8BatchOwner.run_strict_receipts (onStart call (by simp)) actual
      subst answer
      obtain ⟨spends,same,order⟩ := primitive.residual _ _ _ _ slot decoded cards
      have bits := primitive.individual h live call _ _ _ _ _ slot decoded cards same outcome
      have receiptEq := receipts_equal (order.trans (serialReceipts_calls _).symm)
        (bits.trans (serialReceipts_bits _).symm)
      rw [same,receiptEq]
      exact check_individual

/-- A comparable return is either the reached associated negative or the
complete vector of matched individual decisions. The third constructor
retains an exact failure and the phase at which observation was withheld. -/
inductive WireVerdict (p : Parallel.Plan) : List MixedShielded.Job → Nat → List MixedShielded.Evidence →
    Except Failure (List (Batch.Reply p)) → Prop
  | completed (reached : Batch.AuditRows p i jobs serial (.ok rows)) : WireVerdict p jobs i serial (.ok rows)
  | rejected (reached : Batch.AuditRows p i jobs serial (.error .invalid)) :
      WireVerdict p jobs i serial (.error (mixedError .invalid))
  | stopped (refusal : WireRefusal p lane f) : WireVerdict p jobs i serial (.error f)

/-- The serial evidence behind a semantic early strict rejection does not
need a successful suffix (or a reached owner if the residual is negative). -/
theorem WireVerdict.serial_rejected {p jobs i serial}
    (h : Batch.AuditRows p i jobs serial (.error .invalid)) :
    MixedShielded.scan jobs serial = .error .invalid := h.scan_eq.symm

private theorem compareVisits {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual steps s t out calls i jobs serial}
    (ran : Visits h live full residual steps s t out calls)
    (ordered : steps.map (fun step => (step.1.job,step.1.position)) = jobs.zipIdx i)
    (count : steps.length = serial.length)
    (primitives : ∀ (k : Nat) r packet e, steps[k]? = some (r,packet) → serial[k]? = some e →
      RowPrimitives r packet e)
    (onStart : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld)
    (groups : ∀ step ∈ steps, ∀ g, step.1.group = some g → step.1.job = .modern g.modern) :
    WireVerdict p jobs i serial out := by
  induction ran generalizing jobs serial i with
  | nil =>
    cases jobs <;> cases serial <;> simp_all
    exact .completed .nil
  | @stop r packet s t f calls rest head =>
    cases jobs with
    | nil => simp at ordered
    | cons j jobs =>
      cases serial with
      | nil => simp at count
      | cons e es =>
        simp only [List.map_cons,List.zipIdx_cons,List.cons.injEq,Prod.mk.injEq] at ordered
        obtain ⟨⟨rfl,pos⟩,tailOrder⟩ := ordered
        have pair := compareVisit head (primitives 0 r packet e rfl rfl) onStart
          (groups (r,packet) (List.mem_cons_self ..))
        cases pair with
        | negative associated no =>
          exact .rejected (.negative (mark := false) (by simp [Batch.check,associated,no]))
        | stopped lane => exact .stopped lane
  | @next r packet s t answer first rest u out later head tail ih =>
    cases jobs with
    | nil => simp at ordered
    | cons j jobs =>
      cases serial with
      | nil => simp at count
      | cons e es =>
        simp only [List.map_cons,List.zipIdx_cons,List.cons.injEq,Prod.mk.injEq] at ordered
        obtain ⟨⟨rfl,pos⟩,tailOrder⟩ := ordered
        have pair := compareVisit head (primitives 0 r packet e rfl rfl)
          (fun call mem => onStart call (List.mem_append_left _ mem))
          (groups (r,packet) (List.mem_cons_self ..))
        cases pair with
        | good associated yes =>
          have tailVerdict := ih tailOrder (by simpa using count)
            (fun k r packet e atStep atEvidence => primitives (k+1) r packet e
              (by simpa using atStep) (by simpa using atEvidence))
            (fun call mem => onStart call (List.mem_append_right _ mem))
            (fun step mem => groups step (List.mem_cons_of_mem _ mem))
          cases tailVerdict with
          | completed reached =>
            exact .completed (.next (by simp [Batch.check,associated,yes]) reached)
          | rejected reached =>
            exact .rejected (.next (mark := false) (by simp [Batch.check,associated,yes]) reached)
          | stopped lane => exact .stopped lane

private theorem ordinary_length {limits native trace plan s es report t}
    (ran : NU8MixedShieldedWire.runWithTrace limits native plan trace s = .ok (.ok (es,report)) t) :
    es.length = (MixedShielded.jobs plan).length := by
  unfold NU8MixedShieldedWire.runWithTrace at ran
  cases encoded : NU8MixedShieldedWire.encode limits plan with
  | error e => simp only [encoded] at ran; cases ran
  | ok reqs =>
    simp only [encoded] at ran
    obtain ⟨received,u,exchange,ran⟩ := returned_bind ran
    cases decoded : NU8MixedShieldedWire.evidence received with
    | error f => simp only [decoded] at ran; cases ran
    | ok evidence =>
      simp only [decoded] at ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      cases ran
      cases received with
      | error e => simp [NU8MixedShieldedWire.evidence,bind,Except.bind,Except.mapError] at decoded
      | ok packets =>
        unfold NU8MixedShieldedWire.evidence at decoded
        cases checked : packets.mapM decodeEvidence with
        | error f =>
          simp [checked,bind,Except.bind,Except.mapError] at decoded
        | ok rs =>
          have same : rs = es := by simpa [checked,bind,Except.bind,Except.mapError] using decoded
          subst rs
          rw [EthLib.Base.mapM_ok_length checked,NU8BatchWire.packets_length exchange]
          unfold NU8MixedShieldedWire.encode at encoded
          cases h : (MixedShielded.jobs plan).mapM
              (NU8MixedShieldedWire.requestJob limits plan.prepared) with
          | error => simp [h,Except.mapError] at encoded
          | ok requests =>
            have same : requests = reqs := by simpa [h,Except.mapError] using encoded
            subst requests
            exact EthLib.Base.mapM_ok_length h

/-- Agreement of the selected provider's reached full and residual exchanges.
Only corresponding physical responses are compared. No scan result or
association/coverage promise is supplied by the caller. -/
def Exchanges (p : Parallel.Plan) (limits : NU8MixedShieldedWire.Limits) (native : String)
    (trace : IO.Ref (List Json)) (entered : World) (serial : List MixedShielded.Evidence) : Prop :=
  ∀ reqs packets next, NU8BatchWire.requestsFor p limits = .ok reqs →
    NU8MixedShieldedWire.collectWithTrace limits native (reqs.map (·.packet)) trace entered = .ok (.ok packets) next →
    ∀ (k : Nat) (r : Request p) packet e, (reqs.zip packets)[k]? = some (r,packet) → serial[k]? = some e →
      RowPrimitives r packet e

/-- Mode stability applies only at the starts actually reached by this wire
invocation. It does not impose an immutable mode on the handle in all worlds. -/
def StrictCalls {p : Parallel.Plan} (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : NU8MixedShieldedWire.Limits) (native : String) (trace : IO.Ref (List Json))
    (full residual : NU8BatchWire.ExtraCheck) (s : World) : Prop :=
  ∀ t result calls, NU8BatchWire.RunTrace h live limits native trace full residual s t result calls →
    ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld

/-- Compose two actual wire returns. Neither `AuditRows` nor equal scans are
assumed: the proof uses the actual owner start mode, packet framing, the
frozen original job positions, and matching primitive replies only. A
batch-only stop (including a draw-screening failure) is not a serial verdict. -/
theorem wire_audit_serial {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual s t r serialLimits serialTrace o u es report}
    (audited : NU8BatchWire.run h live limits native trace full residual s = .ok r t)
    (ordinary : NU8MixedShieldedWire.runWithTrace serialLimits native p.mixed serialTrace o = .ok (.ok (es,report)) u)
    (matched : Exchanges p limits native trace s es)
    (strict : StrictCalls h live limits native trace full residual s) :
    WireVerdict p p.shielded 0 es r := by
  obtain ⟨calls,actual⟩ := NU8BatchWire.wire_returned audited
  have reached := strict t r calls actual
  cases actual with
  | requests refused => exact .stopped (.request refused)
  | exchange built refused => exact .stopped (.exchange refused)
  | rows built received visited =>
    rename_i reqs packets next
    have packetCount := NU8BatchWire.packets_length received
    simp only [List.length_map] at packetCount
    have lefts := List.map_fst_zip (l₁ := reqs) (l₂ := packets) (by omega)
    have order := NU8BatchWire.requests_ordered built
    have count := ordinary_length ordinary
    have allOrder : (reqs.zip packets).map (fun step => (step.1.job,step.1.position)) = p.shielded.zipIdx := by
      calc
        _ = ((reqs.zip packets).map Prod.fst).map (fun r => (r.job,r.position)) := by rw [List.map_map]; rfl
        _ = _ := by rw [lefts,order]
    have keepCount := congrArg List.length allOrder
    simp only [List.length_map,List.length_zipIdx] at keepCount
    apply compareVisits visited allOrder (keepCount.trans count.symm)
      (matched _ _ _ built received) reached
    intro step member g slot
    have atRequest : step.1 ∈ reqs := lefts ▸ List.mem_map_of_mem member
    exact NU8BatchWire.requests_group built atRequest slot

private theorem ordinaryPallasPositive {i jobs es}
    (checked : (RedPallas.scan i jobs es).result = .ok ()) : MixedShielded.scan jobs es = .ok () := by
  induction jobs generalizing i es with
  | nil => cases es <;> simp_all [RedPallas.scan,RedPallas.mismatch,RedPallas.stop,MixedShielded.scan]
  | cons j js ih =>
    cases es with
    | nil => simp [RedPallas.scan,RedPallas.mismatch,RedPallas.stop] at checked
    | cons e es =>
      unfold RedPallas.scan RedPallas.Report.before at checked
      cases job : (RedPallas.checkJob i j e).result with
      | error e => simp [job] at checked
      | ok u =>
        cases u
        have head := RedPallas.checkJob_sound job
        have tail := ih (i := i+1) (es := es) (by simpa only [job] using checked)
        simp [MixedShielded.scan,head.associated,head.accepted,tail]

/-- The selected local RedPallas inspection (also chosen by local Sinsemilla)
can report the same negative with a different diagnostic. An earlier
provider disagreement or another stop is retained as its exact failure,
rather than being recast as a consensus rejection. -/
theorem local_negative {plan : MixedShielded.Plan} {es}
    (native : MixedShielded.finish plan es = .error .invalid) :
    ∃ f, (RedPallas.inspect plan es).result = .error f := by
  cases h : (RedPallas.inspect plan es).result with
  | error f => exact ⟨f,rfl⟩
  | ok u =>
    cases u
    have impossible := ordinaryPallasPositive h
    change MixedShielded.finish plan es = .ok () at impossible
    rw [native] at impossible
    contradiction

/-- Turn the primitive-derived negative on the actual wire into the
ordinary authorization failure; the successful transparent guard is separate
from the shielded decisions and recovery need not be run by strict audit. -/
theorem native_authorize_negative {build c w session realization limits r checked}
    (transparent : Transparent.check c.prepared build r.scripts r.old = .ok checked)
    (actual : Batch.AuditRows (Parallel.Plan.ofPrepared session realization limits c w.plan) 0
      (MixedShielded.jobs w.plan) r.shielded (.error .invalid)) :
    authorize build c w r = .error (mixedError .invalid) :=
  (Batch.AuditCollection.negative (p := Parallel.Plan.ofPrepared session realization limits c w.plan)
    transparent actual).authorize_eq.symm

private theorem checked_individual_shape {r : Request p} {e mark row}
    (ran : NU8BatchWire.checkedReply r (.individual e mark) = .ok row) :
    ∃ e mark, row = .individual e mark := by
  unfold NU8BatchWire.checkedReply at ran
  cases h : Batch.check r.position r.job (.individual e mark : Batch.Reply p) with
  | error f => simp [h,Except.map,Except.mapError] at ran
  | ok u => exact ⟨e,mark,(by simpa [h,Except.map,Except.mapError] using ran.symm)⟩

private theorem visit_individual {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t row calls}
    (seen : Visit h live full residual r packet s t (.ok row) calls)
    (strict : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld) :
    ∃ e mark, row = .individual e mark := by
  generalize eq : Except.ok row = outcome at seen
  cases seen
  all_goals try contradiction
  case fullCheck slot decoded checked =>
    rename_i e decision
    cases decision with
    | error => cases eq
    | ok u => exact checked_individual_shape eq.symm
  case owner call slot decoded cards associated checked accepted =>
    cases ran : call.result with
    | error f => simp [ran,Except.bind] at eq
    | ok answer =>
      have exactRun : NU8BatchOwner.run h live call.group call.atWorld = .ok (.ok answer) call.afterWorld :=
        ran ▸ call.returned
      have same := NU8BatchOwner.run_strict_receipts (strict call (by simp)) exactRun
      subst answer
      simp only [ran,Except.bind,NU8BatchWire.ownerReply] at eq
      exact checked_individual_shape eq.symm

private theorem all_individual {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual steps s t out calls}
    (seen : Visits h live full residual steps s t out calls)
    (strict : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld) :
    ∀ rows, out = .ok rows → rows.flatMap Batch.Reply.observations = [] := by
  induction seen with
  | nil => intro rows eq; cases eq; rfl
  | stop => intro rows eq; cases eq
  | @next r packet s t row first _ _ out later head tail ih =>
    intro rows eq
    cases out with
    | error => cases eq
    | ok rs =>
      cases eq
      obtain ⟨e,mark,rfl⟩ := visit_individual head
        (fun call mem => strict call (List.mem_append_left _ mem))
      exact ih (fun call mem => strict call (List.mem_append_right _ mem)) rs rfl

private theorem wire_individual {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual s t rows}
    (seen : NU8BatchWire.run h live limits native trace full residual s = .ok (.ok rows) t)
    (strict : StrictCalls h live limits native trace full residual s) :
    rows.flatMap Batch.Reply.observations = [] := by
  obtain ⟨calls,ran⟩ := NU8BatchWire.wire_returned seen
  have reached := strict t (.ok rows) calls ran
  cases ran with
  | rows built received visited =>
    exact all_individual visited reached rows rfl

/-- A successful strict worker result has no conditional observation. This
uses the actual owner start mode at each reached call, not the configured
mode sampled before the attempt. -/
theorem strict_observations {p session h q out} {a : NU8BatchPublication.BatchReadback p session h q out}
    (reached : NU8BatchPublication.Reached a)
    (strict : ∀ (wire : NU8BatchPublication.WireReached p h a.configuration _ reached.answers.shielded),
      StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt) :
    out.batch = [] := by
  obtain ⟨wire⟩ := reached.wire
  have none := wire_individual wire.answered (strict wire)
  simpa [Ready.batch,Assurance.batch,reached.assurance,reached.answers.entries_exact,Batch.Answers.observations]
    using none

/-- The existing source consequence needs no probabilistic exception for
actual strict publication. Its provider meanings and predecessor fidelity
remain explicit. -/
theorem strict_source {m p session h q out} {a : NU8BatchPublication.BatchReadback p session h q out}
    (reached : NU8BatchPublication.Reached a)
    (strict : ∀ (wire : NU8BatchPublication.WireReached p h a.configuration _ reached.answers.shielded),
      StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt)
    (meaning : NU8BatchPublication.Semantics m reached) (prior : Fidelity m q.before) :
    Source m q out.after := by
  apply reached.sound meaning prior
  rw [strict_observations reached strict]
  rintro ⟨_,member,_⟩
  exact List.not_mem_nil member

/-- Interpret the actual opt-in worker's accepted result in strict mode,
without requiring the consumer to assemble a readback or a safe transcript. -/
theorem strict_worker_source {m p session traces h q out}
    (returned : Returned (NU8BatchPublication.batchAttempt p session traces h q) (.ok out))
    (strict : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a)
      (wire : NU8BatchPublication.WireReached p h a.configuration _ r.answers.shielded),
        StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt)
    (meaning : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a), NU8BatchPublication.Semantics m r)
    (prior : Fidelity m q.before) : Source m q out.after := by
  obtain ⟨a⟩ := NU8BatchPublication.batch_returned returned
  obtain ⟨r⟩ := a.reached
  exact strict_source r (strict a r) (meaning a r) prior

open NU8StrictCollector

/-- Availability is not consensus equivalence. The failed stage and
its exact diagnostic are retained instead of equating independent stops. -/
inductive CollectorStop : Failure → Prop
  | transparent (found : PrefixStop (@NU8Transparent.collect) p session c f) : CollectorStop f
  | wire (found : WireRefusal p lane f) : CollectorStop f
  | recovery (found : NU8Recovery.selected mode native job ref s = .ok (.error f) t) :
      CollectorStop f
  | native {logRef : Log} (found : ordinary p session logRef c plan s = .ok (.error f) t) : CollectorStop f
  | local (found : (RedPallas.inspect plan es).result = .error f) : CollectorStop f

inductive CollectionVerdict (build : Authorization.PQ.Build) (p : Parallel.Plan) :
    Except Failure (Batch.Answers p) → Except Failure Answers → Prop
  | matched (rows : Batch.AuditCollection build p strict serial) :
      CollectionVerdict build p strict serial
  | localNegative (same : verdict f = mixedError .invalid) :
      CollectionVerdict build p (.error (mixedError .invalid)) (.error f)
  | strictStop (stop : CollectorStop f) :
      CollectionVerdict build p (.error f) serial
  | ordinaryStop (stop : CollectorStop f) : CollectionVerdict build p strict (.error f)

/-- Agreement of reached exchanges, scoped to the same frozen candidate.
Disagreement within the local comparison remains a provider failure; no
hypothesis asserts that the comparison passes. -/
structure PrimitiveComparisons (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (plan : Parallel.Plan) : Prop where
  scripts : ∀ o a,
    ScriptsObserved (@NU8Transparent.collect) p plan.owner.session plan.owner.candidate o →
    ScriptsObserved (@NU8Transparent.collect) p plan.owner.session plan.owner.candidate a →
    a.answers = o.answers ∧ a.old = o.old
  owner : ∀ {strict} (active : ActiveBatch p h plan strict),
    StrictCalls h active.live active.limits p.shielded active.trace active.full active.residual active.wireAt
  shielded : ∀ {strict} (active : ActiveBatch p h plan strict) lim ref s t es log,
    NU8MixedShieldedWire.runWithTrace lim p.shielded plan.mixed ref s = .ok (.ok (es,log)) t →
    Exchanges plan active.limits p.shielded active.trace active.wireAt es
  recovery : ∀ r₁ r₂ s₁ s₂ t₁ t₂ a b,
    let run := NU8Recovery.selected p.recoveryMode p.shielded plan.owner.candidate.job
    run r₁ s₁ = .ok (.ok a) t₁ → run r₂ s₂ = .ok (.ok b) t₂ → a = b

private theorem transparent_checked {profile prep build scripts old checked}
    (ok : (Transparent.checkLocal profile prep build scripts old).mapError transparentError = .ok checked) :
    Transparent.check prep build scripts old = .ok checked := by
  unfold Transparent.checkLocal Transparent.guardResult at ok
  split at ok
  · split at ok <;> cases ok
  · split at ok <;> cases ok
  · split at ok
    · cases ok
      assumption
    · cases ok

/-- Build the ordinary/strict collector comparison from actual script,
shielded and recovery exchange decisions. This is the native authorization
lane (no RedPallas wrapper); a negative may short-circuit audit before
recovery. -/
theorem native_collectors {p h} {config : BatchCollector p h} {plan s t o u log strict serial}
    (configured : p.workers = none)
    (audited : config.run plan s = .ok strict t)
    (ordinaryRun : ordinary p plan.owner.session log plan.owner.candidate plan.mixed o = .ok serial u)
    (laws : PrimitiveComparisons p h plan) :
    CollectionVerdict p.scripts.pq.identity plan strict serial := by
  cases serial with
  | error => exact .ordinaryStop (.native ordinaryRun)
  | ok a =>
    rcases batch_reached configured audited with ⟨f,stop,rfl⟩ | reached
    · exact .strictStop (.transparent stop)
    obtain ⟨active⟩ := reached
    obtain ⟨observed,realRecovery⟩ := ordinary_inputs ordinaryRun
    obtain ⟨lim,ref,ws,wt,log,observed⟩ := observed
    have pairing := wire_audit_serial active.wire observed
      (laws.shielded active _ _ _ _ _ _ observed) (laws.owner active)
    obtain ⟨ordinaryScripts,seenScripts,ordinaryAnswers,ordinaryOld⟩ := ordinary_scripts ordinaryRun
    obtain ⟨sameAnswers,sameOld⟩ := laws.scripts ordinaryScripts active.scripts seenScripts active.observed
    have matchesAnswers : a.scripts = active.scripts.answers := ordinaryAnswers.trans sameAnswers.symm
    have matchesOld : a.old = active.scripts.old := ordinaryOld.trans sameOld.symm
    have passed : Transparent.check plan.owner.candidate.prepared p.scripts.pq.identity
        a.scripts a.old = .ok active.checked := by
      rw [matchesAnswers,matchesOld]
      exact transparent_checked active.transparent
    generalize out : active.wireResult = value at pairing
    cases pairing with
    | rejected reached =>
      have failed := active.tail
      rw [out,BatchTail] at failed
      exact failed.symm ▸ CollectionVerdict.matched (.negative passed reached)
    | stopped lane =>
      have failed := active.tail
      rw [out,BatchTail] at failed
      exact failed.symm ▸ CollectionVerdict.strictStop (.wire lane)
    | completed reached =>
      rename_i rows
      have tail := active.tail
      rw [out,BatchTail] at tail
      obtain ⟨rec₁,s₁,t₁,reply,run₁,ret⟩ := tail
      cases reply with
      | error f => exact ret.symm ▸ CollectionVerdict.strictStop (.recovery run₁)
      | ok replies =>
        obtain ⟨rec₂,s₂,t₂,run₂⟩ := realRecovery a rfl
        have same := laws.recovery rec₁ rec₂ s₁ s₂ t₁ t₂ _ _ run₁ run₂
        have built : strict = .ok ⟨a.scripts,a.old,rows,a.recovery⟩ := by
          simpa only [Except.map,← matchesAnswers,← matchesOld,same] using ret
        cases a
        exact built.symm ▸ CollectionVerdict.matched (.complete reached)

/-- The selected local RedPallas wrapper (also used by local Sinsemilla)
preserves successful individual evidence and can report an early semantic
rejection instead of the native finisher's negative. Provider diagnostics
do not participate in normalization. -/
theorem local_collectors {p h} {config : BatchCollector p h} {plan s t o u log observer strict serial}
    (configured : p.workers = none)
    (audited : config.run plan s = .ok strict t)
    (ordinaryRun : localOrdinary p plan.owner.session log observer plan.owner.candidate plan.mixed o = .ok serial u)
    (laws : PrimitiveComparisons p h plan) :
    CollectionVerdict p.scripts.pq.identity plan strict serial := by
  rcases local_returned ordinaryRun with ⟨_,f,actual,rfl⟩ | ⟨_,a,nativeRun,inspected⟩
  · exact .ordinaryStop (.native actual)
  have paired := native_collectors configured audited nativeRun laws
  cases checked : (RedPallas.inspect plan.mixed a.shielded).result with
  | ok v =>
    cases v
    simpa [inspected,checked,Except.map] using paired
  | error f =>
    have refused : serial = .error f := by simpa [checked,Except.map] using inspected
    rw [refused]
    cases paired with
    | matched rows =>
      cases rows with
      | complete => exact .ordinaryStop (.local checked)
      | negative passed rows =>
        by_cases same : verdict f = mixedError .invalid
        · exact .localNegative same
        · exact .ordinaryStop (.local checked)
    | strictStop stage => exact .strictStop stage

open ShieldedState

/-- The selected ordinary collector is either native or its mandatory local
RedPallas inspection. Local Sinsemilla additionally selects a different
Action tree exchange, not a different shielded authorization comparison. -/
inductive OrdinaryMode where
  | native
  | localPallas (observe : List RedPallas.Observation → IO Unit)

def OrdinaryMode.collect (mode : OrdinaryMode) (p : NU8Acceptance.Providers) (session : Nat) (log : Log) :
    Economics.Candidate → MixedShielded.Plan → IO (Except Failure Answers) :=
  match mode with
  | .native => ordinary p session log
  | .localPallas observe => localOrdinary p session log observe

theorem native_configured_collect {config : NU8BatchPublication.Configuration} {p h session}
    (workers : p.workers = none) (scripts : p.localRedJubjub = false) :
    (config.backend p session h).ordinary.collect = OrdinaryMode.collect .native p session config.log := by
  unfold NU8BatchPublication.Configuration.backend OrdinaryMode.collect ordinary
  cases p.localPedersen <;> cases p.localSinsemilla <;>
    simp only [workers,scripts,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem redpallas_configured_collect {config : NU8BatchPublication.Configuration} {p h session ref}
    (workers : p.workers = none) (scripts : p.localRedJubjub = false) :
    (NU8RedPallas.observed ref (config.backend p session h).ordinary).collect =
      OrdinaryMode.collect (.localPallas (NU8RedPallas.observe ref)) p session config.log := by
  unfold NU8RedPallas.observed RedPallas.withObserver OrdinaryMode.collect localOrdinary
  rw [native_configured_collect workers scripts]
  rfl

theorem sinsemilla_configured_collect {config : NU8BatchPublication.Configuration} {p h session ref observe}
    (workers : p.workers = none) (scripts : p.localRedJubjub = false) :
    (ProtocolSinsemilla.backend (config.backend p session h).ordinary observe (NU8RedPallas.observe ref)).collect =
      OrdinaryMode.collect (.localPallas (NU8RedPallas.observe ref)) p session config.log := by
  rw [ProtocolSinsemilla.backend_commutes]
  change (NU8RedPallas.observed ref _).collect = _
  unfold NU8RedPallas.observed RedPallas.withObserver OrdinaryMode.collect localOrdinary
  rw [(ProtocolSinsemilla.preserved _ _).2.2.2.1,native_configured_collect workers scripts]
  rfl

/-- Primitive observations in the common pipeline and effect-state framing.
`frame` relates only the external worlds so that later primitive conditions
can apply; it does not relate any returned authorization or verdict. -/
structure SharedIO (audit normal : Backend IO) (q : Scope) (past : World → World → Prop) : Prop where
  preparation : Economics.staged audit.send q = Economics.staged normal.send q
  build : audit.build = normal.build
  milestone : ∀ step, Batch.PairedIO past Eq (audit.milestone step) (normal.milestone step)
  header : ∀ request, Batch.PairedIO past Eq (audit.header request) (normal.header request)
  trees : ∀ c (w : Work),
    let run (b : Backend IO) := Trees.run b.sapling b.action
      (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs
    Batch.PairedIO past Eq (run audit) (run normal)
  compare : ∀ mmr, Batch.PairedIO past Eq (audit.compare mmr) (normal.compare mmr)

/-- The same semantic verdict includes the exact complete accepted state.
An independent refusal preserves the original `Failure` on its lane, even
if the other execution completes. This statement does not equate transport
availability or interrupted IO transitions. -/
inductive ValidationVerdict {q : Scope} :
    Except Failure (Ready q) → Except Failure (Ready q) → Prop
  | agreed (same : result strict = result serial) : ValidationVerdict strict serial
  | auditStopped (stop : CollectorStop f) (different : result (q := q) (.error f) ≠ result serial) :
      ValidationVerdict (.error f) serial
  | ordinaryStopped (stop : CollectorStop f) (different : result strict ≠ result (q := q) (.error f)) :
      ValidationVerdict strict (.error f)

private theorem audit_stop {q : Scope} {f} {serial : Except Failure (Ready q)}
    (stop : CollectorStop f) : ValidationVerdict (.error f) serial := by
  by_cases eq : result (q := q) (.error f) = result serial
  · exact .agreed eq
  · exact .auditStopped stop eq

private theorem ordinary_stop {q : Scope} {f} {strict : Except Failure (Ready q)}
    (stop : CollectorStop f) : ValidationVerdict strict (.error f) := by
  by_cases eq : result strict = result (q := q) (.error f)
  · exact .agreed eq
  · exact .ordinaryStopped stop eq

theorem ValidationVerdict.state_eq {q : Scope} {a b : Ready q}
    (matched : ValidationVerdict (.ok a) (.ok b)) : a.after = b.after := by
  cases matched with
  | agreed same => exact Except.ok.inj same

theorem ValidationVerdict.transfer_source {q : Scope} {a b : Ready q} {m}
    (matched : ValidationVerdict (.ok a) (.ok b)) (source : Source m q a.after) :
    Source m q b.after := matched.state_eq ▸ source

private def Compares (past : World → World → Prop) (x y : IO (Except Failure (Ready q))) : Prop :=
  ∀ {s o a b t u}, past s o → x s = .ok a t → y o = .ok b u → ValidationVerdict a b

private theorem cmpBind {past : World → World → Prop} {same : α → β → Prop}
    {x : IO α} {y : IO β} {next : α → IO (Except Failure (Ready q))}
    {serial : β → IO (Except Failure (Ready q))}
    (head : Batch.PairedIO past same x y)
    (tail : ∀ a b, same a b → Compares past (next a) (serial b)) :
    Compares past (x >>= next) (y >>= serial) := by
  intro s o a b t u start strict ordinary
  obtain ⟨first,s',strict,done⟩ := returned_bind strict
  obtain ⟨second,o',ordinary,finish⟩ := returned_bind ordinary
  obtain ⟨matchHead,states⟩ := head start strict ordinary
  exact tail first second matchHead states done finish

private theorem cmpSame {past : World → World → Prop} {x y : IO α}
    {next serial : α → IO (Except Failure (Ready q))}
    (head : Batch.PairedIO past Eq x y) (tail : ∀ a, Compares past (next a) (serial a)) :
    Compares past (x >>= next) (y >>= serial) :=
  cmpBind head (fun a _ eq => eq ▸ tail a)

private theorem cmpPure {past : World → World → Prop} {a b : Except Failure (Ready q)}
    (same : ValidationVerdict a b) : Compares past (pure a) (pure b) := by
  intro _ _ _ _ _ _ _ left right
  exact (EST.Out.ok.inj left).1 ▸ (EST.Out.ok.inj right).1 ▸ same

private theorem run_header {audit normal q past} (laws : SharedIO audit normal q past) (block : Block.Result) :
    Batch.PairedIO past Eq (Header.checkM audit.header q block) (Header.checkM normal.header q block) := by
  unfold Header.checkM
  split
  · exact Batch.pairedPure rfl
  · exact Batch.pairedMap (laws.header _) _

private theorem validator_comparison {b : BatchBackend IO} {serialBackend : Backend IO} {q past}
    (shared : SharedIO b.ordinary serialBackend q past)
    (collects : ∀ c (w : Work), Economics.staged b.ordinary.send q = .ok c →
      (∃ head, beginWithHeader q c head = .ok w) →
      let plan := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
      Batch.PairedIO past (CollectionVerdict b.ordinary.build plan) (b.collect plan) (serialBackend.collect c w.plan)) :
    Compares past (validateBatchM b q) (validateM serialBackend q) := by
  unfold validateBatchM validateM validateWithM
  split
  · apply cmpSame (shared.milestone "admitted")
    intro _
    rw [← shared.preparation]
    cases prep : Economics.staged b.ordinary.send q with
    | error e => exact cmpPure (.agreed rfl)
    | ok c =>
      apply cmpSame (shared.milestone "prepared")
      intro _
      apply cmpSame (run_header shared c.prepared.block)
      intro header
      cases planned : beginWithHeader q c header with
      | error e => exact cmpPure (.agreed rfl)
      | ok w =>
        apply cmpSame (shared.milestone "planned")
        intro _
        unfold readBatch readOrdinary
        simp only [Batch.ioBindAssoc]
        apply cmpBind (collects c w prep ⟨header,planned⟩)
        intro collected original related
        rw [← shared.build]
        cases related with
        | localNegative same =>
          simp only [Batch.ioPureBind]
          apply cmpPure (q := q)
          apply ValidationVerdict.agreed
          exact congrArg Except.error same.symm
        | strictStop stage =>
          simp only [Batch.ioPureBind]
          intro _ _ _ _ _ _ _ left _
          exact (EST.Out.ok.inj left).1 ▸ audit_stop stage
        | ordinaryStop stop =>
          simp only [Batch.ioPureBind]
          intro _ _ _ _ _ _ _ _ right
          exact (EST.Out.ok.inj right).1 ▸ ordinary_stop stop
        | matched related =>
          have auth := related.authorize_eq
          cases related with
          | commonRefusal =>
            simp only [Batch.ioPureBind]
            intro _ _ _ _ _ _ _ left right
            exact .agreed (congrArg result ((Batch.return_value left).symm.trans (Batch.return_value right)))
          | negative =>
            simp only [Except.bind] at auth
            simp only [Batch.ioBindAssoc,Batch.ioPureBind,← auth,Except.map]
            intro _ _ _ _ _ _ _ left right
            obtain ⟨⟨⟩,_,_,finished⟩ := returned_bind right
            exact .agreed (congrArg result ((Batch.return_value left).symm.trans (Batch.return_value finished)))
          | @complete es rows scripts old recovery checked =>
            simp only [Except.bind] at auth
            simp only [Batch.ioBindAssoc,Batch.ioPureBind]
            apply cmpSame (shared.milestone "collected")
            intro _
            rw [auth]
            cases authorize b.ordinary.build c w ⟨scripts,old,es,recovery⟩ with
            | error f =>
              simp only [Except.map]
              exact cmpPure (.agreed rfl)
            | ok a =>
              simp only [Except.map]
              apply cmpSame (shared.milestone "authorized")
              intro _
              apply cmpSame (shared.trees c w)
              intro built
              cases built with
              | error => exact cmpPure (.agreed rfl)
              | ok trees =>
                apply cmpSame (shared.milestone "built")
                intro _
                cases historyFor q c w trees with
                | error => exact cmpPure (.agreed rfl)
                | ok mmr =>
                  apply cmpSame (shared.milestone "constructed")
                  intro _
                  apply cmpSame (shared.compare mmr)
                  intro compared
                  cases comparison mmr compared with
                  | error => exact cmpPure (.agreed rfl)
                  | ok _ => exact cmpPure (.agreed (congrArg (·.mapError verdict) (issue_state _ _)))
  · exact cmpPure (.agreed rfl)

/-- Applicable primitive premises after actual preparation and header checks.
The group and each call are derived from that indexed plan. -/
@[expose] def PreparedPrimitives (b : BatchBackend IO) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (q : Scope) : Prop :=
  ∀ c (w : Work), Economics.staged b.ordinary.send q = .ok c →
    (∃ head, beginWithHeader q c head = .ok w) →
    PrimitiveComparisons p h (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan)

/-- Frame the external effects of collection independently of its result.
For instance the relation may forget strict-only journal and observation
writes while retaining the surrounding provider state. -/
@[expose] def CollectorFrame (b : BatchBackend IO)
    (ordinary : Economics.Candidate → MixedShielded.Plan → IO (Except Failure Answers))
    (past : World → World → Prop) : Prop :=
  ∀ c (w : Work) s o t u a r, past s o →
    b.collect (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) s = .ok a t →
    ordinary c w.plan o = .ok r u → past t u

/-- Semantic comparison of two actual validator IO returns with the
configured production collectors. The only inter-lane collection premises
compare reached scripts, shielded calls and recovery exchanges, and frame
the external worlds. A matched early local rejection need not have the same
diagnostic as the audit rejection. -/
theorem validateIO_strict_serial {p : NU8Acceptance.Providers} {h session config mode log serialBackend q past s o t u strict serial}
    (configured : p.workers = none)
    (normal : serialBackend.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (NU8BatchPublication.Configuration.backend config p session h).ordinary serialBackend q past)
    (primitives : PreparedPrimitives (config.backend p session h) p h q)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o)
    (audited : validateBatchM (NU8BatchPublication.Configuration.backend config p session h) q s = .ok strict t)
    (ordinaryRun : validateM serialBackend q o = .ok serial u) :
    ValidationVerdict strict serial := by
  apply validator_comparison shared _ start audited ordinaryRun
  intro c w prepared planned
  dsimp only
  intro s' o' a b t' u' pastAt left right
  have paired := frame c w s' o' t' u' a b pastAt left (normal ▸ right)
  rw [← batch_backend] at left
  rw [normal] at right
  have laws := primitives c w prepared planned
  refine ⟨?_,paired⟩
  rw [backend_build]
  cases mode with
  | native =>
    apply native_collectors (o := o') (u := u') (log := log) configured left _ laws
    simpa only [backend_session, OrdinaryMode.collect, Parallel.Plan.ofPrepared] using right
  | localPallas observe =>
    apply local_collectors (o := o') (u := u') (log := log) (observer := observe) configured left _ laws
    simpa only [backend_session, OrdinaryMode.collect, Parallel.Plan.ofPrepared] using right

end Zcash.Runtime.NU8StrictVerdicts
