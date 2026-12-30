module

import all Init.System.IO
import all Init.System.ST
import all Lean.Data.Json.Basic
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
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8LocalSapling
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
structure RowPrimitives {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    (calls : List (OwnerCall h live)) (r : Request p) (packet : Json) (serial : MixedShielded.Evidence) : Prop where
  /-- Native decoding admitted the original Action inputs. The local decoder
  may still refuse operationally, but does not disagree on malformed input. -/
  source : ∀ reason, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization r.job ≠ .error (.rejected reason)
  /-- The native full decoder checks source keys, independently of signatures. -/
  keys : ∀ g, r.group = some g → g.members.all NU8SpendBatch.keyAdmitted = true
  full : ∀ e, r.group = none → decodeEvidence packet = .ok e → serial = e
  residual : ∀ g e proof binding, r.group = some g → decodeResidual packet = .ok e →
    e.receipts = [proof,binding] → ∃ spends, serial = .mk e.derived (proof :: spends ++ [binding]) ∧
      spends.map Receipt.call = g.members.map Member.call
  individual : ∀ (call : OwnerCall h live), call ∈ calls → ∀ e proof binding spends rs,
    r.group = some call.group → decodeResidual packet = .ok e → e.receipts = [proof,binding] →
    serial = .mk e.derived (proof :: spends ++ [binding]) → call.result = .ok (.inl rs) →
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
    MixedShielded.association (.modern g.modern) (.mk e.derived (e.proof :: spends ++ [e.binding])) = true := by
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
        simp [MixedShielded.Evidence.receipts,actionCallRows,hp,Batch.Residual.proofCall]
      · simp only [MixedShielded.Evidence.receipts,List.map_cons,List.map_append,order]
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

/-- Resource, provider, capability and stale outcomes are not completed
consensus rejections, even when their diagnostics mention authorization. -/
@[expose] def Refusal (f : Failure) : Prop := ∀ reason, f ≠ .rejected reason

private theorem refusal_or_rejected (f : Failure) : Refusal f ∨ ∃ reason, f = .rejected reason := by
  cases f
  case rejected rule => exact .inr ⟨rule,rfl⟩
  all_goals exact .inl (by simp [Refusal])

private theorem checkCalls_negative {i j cs rs reason}
    (ran : (RedPallas.checkCalls i j cs rs).result = .error (.rejected reason)) :
    rs.all Receipt.accepted = false := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp [RedPallas.checkCalls,RedPallas.mismatch,RedPallas.stop] at ran
  | cons c cs ih =>
    cases rs with
    | nil => simp [RedPallas.checkCalls,RedPallas.mismatch,RedPallas.stop] at ran
    | cons r rs =>
      cases h : RedPallas.operation i j c with
      | none =>
        cases hr : r.accepted <;> simp_all [RedPallas.checkCalls,RedPallas.stop]
      | some op =>
        cases hv : op.verify <;> cases hr : r.accepted <;>
          simp_all [RedPallas.checkCalls]

private theorem checkJob_negative {i j e reason}
    (prepare : ∀ r, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected r))
    (ran : (RedPallas.checkJob i j e).result = .error (.rejected reason)) :
    MixedShielded.association j e = true ∧ e.receipts.all Receipt.accepted = false := by
  unfold RedPallas.checkJob at ran
  split at ran
  · cases hp : Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j with
    | error f =>
      simp only [hp,RedPallas.stop,Except.error.injEq] at ran
      exact (prepare reason (ran ▸ hp)).elim
    | ok prepared =>
      simp only [hp] at ran
      split at ran
      · rename_i assoc
        simp only [Bool.and_eq_true] at assoc
        have associated := assoc.2
        cases hx : prepared.expected with
        | some x =>
          simp only [hx] at ran
          exact ⟨associated,checkCalls_negative ran⟩
        | none =>
          simp only [hx] at ran
          split at ran
          · split at ran
            · cases ran
            · exact ⟨associated,by simp_all⟩
          · simp [RedPallas.mismatch,RedPallas.stop] at ran
      · simp [RedPallas.mismatch,RedPallas.stop] at ran
  · simp [RedPallas.stop] at ran

private theorem batchFull_negative {p h} {config : NU8StrictCollector.BatchCollector p h} {i j e s t reason}
    (off : p.localRedJubjub = false)
    (prepare : ∀ r, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected r))
    (ran : config.full i j e s = .ok (.error (.rejected reason)) t) :
    MixedShielded.association j e = true ∧ e.receipts.all Receipt.accepted = false := by
  by_cases action : (j.pool != .sapling) = true
  · cases observer : config.observe.action with
    | none =>
      simp only [NU8StrictCollector.BatchCollector.full,NU8Acceptance.batchFullCheck,
        off,Bool.false_and,Bool.false_eq_true,action,↓reduceIte,observer] at ran
      cases ran
    | some observe =>
      simp only [NU8StrictCollector.BatchCollector.full,NU8Acceptance.batchFullCheck,
        off,Bool.false_and,Bool.false_eq_true,action,↓reduceIte,observer] at ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      exact checkJob_negative prepare (EST.Out.ok.inj ran).1
  · simp only [NU8StrictCollector.BatchCollector.full,NU8Acceptance.batchFullCheck,
      off,Bool.false_and,Bool.false_eq_true,action,↓reduceIte] at ran
    cases ran

private theorem batchResidual_negative {p h} {config : NU8StrictCollector.BatchCollector p h} {i j e s t reason}
    (ran : config.residual i j e s = .ok (.error (.rejected reason)) t) :
    e.receipts.all Receipt.accepted = false := by
  cases observer : config.observe.action <;>
    simp only [NU8StrictCollector.BatchCollector.residual,NU8Acceptance.batchResidualCheck,observer] at ran
  · cases ran
  by_cases supported : RedPallas.supported j = true <;>
    simp only [supported,↓reduceIte] at ran
  · cases pre : Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j <;> simp only [pre] at ran
    · cases ran
    rename_i prepared
    cases expected : prepared.expected <;> simp only [expected] at ran
    · cases ran
    split at ran
    · obtain ⟨_,_,_,ran⟩ := returned_bind ran
      exact checkCalls_negative (EST.Out.ok.inj ran).1
    · cases ran
  · cases ran

private inductive RowVerdict (p : Parallel.Plan) (e : MixedShielded.Evidence) (j : MixedShielded.Job) :
    Except Failure (Batch.Reply p) → Prop
  | good (associated : MixedShielded.association j e = true)
      (positive : e.receipts.all Receipt.accepted = true) : RowVerdict p e j (.ok (.individual e mark))
  | negative (associated : MixedShielded.association j e = true)
      (negative : e.receipts.all Receipt.accepted = false) (semantic : f = .rejected reason) :
      RowVerdict p e j (.error f)
  | stopped (refusal : Refusal f) : RowVerdict p e j (.error f)

private theorem check_individual {p : Parallel.Plan} {r : Request p} {e mark} :
    RowVerdict p e r.job (NU8BatchWire.checkedReply r (.individual e mark)) := by
  unfold NU8BatchWire.checkedReply Batch.check
  cases associated : MixedShielded.association r.job e with
  | false =>
    simp [associated,Except.map,Except.mapError]
    exact .stopped (by simp [Refusal,mixedError])
  | true =>
    cases positive : e.receipts.all Receipt.accepted with
    | false => simp [associated,positive,Except.map,Except.mapError]; exact .negative associated positive rfl
    | true => simp [associated,positive,Except.map,Except.mapError]; exact .good associated positive

private theorem residualFalse {e : Batch.Residual} {spends : List Receipt} (negative : e.accepted = false) :
    (e.proof :: spends ++ [e.binding]).all Receipt.accepted = false := by
  cases hp : e.proof.accepted <;> cases hb : e.binding.accepted <;>
    simp_all [Batch.Residual.accepted,List.all_append]

private theorem wire_failure_refusal {e : String} (noninvalid : e ≠ "invalid") :
    Refusal (NU8BatchWire.wireFailure e) := by
  intro reason
  unfold NU8BatchWire.wireFailure NU8BatchWire.wireError NU8LocalSapling.wireFailure
  split <;> simp_all

private theorem request_field_noninvalid (j : Json) : j.getObjVal? "request" ≠ .error "invalid" := by
  cases j <;> unfold Json.getObjVal?
  case obj kvs =>
    change (match kvs.get? "request" with
      | some v => Except.ok v
      | none => Except.error "property not found: request") ≠ Except.error "invalid"
    split
    · intro no; cases no
    · intro no
      exact (by decide : "property not found: request" ≠ "invalid") (Except.error.inj no)
  all_goals
    intro no
    exact (by decide : "object expected" ≠ "invalid") (Except.error.inj no)

private theorem frame_loop_noninvalid (replies : List (Json × String × Json)) (out : List Json) :
    (do
      for (job,line,reply) in replies do
        if line != reply.compress then throw "malformed"
        if (← reply.getObjVal? "request") != job then throw "foreign"
      return out : Except String (List Json)) ≠ .error "invalid" := by
  induction replies with
  | nil => simp [List.forIn_nil,bind,pure,Except.bind,Except.pure]
  | cons step steps ih =>
    obtain ⟨job,line,reply⟩ := step
    have malformed : (throw "malformed" : Except String Unit) = .error "malformed" := rfl
    have foreign : (throw "foreign" : Except String Unit) = .error "foreign" := rfl
    by_cases lineBad : (line != reply.compress) = true
    · simp only [List.forIn_cons, lineBad, ↓reduceIte, malformed, bind, Except.bind]
      intro eq
      exact (by decide : "malformed" ≠ "invalid") (Except.error.inj eq)
    · cases h : reply.getObjVal? "request" with
      | error e =>
        simp only [List.forIn_cons, lineBad, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, h]
        exact fun eq => request_field_noninvalid reply (h.trans (congrArg Except.error (Except.error.inj eq)))
      | ok response =>
        by_cases no : (response != job) = true
        · simp only [List.forIn_cons,lineBad,Bool.false_eq_true,↓reduceIte,bind,Except.bind,h,no,foreign]
          intro eq
          exact (by decide : "foreign" ≠ "invalid") (Except.error.inj eq)
        · simpa only [List.forIn_cons,lineBad,Bool.false_eq_true,↓reduceIte,bind,Except.bind,h,no,pure,Except.pure]
            using ih

private theorem exchange_noninvalid {lim native packets trace s t}
    (ran : NU8MixedShieldedWire.collectWithTrace lim native packets trace s = .ok (.error e) t) :
    e ≠ "invalid" := by
  intro invalid
  subst e
  unfold NU8MixedShieldedWire.collectWithTrace at ran
  obtain ⟨received,_,exchanged,ran⟩ := returned_bind ran
  have shape : received ≠ .error "invalid" := by
    intro bad
    cases bad
    unfold NU8MixedShieldedWire.exchange at exchanged
    by_cases empty : packets.isEmpty = true <;> simp only [empty,Bool.false_eq_true,↓reduceIte] at exchanged
    · cases exchanged
    cases framed : NU8Framing.pack lim.requestBytes 0 [] packets <;> simp only [framed] at exchanged
    case refused => exact (by decide : "limit" ≠ "invalid") (Except.error.inj (EST.Out.ok.inj exchanged).1)
    case ready =>
      unfold NU8MixedShieldedWire.process at exchanged
      obtain ⟨result,_,_,exchanged⟩ := returned_bind exchanged
      cases result with
      | error err =>
        exact (by decide : "capability" ≠ "invalid") (Except.error.inj (EST.Out.ok.inj exchanged).1)
      | ok response =>
        change (if response.exitCode != 0 || !response.stderr.isEmpty then
            pure (.error (match response.exitCode.toNat with
              | 11 => "capability" | 12 => "timeout" | 14 => "limit" | _ => "provider"))
          else if response.stdout.utf8ByteSize > lim.outputBytes then pure (.error "limit")
          else pure (.ok response.stdout) : IO NU8MixedShieldedWire.Packet) _ = _ at exchanged
        split at exchanged
        · split at exchanged
          all_goals
            have wrong := Except.error.inj (EST.Out.ok.inj exchanged).1
            exact (show _ ≠ _ from by decide) wrong
        · split at exchanged
          · exact (by decide : "limit" ≠ "invalid") (Except.error.inj (EST.Out.ok.inj exchanged).1)
          · cases exchanged
  have refusal : (NU8MixedShieldedWire.frames packets received).result ≠ .error "invalid" := by
    cases received with
    | error e => simpa [NU8MixedShieldedWire.frames] using shape
    | ok stream =>
      by_cases empty : packets.isEmpty = true
      · simp [NU8MixedShieldedWire.frames,empty]
      · let lines := stream.splitOn "\n"
        let replies := (packets.zip lines).map fun (job,line) =>
          (job,line,(Json.parse line).toOption.getD (.str line))
        let loop : Except String (List Json) := do
          for (job,line,reply) in replies do
            if line != reply.compress then throw "malformed"
            if (← reply.getObjVal? "request") != job then throw "foreign"
          return replies.map (·.2.2)
        simp only [NU8MixedShieldedWire.frames,empty,Bool.false_eq_true,↓reduceIte]
        change (if (lines.getLast? != some "" || lines.length != packets.length + 1) = true
          then (do throw "cardinality"; loop) else loop) ≠ .error "invalid"
        split
        · intro bad
          exact (by decide : "cardinality" ≠ "invalid") (Except.error.inj bad)
        · exact frame_loop_noninvalid _ _
  by_cases empty : (NU8MixedShieldedWire.frames packets received).rows.isEmpty = true <;>
    simp only [empty,↓reduceIte] at ran
  · exact (refusal (EST.Out.ok.inj ran).1).elim
  · obtain ⟨_,_,_,ran⟩ := returned_bind ran
    exact (refusal (EST.Out.ok.inj ran).1).elim

@[expose] def selectedDecode (r : Request p) (packet : Json) : Except String MixedShielded.Evidence :=
  if r.group.isSome then decodeResidual packet else decodeEvidence packet

structure PacketPrimitives {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    (calls : List (OwnerCall h live)) (r : Request p) (packet native : Json) : Prop where
  auditValid : ∀ a, selectedDecode r packet = .ok a → decodeEvidence native ≠ .error "invalid"
  ordinaryValid : ∀ a, decodeEvidence native = .ok a → selectedDecode r packet ≠ .error "invalid"
  evidence : ∀ e, decodeEvidence native = .ok e → RowPrimitives calls r packet e

private theorem RowPrimitives.restrict {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {calls subset : List (OwnerCall h live)} {r : Request p} {packet e}
    (found : RowPrimitives calls r packet e) (included : ∀ c ∈ subset, c ∈ calls) :
    RowPrimitives subset r packet e :=
  ⟨found.source,found.keys,found.full,found.residual,
    fun c mem => found.individual c (included c mem)⟩

set_option maxHeartbeats 1000000 in
private theorem compareVisitUsing {p : Parallel.Plan} {provider h}
    {config : NU8StrictCollector.BatchCollector provider h} {live : NU8BatchOwner.Token p}
    {r packet s t out calls serial native}
    (ran : Visit h live config.full config.residual r packet s t out calls)
    (primitives : PacketPrimitives calls r packet native)
    (ordinary : decodeEvidence native = .ok serial)
    {source : MixedShielded.Job → MixedShielded.Evidence → Prop} (localSource : source r.job serial)
    (fullNegative : ∀ {i j e s t reason}, source j e →
      (∀ r, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected r)) →
      config.full i j e s = .ok (.error (.rejected reason)) t →
      MixedShielded.association j e = true ∧ e.receipts.all Receipt.accepted = false)
    (onStart : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld)
    (groupSlot : ∀ g, r.group = some g → r.job = .modern g.modern) :
    RowVerdict p serial r.job out := by
  have primitive := primitives.evidence _ ordinary
  have valid := primitives.ordinaryValid _ ordinary
  cases ran with
  | fullDecode slot decoded =>
    exact .stopped (wire_failure_refusal (by simpa [selectedDecode,slot,decoded] using valid))
  | residualDecode slot decoded =>
    exact .stopped (wire_failure_refusal (by simpa [selectedDecode,slot,decoded] using valid))
  | residualCards => exact .stopped (by simp [Refusal])
  | residualForeign => exact .stopped (by simp [Refusal,mixedError])
  | residualCheck slot decoded cards associated reached =>
    rename_i g e proof binding f
    rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
    · exact .stopped stop
    obtain ⟨spends,same,order⟩ := primitive.residual _ _ _ _ slot decoded cards
    have rejected := batchResidual_negative reached
    rw [cards] at rejected
    have no : (Batch.Residual.mk e.derived proof binding).accepted = false := by
      simpa [Batch.Residual.accepted] using rejected
    have assoc := residualAssociated (g := g) (e := ⟨e.derived,proof,binding⟩) associated order
    have falseReceipt := residualFalse (e := ⟨e.derived,proof,binding⟩) (spends := spends) no
    rw [same,groupSlot _ slot]
    exact .negative assoc falseReceipt rfl
  | fullCheck slot decoded reached =>
    have same := primitive.full _ slot decoded
    rw [same]
    rename_i e decision
    cases decision with
    | error f =>
      rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
      · exact .stopped stop
      obtain ⟨associated,negative⟩ := fullNegative (same ▸ localSource) primitive.source reached
      exact .negative associated negative rfl
    | ok u => cases u; exact check_individual
  | residualNegative slot decoded cards associated reached negative =>
    rename_i g e proof binding
    obtain ⟨spends,same,order⟩ := primitive.residual g e proof binding slot decoded cards
    have assoc := residualAssociated (g := g) (e := ⟨e.derived,proof,binding⟩) associated order
    have no := residualFalse (e := ⟨e.derived,proof,binding⟩) (spends := spends) negative
    rw [same,groupSlot _ slot]
    exact .negative assoc no (show mixedError .invalid = .rejected "shielded authorization" from rfl)
  | owner call slot decoded cards associated reached accepted =>
    cases outcome : call.result with
    | error f =>
      rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
      · exact .stopped stop
      have actual : NU8BatchOwner.run h live call.group call.atWorld = .ok (.error (.rejected reason)) call.afterWorld :=
        outcome ▸ call.returned
      have no := NU8BatchOwner.run_strict_key_rejection (onStart call (by simp)) actual
      rw [primitive.keys _ slot] at no
      contradiction
    | ok answer =>
      have actual : NU8BatchOwner.run h live call.group call.atWorld = .ok (.ok answer) call.afterWorld :=
        outcome ▸ call.returned
      have exactReceipts := NU8BatchOwner.run_strict_receipts (onStart call (by simp)) actual
      subst answer
      obtain ⟨spends,same,order⟩ := primitive.residual _ _ _ _ slot decoded cards
      have bits := primitive.individual call (by simp) _ _ _ _ _ slot decoded cards same outcome
      have receiptEq := receipts_equal (order.trans (serialReceipts_calls _).symm)
        (bits.trans (serialReceipts_bits _).symm)
      rw [same,receiptEq]
      exact check_individual

/-- Either all reached individual decisions match, an associated native
receipt is negative, or this audit execution returned a nonsemantic stop. -/
inductive WireVerdict (p : Parallel.Plan) : List MixedShielded.Job → Nat → List MixedShielded.Evidence →
    Except Failure (List (Batch.Reply p)) → Prop
  | completed (reached : Batch.AuditRows p i jobs serial (.ok rows)) : WireVerdict p jobs i serial (.ok rows)
  | rejected (reached : Batch.AuditRows p i jobs serial (.error .invalid)) :
      WireVerdict p jobs i serial (.error (.rejected reason))
  | stopped (refusal : Refusal f) : WireVerdict p jobs i serial (.error f)

theorem WireVerdict.serial_rejected {p jobs i serial}
    (h : Batch.AuditRows p i jobs serial (.error .invalid)) :
    MixedShielded.scan jobs serial = .error .invalid := h.scan_eq.symm

/-- A packet decoded or checked at a position reached by the typed audit
loop. Merely receiving the rest of the frame does not visit its packets. -/
inductive VisitPrefix {p : Parallel.Plan} (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (full residual : NU8BatchWire.ExtraCheck) : List (Request p × Json) → World → Nat → Prop
  | here (head : Visit h live full residual r packet s t out calls) :
      VisitPrefix h live full residual ((r,packet)::rest) s 0
  | later (head : Visit h live full residual r packet s t (.ok answer) calls)
      (tail : VisitPrefix h live full residual rest t k) :
      VisitPrefix h live full residual ((r,packet)::rest) s (k+1)

private theorem compareVisitsUsing {p : Parallel.Plan} {provider h}
    {config : NU8StrictCollector.BatchCollector provider h} {live : NU8BatchOwner.Token p}
    {steps s t out calls i jobs serial} {packets : List Json}
    (ran : Visits h live config.full config.residual steps s t out calls)
    {source : MixedShielded.Job → MixedShielded.Evidence → Prop}
    (fullNegative : ∀ {i j e s t reason}, source j e →
      (∀ r, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected r)) →
      config.full i j e s = .ok (.error (.rejected reason)) t →
      MixedShielded.association j e = true ∧ e.receipts.all Receipt.accepted = false)
    (ordered : steps.map (fun step => (step.1.job,step.1.position)) = jobs.zipIdx i)
    (count : steps.length = packets.length) (decoded : packets.mapM decodeEvidence = .ok serial)
    (primitives : ∀ (k : Nat) r packet native, steps[k]? = some (r,packet) → packets[k]? = some native →
      VisitPrefix h live config.full config.residual steps s k →
      PacketPrimitives calls r packet native ∧ (∀ e, decodeEvidence native = .ok e → source r.job e))
    (onStart : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld)
    (groups : ∀ step ∈ steps, ∀ g, step.1.group = some g → step.1.job = .modern g.modern) :
    WireVerdict p jobs i serial out := by
  induction ran generalizing jobs serial i packets with
  | nil =>
    cases jobs <;> cases packets <;> simp_all
    cases decoded
    exact .completed .nil
  | @stop r packet s t f calls rest head =>
    cases jobs with
    | nil => simp at ordered
    | cons j jobs =>
      cases packets with
      | nil => simp at count
      | cons native more =>
        obtain ⟨e,es,d,_,rfl⟩ := EthLib.Base.mapM_cons_ok.mp decoded
        simp only [List.map_cons,List.zipIdx_cons,List.cons.injEq,Prod.mk.injEq] at ordered
        obtain ⟨⟨rfl,pos⟩,tailOrder⟩ := ordered
        obtain ⟨prim,localSource⟩ := primitives 0 r packet native rfl rfl (.here head)
        have pair := compareVisitUsing head prim d (localSource e d) fullNegative onStart
          (groups (r,packet) (List.mem_cons_self ..))
        cases pair with
        | negative associated no semantic =>
          subst f
          exact .rejected (.negative (mark := false) (by simp [Batch.check,associated,no]))
        | stopped lane => exact .stopped lane
  | @next r packet s t answer first rest u out later head tail ih =>
    cases jobs with
    | nil => simp at ordered
    | cons j jobs =>
      cases packets with
      | nil => simp at count
      | cons native more =>
        obtain ⟨e,es,d,ds,rfl⟩ := EthLib.Base.mapM_cons_ok.mp decoded
        simp only [List.map_cons,List.zipIdx_cons,List.cons.injEq,Prod.mk.injEq] at ordered
        obtain ⟨⟨rfl,pos⟩,tailOrder⟩ := ordered
        obtain ⟨prim,localSource⟩ := primitives 0 r packet native rfl rfl (.here head)
        have pair := compareVisitUsing head
          { auditValid := prim.auditValid, ordinaryValid := prim.ordinaryValid
            evidence := fun e decoded => (prim.evidence e decoded).restrict
              (fun _ => List.mem_append_left _) }
          d (localSource e d) fullNegative
          (fun call mem => onStart call (List.mem_append_left _ mem))
          (groups (r,packet) (List.mem_cons_self ..))
        cases pair with
        | good associated yes =>
          have tailVerdict := ih tailOrder (by simpa using count) ds
            (fun k r packet e atStep atEvidence reached =>
              let prim := primitives (k+1) r packet e (by simpa using atStep) (by simpa using atEvidence) (.later head reached)
              ⟨{ auditValid := prim.1.auditValid, ordinaryValid := prim.1.ordinaryValid
                 evidence := fun e decoded => (prim.1.evidence e decoded).restrict (fun _ => List.mem_append_right _) },
                prim.2⟩)
            (fun call mem => onStart call (List.mem_append_right _ mem))
            (fun step mem => groups step (List.mem_cons_of_mem _ mem))
          cases tailVerdict with
          | completed reached =>
            exact .completed (.next (by simp [Batch.check,associated,yes]) reached)
          | rejected reached =>
            exact .rejected (.next (mark := false) (by simp [Batch.check,associated,yes]) reached)
          | stopped lane => exact .stopped lane

open NU8StrictCollector

/-- Raw, framed packets of the actual native exchange, before `mapM` can
discard earlier successful decodes or the particular rejected packet. -/
structure NativePackets {p session log c plan s} (native : NativeShielded p session log c plan s) where private mk ::
  requests : List Json
  packets : List Json
  encoded : NU8MixedShieldedWire.encode native.limits plan = .ok requests
  exchanged : ∃ t, NU8MixedShieldedWire.collectWithTrace native.limits p.shielded requests native.trace native.entered =
    .ok (.ok packets) t

private theorem native_packets {p session log c plan s} (native : NativeShielded p session log c plan s)
    (relevant : native.answer = .error "invalid" ∨ ∃ es rows, native.answer = .ok (es,rows)) :
    ∃ observed : NativePackets native,
      match native.answer with
      | .error _ => observed.packets.mapM decodeEvidence = .error "invalid"
      | .ok (es,_) => observed.packets.mapM decodeEvidence = .ok es := by
  have ran := native.wire
  unfold NU8MixedShieldedWire.runWithTrace at ran
  cases encoded : NU8MixedShieldedWire.encode native.limits plan with
  | error e =>
    simp only [encoded] at ran
    rcases relevant with invalid | ⟨_,_,ok⟩
    · rw [invalid] at ran
      have eq := Except.error.inj (EST.Out.ok.inj ran).1
      unfold NU8MixedShieldedWire.encode at encoded
      simp only [Except.mapError] at encoded
      split at encoded <;> simp_all
      split at encoded <;> simp_all
    · rw [ok] at ran; cases ran
  | ok requests =>
    simp only [encoded] at ran
    obtain ⟨received,t,exchanged,ran⟩ := returned_bind ran
    have relevantDecoded : NU8MixedShieldedWire.evidence received = .error "invalid" ∨
        ∃ es, NU8MixedShieldedWire.evidence received = .ok es := by
      cases h : NU8MixedShieldedWire.evidence received with
      | ok es => exact .inr ⟨_,rfl⟩
      | error f =>
        simp only [h] at ran
        have eq := (EST.Out.ok.inj ran).1
        rcases relevant with bad | ⟨_,_,ok⟩
        · rw [bad] at eq
          cases eq
          exact .inl rfl
        · rw [ok] at eq; cases eq
    cases received with
    | error e =>
      simp only [NU8MixedShieldedWire.evidence,Except.mapError,bind,Except.bind] at relevantDecoded
      split at relevantDecoded <;> simp_all
    | ok packets =>
      refine ⟨⟨requests,packets,encoded,⟨t,exchanged⟩⟩,?_⟩
      unfold NU8MixedShieldedWire.evidence at ran
      cases decoded : packets.mapM decodeEvidence with
      | ok evidence =>
        simp only [Except.mapError,bind,Except.bind,decoded] at ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        rw [← (EST.Out.ok.inj ran).1]
      | error f =>
        simp only [Except.mapError,bind,Except.bind,decoded] at ran
        rcases relevant with invalid | ⟨_,_,ok⟩
        · rw [invalid] at ran ⊢
          have same := Except.error.inj (EST.Out.ok.inj ran).1
          split at same <;> simp_all
        · rw [ok] at ran
          cases ran

private theorem NativePackets.length_eq {p session log c plan s} {native : NativeShielded p session log c plan s}
    (observed : NativePackets native) : observed.packets.length = (MixedShielded.jobs plan).length := by
  obtain ⟨_,exchanged⟩ := observed.exchanged
  rw [NU8BatchWire.packets_length exchanged]
  have encoded := observed.encoded
  unfold NU8MixedShieldedWire.encode at encoded
  cases h : (MixedShielded.jobs plan).mapM (NU8MixedShieldedWire.requestJob native.limits plan.prepared) with
  | error => simp [h,Except.mapError] at encoded
  | ok requests =>
    have same : requests = observed.requests := by simpa [h,Except.mapError] using encoded
    rw [← same]
    exact EthLib.Base.mapM_ok_length h

/-- Mode stability applies only at the starts actually reached by this wire
invocation. It does not impose an immutable mode on the handle in all worlds. -/
@[expose] def StrictCalls {p : Parallel.Plan} (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : NU8MixedShieldedWire.Limits) (native : String) (trace : IO.Ref (List Json))
    (full residual : NU8BatchWire.ExtraCheck) (s : World) (gate : Option NU8LocalSapling.Gate) : Prop :=
  ∀ t result calls, NU8BatchWire.RunTrace h live limits native trace full residual gate s t result calls →
    ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld

/-- Compare physical packet positions of the reached wire invocations. The
owner receipt law applies to the actual reached owner-call vector only. -/
@[expose] def Exchanges {p h} {config : BatchCollector p h} {plan s log o}
    (audit : ActiveBatch config plan s)
    {native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o}
    (ordinary : NativePackets native) : Prop :=
  ∀ reqs packets next calls, NU8BatchWire.requestsFor plan audit.limits = .ok reqs →
    NU8MixedShieldedWire.collectWithTrace audit.limits p.shielded (reqs.filterMap (·.packet)) audit.trace audit.wireAt =
      .ok (.ok packets) next →
    Visits h audit.live config.full config.residual (reqs.zip packets) next audit.wireDone audit.wireResult calls →
    ∀ (k : Nat) (r : Request plan) packet n, (reqs.zip packets)[k]? = some (r,packet) →
      ordinary.packets[k]? = some n → PacketPrimitives calls r packet n

private theorem wire_order {p : Parallel.Plan} {lim native ref s t reqs packets}
    (built : NU8BatchWire.requestsFor p lim = .ok reqs)
    (received : NU8MixedShieldedWire.collectWithTrace lim native (reqs.filterMap (·.packet)) ref s = .ok (.ok packets) t) :
    (reqs.zip packets).map (fun step => (step.1.job,step.1.position)) = p.shielded.zipIdx ∧
    ∀ step ∈ reqs.zip packets, ∀ g, step.1.group = some g → step.1.job = .modern g.modern := by
  have packetCount := NU8BatchWire.packets_length received
  rw [NU8BatchWire.native_requests_length built] at packetCount
  have lefts := List.map_fst_zip (l₁ := reqs) (l₂ := packets) (by omega)
  have order := NU8BatchWire.requests_ordered built
  constructor
  · calc
      _ = ((reqs.zip packets).map Prod.fst).map (fun r => (r.job,r.position)) := by rw [List.map_map]; rfl
      _ = _ := by rw [lefts,order]
  · intro step member g slot
    have atRequest : step.1 ∈ reqs := lefts ▸ List.mem_map_of_mem member
    exact NU8BatchWire.requests_group built atRequest slot

private theorem wire_audit_serial {p h} {config : BatchCollector p h} {plan s log o}
    (audited : ActiveBatch config plan s)
    {native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o}
    (ordinary : NativePackets native) {es}
    (decoded : ordinary.packets.mapM decodeEvidence = .ok es)
    (off : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (matched : Exchanges audited ordinary)
    (strict : StrictCalls h audited.live audited.limits p.shielded audited.trace config.full config.residual
      audited.wireAt (config.saplingGate plan)) :
    WireVerdict plan plan.shielded 0 es audited.wireResult := by
  obtain ⟨calls,actual⟩ := NU8BatchWire.wire_returned audited.wire
  have reached := strict _ _ calls actual
  rw [config.saplingGate_none plan nativeSapling] at actual
  generalize beginning : audited.wireAt = entered at actual
  generalize ending : audited.wireDone = exited at actual
  generalize eq : audited.wireResult = value at actual ⊢
  cases actual with
  | requests refused => exact .stopped (by simp [Refusal,NU8BatchWire.wireFailure,NU8BatchWire.wireError,
      NU8LocalSapling.wireFailure])
  | exchange built refused => exact .stopped (wire_failure_refusal (exchange_noninvalid refused))
  | rows built received visited =>
    have ⟨order,groups⟩ := wire_order built received
    have count := congrArg List.length order
    simp only [List.length_map,List.length_zipIdx] at count
    exact compareVisitsUsing visited (source := fun _ _ => True)
      (fun _ => batchFull_negative off) order (count.trans ordinary.length_eq.symm) decoded
      (fun k r packet n step response _ =>
        ⟨matched _ _ _ _ built (beginning.symm ▸ received) (ending.symm ▸ eq.symm ▸ visited)
          k r packet n step response,fun _ _ => trivial⟩) reached groups

private theorem visit_decoded {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t out calls}
    (seen : Visit h live full residual r packet s t out calls) :
    ∀ rows, out = .ok rows → ∃ e, selectedDecode r packet = .ok e := by
  cases seen
  case fullCheck slot decoded reached =>
    exact fun _ _ => ⟨_,by simpa only [selectedDecode,slot,Option.isSome,Bool.false_eq_true,ite_false] using decoded⟩
  case owner call slot decoded cards associated reached accepted =>
    exact fun _ _ => ⟨_,by simpa only [selectedDecode,slot,Option.isSome,ite_true] using decoded⟩
  all_goals simp

private theorem visits_decoded {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual steps s t out calls}
    (seen : Visits h live full residual steps s t out calls) :
    ∀ rows, out = .ok rows → ∀ (k : Nat) r packet, steps[k]? = some (r,packet) →
      ∃ e, selectedDecode r packet = .ok e := by
  induction seen with
  | nil => simp
  | stop => simp
  | @next r packet s t row first _ _ out later head tail ih =>
    intro rows result k a b found
    cases out with
    | error => cases result
    | ok rs =>
      cases k with
      | zero =>
        have same : (r,packet) = (a,b) := Option.some.inj found
        cases same
        exact visit_decoded head _ rfl
      | succ k => exact ih rs rfl k a b found

private theorem wire_not_native_input {p h} {config : BatchCollector p h} {plan s log o rows}
    (audit : ActiveBatch config plan s) (ok : audit.wireResult = .ok rows)
    {native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o}
    (ordinary : NativePackets native) (matched : Exchanges audit ordinary) (nativeSapling : p.localSapling = none)
    (bad : ordinary.packets.mapM decodeEvidence = .error "invalid") : False := by
  obtain ⟨k,inside,negative,_⟩ := EthLib.Base.mapM_error bad
  obtain ⟨calls,trace⟩ := NU8BatchWire.wire_returned audit.wire
  rw [config.saplingGate_none plan nativeSapling,ok] at trace
  generalize beginning : audit.wireAt = entered at trace
  generalize ending : audit.wireDone = exited at trace
  cases trace with
  | rows built received visited =>
    rename_i reqs packets next
    obtain ⟨order,_⟩ := wire_order built received
    have count := congrArg List.length order
    simp only [List.length_map,List.length_zipIdx] at count
    have nativeCount := ordinary.length_eq
    change ordinary.packets.length = plan.shielded.length at nativeCount
    have atIdx : k < (reqs.zip packets).length := by omega
    have found := List.getElem?_eq_getElem atIdx
    revert found
    generalize (reqs.zip packets)[k] = step
    rcases step with ⟨r,packet⟩
    intro found
    obtain ⟨e,decoded⟩ := visits_decoded visited _ rfl _ _ _ found
    exact (matched _ _ _ _ built (beginning.symm ▸ received) (ending.symm ▸ ok.symm ▸ visited) _ _ _ _ found
      (List.getElem?_eq_getElem inside)).auditValid _ decoded negative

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
    simp only [MixedShielded.finish,impossible,bind,Except.bind] at native
    split at native <;> cases native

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

private theorem incremental_individual {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate rs used log s t out calls}
    (seen : NU8BatchWire.IncrementalVisits h live limits native trace full residual gate rs used log s t out calls)
    (strict : ∀ call ∈ calls, NU8BatchOwner.StrictStart h live call.atWorld) :
    ∀ rows, out = .ok rows → rows.flatMap Batch.Reply.observations = [] := by
  induction seen with
  | nil => intro rows eq; cases eq; rfl
  | stop => intro rows eq; cases eq
  | next head tail ih =>
    rename_i row first rest u out later log
    intro rows eq
    cases out with
    | error => cases eq
    | ok rs =>
      cases eq
      have individual : ∃ e mark, row = Batch.Reply.individual (p := p) e mark := by
        generalize hrow : (Except.ok row : Except Failure (Batch.Reply p)) = answer at head
        cases head with
        | failed => cases hrow
        | localRow slot reached =>
          rename_i decision
          cases decided : decision with
          | error f => simp [decided,Except.bind] at hrow
          | ok e => exact checked_individual_shape (by simpa only [decided,Except.bind] using hrow.symm)
        | nativeRow _ _ reached =>
          exact visit_individual (hrow.symm ▸ reached)
            (fun call mem => strict call (List.mem_append_left _ mem))
      obtain ⟨_,_,rfl⟩ := individual
      exact ih (fun call mem => strict call (List.mem_append_right _ mem)) rs rfl

private theorem wire_individual {p : Parallel.Plan} {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate s t rows}
    (seen : NU8BatchWire.run h live limits native trace full residual gate s = .ok (.ok rows) t)
    (strict : StrictCalls h live limits native trace full residual s gate) :
    rows.flatMap Batch.Reply.observations = [] := by
  obtain ⟨calls,ran⟩ := NU8BatchWire.wire_returned seen
  have reached := strict t (.ok rows) calls ran
  cases ran with
  | rows built received visited =>
    exact all_individual visited reached rows rfl
  | incremental _ _ visited =>
    exact incremental_individual visited reached rows rfl

/-- A successful strict worker result has no conditional observation. This
uses the actual owner start mode at each reached call, not the configured
mode sampled before the attempt. -/
theorem strict_observations {p session h q out} {a : NU8BatchPublication.BatchReadback p session h q out}
    (reached : NU8BatchPublication.Reached a)
    (strict : ∀ (wire : NU8BatchPublication.WireReached p h a.configuration _ reached.answers.shielded),
      StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt
        wire.saplingGate) :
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
      StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt
        wire.saplingGate)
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
        StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt
        wire.saplingGate)
    (meaning : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a), NU8BatchPublication.Semantics m r)
    (prior : Fidelity m q.before) : Source m q out.after := by
  obtain ⟨a⟩ := NU8BatchPublication.batch_returned returned
  obtain ⟨r⟩ := a.reached
  exact strict_source r (strict a r) (meaning a r) prior

/-- The selected local Sapling gate yields installed proof-bearing evidence
without any probabilistic exception on an actual strict worker return. -/
theorem strict_worker_installedLocal {m p session traces h q out}
    (returned : Returned (NU8BatchPublication.batchAttempt p session traces h q) (.ok out))
    (selected : p.localSapling = some keys) (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (strict : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a)
      (wire : NU8BatchPublication.WireReached p h a.configuration _ r.answers.shielded),
        StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt
          wire.saplingGate)
    (laws : ∀ a : NU8BatchPublication.BatchReadback p session h q out,
      NU8BatchPublication.LocalSemantics m a) : SaplingLocal.Installed keys m q out := by
  obtain ⟨a⟩ := NU8BatchPublication.batch_returned returned
  obtain ⟨r⟩ := a.reached
  apply a.installedLocal selected prior (laws a)
  rw [strict_observations r (strict a r)]
  rintro ⟨_,member,_⟩
  exact List.not_mem_nil member

/-- Value-level classifier used by the actual collector comparison. An early
audit rejection can still be paired with ordinary *collection* success:
the reached negative is retained for the ordinary authorization finisher. -/
inductive CollectionVerdict (build : Authorization.PQ.Build) (p : Parallel.Plan) :
    Except Failure (Batch.Answers p) → Except Failure Answers → Prop
  | matched (rows : Batch.AuditCollection build p strict serial) :
      CollectionVerdict build p strict serial
  | earlyNegative (passed : Transparent.check p.owner.candidate.prepared build a.scripts a.old = .ok checked)
      (rows : Batch.AuditRows p 0 p.shielded a.shielded (.error .invalid)) :
      CollectionVerdict build p (.error (.rejected reason)) (.ok a)
  | rejected : CollectionVerdict build p (.error (.rejected first)) (.error (.rejected second))
  | strictStop (stop : Refusal f) : CollectionVerdict build p (.error f) serial
  | ordinaryStop (stop : Refusal f) : CollectionVerdict build p strict (.error f)

/-- Compare only the exchanges actually reached by these two invocations.
A stopped primitive need not supply an answer; successful and negative
recovery decisions are both covered when the two recovery exchanges complete. -/
structure PrimitiveComparisons {p h} (config : BatchCollector p h) (plan : Parallel.Plan)
    (log : Log) (s o : World) : Prop where
  scripts : ∀ (a : ScriptsAt p plan.owner.session plan.owner.candidate (config.run plan) s)
    (b : ScriptsAt p plan.owner.session plan.owner.candidate
      (ordinary p plan.owner.session log plan.owner.candidate plan.mixed) o),
    a.reply.answers = b.reply.answers ∧ a.reply.old = b.reply.old
  owner : ∀ (active : ActiveBatch config plan s),
    StrictCalls h active.live active.limits p.shielded active.trace config.full config.residual
      active.wireAt (config.saplingGate plan)
  shielded : ∀ (active : ActiveBatch config plan s)
    (native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o)
    (packets : NativePackets native), Exchanges active packets
  /-- Source input decoding agrees on malformed-input rejection; no assumption
  is made that the selected local signature verification passes. -/
  source : ∀ (native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o)
    es rows, native.answer = .ok (es,rows) → ∀ j ∈ plan.shielded,
      ∀ reason, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason)
  recovery : ∀ (a : RecoveryAt p plan.owner.candidate.job (config.run plan) s)
    (b : RecoveryAt p plan.owner.candidate.job (ordinary p plan.owner.session log plan.owner.candidate plan.mixed) o),
    a.answer = b.answer ∨
    (∃ f, a.answer = .error f ∧ Refusal f) ∨ (∃ f, b.answer = .error f ∧ Refusal f)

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

private theorem collector_errors {build p f g} :
    CollectionVerdict build p (.error f) (.error g) := by
  rcases refusal_or_rejected f with stop | ⟨_,rfl⟩
  · exact .strictStop stop
  rcases refusal_or_rejected g with stop | ⟨_,rfl⟩
  · exact .ordinaryStop stop
  · exact .rejected

private theorem same_script_gate {p} {c : Economics.Candidate} {a b : NU8Transparent.Collected}
    (answers : a.answers = b.answers) (old : a.old = b.old) :
    scriptGate p c a = scriptGate p c b := by unfold scriptGate; rw [answers,old]

private theorem audit_positive {p i js es out} (reached : Batch.AuditRows p i js es out) :
    ∀ rows, out = .ok rows → MixedShielded.scan js es = .ok () := by
  induction reached with
  | nil => simp [MixedShielded.scan]
  | negative => simp
  | residualNegative => simp
  | @next i j e mark js es out checked tail ih =>
    intro rows returned
    cases out with
    | error => cases returned
    | ok rs =>
      unfold Batch.check at checked
      cases associated : MixedShielded.association j e <;> cases bits : e.receipts.all Receipt.accepted <;>
        simp_all [MixedShielded.scan]

private theorem pallas_positive_not_rejected {jobs es start reason}
    (source : ∀ j ∈ jobs, ∀ reason,
      Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason))
    (positive : MixedShielded.scan jobs es = .ok ())
    (localReturn : (RedPallas.scan start jobs es).result = .error (.rejected reason)) : False := by
  induction jobs generalizing start es with
  | nil => cases es <;> simp [RedPallas.scan,RedPallas.mismatch,RedPallas.stop] at localReturn
  | cons j js ih =>
    cases es with
    | nil => simp [RedPallas.scan,RedPallas.mismatch,RedPallas.stop] at localReturn
    | cons e es =>
      have head : MixedShielded.association j e = true ∧ e.receipts.all Receipt.accepted = true ∧
          MixedShielded.scan js es = .ok () := by
        unfold MixedShielded.scan at positive
        split at positive <;> try cases positive
        split at positive <;> try cases positive
        exact ⟨by assumption,by assumption,positive⟩
      obtain ⟨_,yes,tail⟩ := head
      rw [RedPallas.scan,RedPallas.Report.before] at localReturn
      cases job : (RedPallas.checkJob start j e).result with
      | error f =>
        simp only [job,Except.error.injEq] at localReturn
        subst f
        rw [(checkJob_negative (source _ (by simp)) job).2] at yes
        contradiction
      | ok u =>
        cases u
        exact ih (fun job mem => source job (List.mem_cons_of_mem _ mem)) tail (by simpa only [job] using localReturn)

private theorem guard_positive_not_rejected {p plan es reason}
    (source : ∀ j ∈ MixedShielded.jobs plan, ∀ reason,
      Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason))
    (positive : MixedShielded.scan (MixedShielded.jobs plan) es = .ok ())
    (negative : nativeGuard p plan es = .error (.rejected reason)) : False := by
  unfold nativeGuard NU8Acceptance.shieldedCheck at negative
  split at negative
  · exact pallas_positive_not_rejected source positive negative
  · split at negative
    · simp only [MixedShielded.finish,positive,bind,Except.bind] at negative
      split at negative <;> cases negative
    · cases negative

private theorem audit_return_error {p h} {config : BatchCollector p h} {plan s strict}
    (active : ActiveBatch config plan s)
    (tail : match active.wireResult with
      | .error f => strict = .error f
      | .ok rows => RecoveryTail p plan.owner.candidate.job (config.run plan) s
          (·.map fun replies => ⟨active.scripts.reply.answers,active.scripts.reply.old,rows,replies⟩) strict)
    (ordinaryInvalid : ∀ rows, active.wireResult = .ok rows → False) :
    ∃ f, strict = .error f := by
  cases eq : active.wireResult with
  | error f => exact ⟨f,by simpa only [eq] using tail⟩
  | ok rows => exact (ordinaryInvalid rows eq).elim

set_option maxHeartbeats 1500000 in
theorem native_collectors {p h} {config : BatchCollector p h} {plan s t o u log strict serial}
    (configured : p.workers = none) (off : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (audited : config.run plan s = .ok strict t)
    (ordinaryRun : ordinary p plan.owner.session log plan.owner.candidate plan.mixed o = .ok serial u)
    (laws : PrimitiveComparisons config plan log s o) :
    CollectionVerdict p.scripts.pq.identity plan strict serial := by
  rcases batch_reached configured audited with ⟨f,stop,rfl⟩ | ⟨batchScripts,f,batchGate,rfl⟩ | ⟨active,batchTail⟩
  · exact .strictStop stop
  · rcases ordinary_reached ordinaryRun with ⟨f,stop,rfl⟩ | ⟨serialScripts,g,serialGate,rfl⟩ | ⟨native,_⟩
    · exact .ordinaryStop stop
    · exact collector_errors
    · have eq := same_script_gate (p := p) (c := plan.owner.candidate) (laws.scripts batchScripts native.scripts).1
          (laws.scripts batchScripts native.scripts).2
      rw [batchGate,native.transparent] at eq
      cases eq
  rcases ordinary_reached ordinaryRun with ⟨f,stop,rfl⟩ | ⟨serialScripts,g,serialGate,rfl⟩ | ⟨native,serialTail⟩
  · exact .ordinaryStop stop
  · have eq := same_script_gate (p := p) (c := plan.owner.candidate) (laws.scripts active.scripts serialScripts).1
        (laws.scripts active.scripts serialScripts).2
    rw [active.transparent,serialGate] at eq
    cases eq
  obtain ⟨sameAnswers,sameOld⟩ := laws.scripts active.scripts native.scripts
  cases nativeOut : native.answer with
  | error err =>
    rw [nativeOut] at serialTail
    subst serial
    by_cases invalid : err = "invalid"
    · subst err
      obtain ⟨observed,decoded⟩ := native_packets native (.inl nativeOut)
      rw [nativeOut] at decoded
      obtain ⟨_,rfl⟩ := audit_return_error active batchTail
        (fun _ ok => wire_not_native_input active ok observed (laws.shielded active native observed) nativeSapling decoded)
      exact collector_errors
    · exact .ordinaryStop (by
        intro reason
        unfold nativeWireFailure NU8LocalSapling.wireFailure
        split <;> simp_all)
  | ok payload =>
    obtain ⟨es,report⟩ := payload
    obtain ⟨observed,decoded⟩ := native_packets native (.inr ⟨_,_,nativeOut⟩)
    rw [nativeOut] at decoded serialTail
    dsimp only at decoded serialTail
    have pairing := wire_audit_serial active observed decoded off nativeSapling (laws.shielded active native observed)
      (laws.owner active)
    generalize wireOut : active.wireResult = value at pairing batchTail
    cases pairing with
    | stopped refused => exact batchTail.symm ▸ CollectionVerdict.strictStop refused
    | rejected negative =>
      rw [batchTail]
      cases guard : nativeGuard p plan.mixed es with
      | error f =>
        rw [guard] at serialTail
        exact serialTail.symm ▸ collector_errors
      | ok guardUnit =>
        cases guardUnit
        rw [guard] at serialTail
        cases serialTail with
        | returned recovery =>
          cases eq : recovery.answer with
          | error f => simpa [eq,Except.map] using (collector_errors (build := p.scripts.pq.identity) (p := plan))
          | ok replies =>
            simp only [Except.map]
            exact .earlyNegative (transparent_checked native.transparent) negative
    | completed complete =>
      have positive := audit_positive complete _ rfl
      have source := laws.source native _ _ nativeOut
      cases guard : nativeGuard p plan.mixed es with
      | error f =>
        rw [guard] at serialTail
        subst serial
        rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
        · exact .ordinaryStop stop
        · exact (guard_positive_not_rejected source positive guard).elim
      | ok guardUnit =>
        cases guardUnit
        rw [guard] at serialTail
        cases batchTail with
        | returned first =>
          cases serialTail with
          | returned second =>
            rcases laws.recovery first second with same | ⟨f,err,stop⟩ | ⟨f,err,stop⟩
            · rw [same,sameAnswers,sameOld]
              cases eq : second.answer with
              | error f => exact collector_errors
              | ok replies =>
                exact .matched (.complete complete
                  (NU8BatchWire.decoded_actionSessions plan.owner.session decoded))
            · rw [err]; exact .strictStop stop
            · rw [err]; exact .ordinaryStop stop

private theorem ordinary_source {p h} {config : BatchCollector p h} {plan log s o a t}
    (laws : PrimitiveComparisons config plan log s o)
    (ordinaryRun : ordinary p plan.owner.session log plan.owner.candidate plan.mixed o = .ok (.ok a) t) :
    ∀ j ∈ plan.shielded, ∀ reason,
      Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason) := by
  rcases ordinary_reached ordinaryRun with ⟨_,_,no⟩ | ⟨_,_,_,no⟩ | ⟨active,tail⟩
  · cases no
  · cases no
  cases eq : active.answer with
  | error => rw [eq] at tail; cases tail
  | ok pair =>
    obtain ⟨es,rows⟩ := pair
    exact laws.source _ _ _ eq

/-- The selected local RedPallas wrapper (also used by local Sinsemilla)
preserves successful individual evidence. A paired false decision may be
reported earlier, but a provider disagreement is still a nonsemantic stop. -/
theorem local_collectors {p h} {config : BatchCollector p h} {plan s t o u log observer strict serial}
    (configured : p.workers = none) (off : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (audited : config.run plan s = .ok strict t)
    (ordinaryRun : localOrdinary p plan.owner.session log observer plan.owner.candidate plan.mixed o = .ok serial u)
    (laws : PrimitiveComparisons config plan log s o) :
    CollectionVerdict p.scripts.pq.identity plan strict serial := by
  obtain ⟨_,native,nativeRun,rfl⟩ := local_returned ordinaryRun
  have paired := native_collectors configured off nativeSapling audited nativeRun laws
  cases native with
  | error f => exact paired
  | ok a =>
    cases checked : (RedPallas.inspect plan.mixed a.shielded).result with
    | ok v =>
      cases v
      simpa only [Except.bind,checked,Except.map] using paired
    | error f =>
      simp only [Except.bind,checked,Except.map]
      rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
      · exact .ordinaryStop stop
      cases paired with
      | matched rows =>
        cases rows with
        | complete complete =>
          exact (pallas_positive_not_rejected (ordinary_source laws nativeRun) (audit_positive complete _ rfl) checked).elim
        | negative => exact .rejected
      | earlyNegative => exact .rejected
      | strictStop stop => exact .strictStop stop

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
    (workers : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none) :
    (config.backend p session h).ordinary.collect = OrdinaryMode.collect .native p session config.log := by
  unfold NU8BatchPublication.Configuration.backend OrdinaryMode.collect ordinary
  cases p.localPedersen <;> cases p.localSinsemilla <;>
    simp only [workers,scripts,nativeSapling,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem redpallas_configured_collect {config : NU8BatchPublication.Configuration} {p h session ref}
    (workers : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none) :
    (NU8RedPallas.observed ref (config.backend p session h).ordinary).collect =
      OrdinaryMode.collect (.localPallas (NU8RedPallas.observe ref)) p session config.log := by
  unfold NU8RedPallas.observed RedPallas.withObserver OrdinaryMode.collect localOrdinary
  rw [native_configured_collect workers scripts nativeSapling]
  rfl

theorem sinsemilla_configured_collect {config : NU8BatchPublication.Configuration} {p h session ref observe}
    (workers : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none) :
    (ProtocolSinsemilla.backend (config.backend p session h).ordinary observe (NU8RedPallas.observe ref)).collect =
      OrdinaryMode.collect (.localPallas (NU8RedPallas.observe ref)) p session config.log := by
  rw [ProtocolSinsemilla.backend_commutes]
  change (NU8RedPallas.observed ref _).collect = _
  unfold NU8RedPallas.observed RedPallas.withObserver OrdinaryMode.collect localOrdinary
  rw [(ProtocolSinsemilla.preserved _ _).2.2.2.1,native_configured_collect workers scripts nativeSapling]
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

/-- Classification of the two returned values without their execution indices.
Different first failing rules still give the same semantic rejection decision. -/
inductive VerdictComparison {q : Scope} :
    Except Failure (Ready q) → Except Failure (Ready q) → Prop
  | agreed (same : result strict = result serial) : VerdictComparison strict serial
  | rejected : VerdictComparison (.error (.rejected first)) (.error (.rejected second))
  | auditStopped (stop : Refusal f) : VerdictComparison (.error f) serial
  | ordinaryStopped (stop : Refusal f) : VerdictComparison strict (.error f)

/-- A verdict comparison of the actual selected validator executions.
Refusals retain their exact failure and invocation, but do not participate
in consensus agreement. Both successful results retain the full state. -/
structure ValidationVerdict {q : Scope} (audit ordinary : IO (Except Failure (Ready q)))
    (s o t u : World) (strict serial : Except Failure (Ready q)) : Prop where private mk ::
  audited : audit s = .ok strict t
  checked : ordinary o = .ok serial u
  comparison : VerdictComparison strict serial

theorem ValidationVerdict.state_eq {q : Scope} {a b : Ready q}
    {audit serialIO : IO (Except Failure (Ready q))}
    (matched : ValidationVerdict (q := q) audit serialIO s o t u (.ok a) (.ok b)) : a.after = b.after := by
  cases matched.comparison with
  | agreed same => exact Except.ok.inj same

theorem ValidationVerdict.transfer_source {q : Scope} {a b : Ready q} {m}
    {audit serialIO : IO (Except Failure (Ready q))}
    (matched : ValidationVerdict (q := q) audit serialIO s o t u (.ok a) (.ok b)) (source : Source m q a.after) :
    Source m q b.after := matched.state_eq ▸ source

theorem ValidationVerdict.audit_rejected_not_success {q : Scope} {b : Ready q}
    {audit serialIO : IO (Except Failure (Ready q))}
    (matched : ValidationVerdict (q := q) audit serialIO s o t u (.error (.rejected reason)) (.ok b)) : False := by
  cases matched.comparison with
  | agreed same => cases same
  | auditStopped stop => exact stop reason rfl

theorem ValidationVerdict.ordinary_rejected_not_success {q : Scope} {a : Ready q}
    {audit serialIO : IO (Except Failure (Ready q))}
    (matched : ValidationVerdict (q := q) audit serialIO s o t u (.ok a) (.error (.rejected reason))) : False := by
  cases matched.comparison with
  | agreed same => cases same
  | ordinaryStopped stop => exact stop reason rfl

private def Compares (past : World → World → Prop) (x y : IO (Except Failure (Ready q))) : Prop :=
  ∀ {s o a b t u}, past s o → x s = .ok a t → y o = .ok b u → VerdictComparison a b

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

private theorem cmpReached {past : World → World → Prop} {same : α → β → Prop}
    {x : IO α} {y : IO β} {next : α → IO (Except Failure (Ready q))}
    {serial : β → IO (Except Failure (Ready q))} {s o a b t u}
    (head : ∀ {i j ss oo}, x s = .ok i ss → y o = .ok j oo → same i j ∧ past ss oo)
    (tail : ∀ a b, same a b → Compares past (next a) (serial b))
    (strict : (x >>= next) s = .ok a t) (ordinary : (y >>= serial) o = .ok b u) :
    VerdictComparison a b := by
  obtain ⟨first,s',strict,done⟩ := returned_bind strict
  obtain ⟨second,o',ordinary,finish⟩ := returned_bind ordinary
  obtain ⟨matchHead,states⟩ := head strict ordinary
  exact tail first second matchHead states done finish

private theorem cmpSame {past : World → World → Prop} {x y : IO α}
    {next serial : α → IO (Except Failure (Ready q))}
    (head : Batch.PairedIO past Eq x y) (tail : ∀ a, Compares past (next a) (serial a)) :
    Compares past (x >>= next) (y >>= serial) :=
  cmpBind head (fun a _ eq => eq ▸ tail a)

private theorem cmpPure {past : World → World → Prop} {a b : Except Failure (Ready q)}
    (same : VerdictComparison a b) : Compares past (pure a) (pure b) := by
  intro _ _ _ _ _ _ _ left right
  exact (EST.Out.ok.inj left).1 ▸ (EST.Out.ok.inj right).1 ▸ same

private theorem run_header {audit normal q past} (laws : SharedIO audit normal q past) (block : Block.Result) :
    Batch.PairedIO past Eq (Header.checkM audit.header q block) (Header.checkM normal.header q block) := by
  unfold Header.checkM
  split
  · exact Batch.pairedPure rfl
  · exact Batch.pairedMap (laws.header _) _

/-- The selected validator reached collection for `c,w` from this starting
world, after actual admission, preparation, header, and planned milestones. -/
structure CollectorEntry (backend : Backend IO) (q : Scope) (start : World)
    (c : Economics.Candidate) (w : Work) (entered : World) : Prop where
  admitted : Supported q
  prepared : Economics.staged backend.send q = .ok c
  path : ∃ (a b h : World) (header : Except Failure Zcash.Validation.Historical.HeaderRecord),
    backend.milestone "admitted" start = .ok () a ∧
    backend.milestone "prepared" a = .ok () b ∧
    Header.checkM backend.header q c.prepared.block b = .ok header h ∧
    beginWithHeader q c header = .ok w ∧
    backend.milestone "planned" h = .ok () entered

private theorem validator_comparison {b : BatchBackend IO} {serialBackend : Backend IO} {q past s o t u strict serial}
    (shared : SharedIO b.ordinary serialBackend q past)
    (collects : ∀ c (w : Work) ss oo, CollectorEntry b.ordinary q s c w ss →
      CollectorEntry serialBackend q o c w oo →
      let plan := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
      ∀ a r tt uu, past ss oo →
      b.collect plan ss = .ok a tt → serialBackend.collect c w.plan oo = .ok r uu →
      CollectionVerdict b.ordinary.build plan a r ∧ past tt uu)
    (start : past s o) (audited : validateBatchM b q s = .ok strict t)
    (ordinaryRun : validateM serialBackend q o = .ok serial u) :
    VerdictComparison strict serial := by
  unfold validateBatchM validateWithM at audited
  unfold validateM validateWithM at ordinaryRun
  cases admitted : admit q with
  | error e =>
    simp only [admitted] at audited ordinaryRun
    exact .agreed (congrArg result ((Batch.return_value audited).symm.trans (Batch.return_value ordinaryRun)))
  | ok admittedUnit =>
    cases admittedUnit
    simp only [admitted] at audited ordinaryRun
    have domain : Supported q := by
      unfold admit at admitted
      split at admitted <;> first | assumption | cases admitted
    obtain ⟨⟨⟩,s₁,strictAdmit,audited⟩ := returned_bind audited
    obtain ⟨⟨⟩,o₁,serialAdmit,ordinaryRun⟩ := returned_bind ordinaryRun
    have paired₁ := ((shared.milestone "admitted") start strictAdmit serialAdmit).2
    rw [← shared.preparation] at ordinaryRun
    cases prep : Economics.staged b.ordinary.send q with
    | error e =>
      simp only [prep] at audited ordinaryRun
      exact .agreed (congrArg result ((Batch.return_value audited).symm.trans (Batch.return_value ordinaryRun)))
    | ok c =>
      simp only [prep] at audited ordinaryRun
      obtain ⟨⟨⟩,s₂,strictPrep,audited⟩ := returned_bind audited
      obtain ⟨⟨⟩,o₂,serialPrep,ordinaryRun⟩ := returned_bind ordinaryRun
      have paired₂ := ((shared.milestone "prepared") paired₁ strictPrep serialPrep).2
      obtain ⟨header,s₃,strictHeader,audited⟩ := returned_bind audited
      obtain ⟨other,o₃,serialHeader,ordinaryRun⟩ := returned_bind ordinaryRun
      obtain ⟨rfl,paired₃⟩ := run_header shared c.prepared.block paired₂ strictHeader serialHeader
      cases planned : beginWithHeader q c header with
      | error e =>
        simp only [planned] at audited ordinaryRun
        exact .agreed (congrArg result ((Batch.return_value audited).symm.trans (Batch.return_value ordinaryRun)))
      | ok w =>
        simp only [planned] at audited ordinaryRun
        obtain ⟨⟨⟩,s₄,strictPlanned,audited⟩ := returned_bind audited
        obtain ⟨⟨⟩,o₄,serialPlanned,ordinaryRun⟩ := returned_bind ordinaryRun
        have paired₄ := ((shared.milestone "planned") paired₃ strictPlanned serialPlanned).2
        have strictEntry : CollectorEntry b.ordinary q s c w s₄ :=
          ⟨domain,prep,_,_,_,_,strictAdmit,strictPrep,strictHeader,planned,strictPlanned⟩
        have ordinaryEntry : CollectorEntry serialBackend q o c w o₄ :=
          ⟨domain,shared.preparation ▸ prep,_,_,_,_,serialAdmit,serialPrep,serialHeader,planned,serialPlanned⟩
        unfold readBatch at audited
        unfold readOrdinary at ordinaryRun
        simp only [Batch.ioBindAssoc] at audited ordinaryRun
        refine cmpReached (fun a b => collects c w s₄ o₄ strictEntry ordinaryEntry _ _ _ _ paired₄ a b) ?_
          audited ordinaryRun
        intro collected original related
        rw [← shared.build]
        cases related with
        | rejected =>
          simp only [Batch.ioPureBind]
          exact cmpPure .rejected
        | earlyNegative passed rows =>
          have auth := (Batch.AuditCollection.negative passed rows).authorize_eq
          simp only [Except.bind] at auth
          simp only [Batch.ioBindAssoc,Batch.ioPureBind,← auth,Except.map]
          intro _ _ _ _ _ _ _ left right
          obtain ⟨⟨⟩,_,_,finished⟩ := returned_bind right
          exact (Batch.return_value left) ▸ (Batch.return_value finished) ▸ VerdictComparison.rejected
        | strictStop stage =>
          simp only [Batch.ioPureBind]
          intro _ _ _ _ _ _ _ left _
          exact (EST.Out.ok.inj left).1 ▸ VerdictComparison.auditStopped stage
        | ordinaryStop stop =>
          simp only [Batch.ioPureBind]
          intro _ _ _ _ _ _ _ _ right
          exact (EST.Out.ok.inj right).1 ▸ VerdictComparison.ordinaryStopped stop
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

/-- Applicable primitive premises after actual preparation and header checks.
The group and each call are derived from that indexed plan. -/
@[expose] def PreparedPrimitives (config : NU8BatchPublication.Configuration) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (session : Nat) (mode : OrdinaryMode) (log : Log)
    (serial : Backend IO) (q : Scope) (past : World → World → Prop) (s o : World) : Prop :=
  let b := config.backend p session h
  ∀ c (w : Work) ss oo,
    CollectorEntry b.ordinary q s c w ss → CollectorEntry serial q o c w oo →
    let plan := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
    ∀ a r t u, past ss oo →
      b.collect plan ss = .ok a t → mode.collect p session log c w.plan oo = .ok r u →
      PrimitiveComparisons (BatchCollector.ofConfiguration config p h) plan log ss oo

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
diagnostic as the audit rejection. `off` selects the native/RedPallas/
Sinsemilla ordinary collection family, not the separate local-RedJubjub
collector. `strict_worker_source` does not exclude that opt-in path. -/
theorem validateIO_strict_serial {p : NU8Acceptance.Providers} {h session config mode log serialBackend q past s o t u strict serial}
    (configured : p.workers = none) (off : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (normal : serialBackend.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (NU8BatchPublication.Configuration.backend config p session h).ordinary serialBackend q past)
    (primitives : PreparedPrimitives config p h session mode log serialBackend q past s o)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o)
    (audited : validateBatchM (NU8BatchPublication.Configuration.backend config p session h) q s = .ok strict t)
    (ordinaryRun : validateM serialBackend q o = .ok serial u) :
    ValidationVerdict (validateBatchM (config.backend p session h) q) (validateM serialBackend q)
      s o t u strict serial := by
  refine ⟨audited,ordinaryRun,?_⟩
  apply validator_comparison shared _ start audited ordinaryRun
  intro c w s' o' strictEntry ordinaryEntry
  dsimp only
  intro a b t' u' pastAt left right
  have paired := frame c w s' o' t' u' a b pastAt left (normal ▸ right)
  have laws := primitives c w s' o' strictEntry ordinaryEntry a b t' u' pastAt left (normal ▸ right)
  rw [← batch_backend] at left
  rw [normal] at right
  refine ⟨?_,paired⟩
  rw [backend_build]
  cases mode with
  | native =>
    apply native_collectors (o := o') (u := u') (log := log) configured off nativeSapling left _ laws
    simpa only [backend_session, OrdinaryMode.collect, Parallel.Plan.ofPrepared] using right
  | localPallas observe =>
    apply local_collectors (o := o') (u := u') (log := log) (observer := observe) configured off nativeSapling left _ laws
    simpa only [backend_session, OrdinaryMode.collect, Parallel.Plan.ofPrepared] using right

end Zcash.Runtime.NU8StrictVerdicts
