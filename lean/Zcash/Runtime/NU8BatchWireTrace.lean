module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8LocalAction
import Zcash.Runtime.NU8LocalSaplingProofs
public import Zcash.Runtime.NU8BatchWire
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
import Zcash.Primitives.EthLib.Base.Proofs.MapM

public section

namespace Zcash.Runtime.NU8BatchWire

open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Parallel.SpendBatch

abbrev World := ST.Internal.Void IO.RealWorld

/-- Authorization failure classification of the wire decoder/transport. -/
def wireFailure : String → Failure := wireError

/-- The actual ordered request planner used by the batch wire. -/
def requestsFor (p : Parallel.Plan) (limits : Limits) (localSapling : Bool := false) :
    Except String (List (Request p)) :=
  p.shielded.zipIdx.mapM (request p limits localSapling)

/-- The exact reached group call, including an owner refusal or a successful
call preceding a later wire failure. This does not interpret the mutex. -/
structure OwnerCall (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) where
  group : Batch.Group p
  atWorld : World
  afterWorld : World
  result : Except Failure (Sum (List Authorization.Shielded.Receipt) (Positive group))
  returned : NU8BatchOwner.run h live group atWorld = .ok result afterWorld

def ownerReply (e : Batch.Residual) {g : Batch.Group p} :
    Sum (List Authorization.Shielded.Receipt) (Positive g) → Batch.Reply p
  | .inl receipts => .individual (.mk e.derived (e.proof :: receipts ++ [e.binding])) true
  | .inr cert => .aggregate g e cert

/-- A completed visit is reconstructed from its reached checks, including
those which stop the loop; a refused residual does not require a fictitious
owner call. In particular the selected comparison precedes the negative bit. -/
inductive Visit (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (full residual : ExtraCheck) (r : Request p) (packet : Json) :
    World → World → Except Failure (Batch.Reply p) → List (OwnerCall h live) → Prop
  | fullDecode (slot : r.group = none) (decoded : decodeEvidence packet = .error e) :
      Visit h live full residual r packet s s (.error (wireFailure e)) []
  | fullCheck (slot : r.group = none) (decoded : decodeEvidence packet = .ok e)
      (reached : full r.position r.job e s = .ok decision t) :
      Visit h live full residual r packet s t
        (decision.bind fun _ => checkedReply r (.individual e false)) []
  | residualDecode (slot : r.group = some g) (decoded : decodeResidual packet = .error e) :
      Visit h live full residual r packet s s (.error (wireFailure e)) []
  | residualCards (slot : r.group = some g) (decoded : decodeResidual packet = .ok e)
      (cards : ¬ ∃ x y, e.receipts = [x,y]) :
      Visit h live full residual r packet s s (.error (.provider "residual cardinality")) []
  | residualForeign (slot : r.group = some g) (decoded : decodeResidual packet = .ok e)
      (cards : e.receipts = [proof,binding])
      (associated : (Batch.Residual.mk e.derived proof binding).associated g = false) :
      Visit h live full residual r packet s s (.error (mixedError .association)) []
  | residualCheck (slot : r.group = some g) (decoded : decodeResidual packet = .ok e)
      (cards : e.receipts = [proof,binding])
      (associated : (Batch.Residual.mk e.derived proof binding).associated g = true)
      (reached : residual r.position r.job e s = .ok (.error f) t) :
      Visit h live full residual r packet s t (.error f) []
  | residualNegative (slot : r.group = some g) (decoded : decodeResidual packet = .ok e)
      (cards : e.receipts = [proof,binding])
      (associated : (Batch.Residual.mk e.derived proof binding).associated g = true)
      (reached : residual r.position r.job e s = .ok (.ok ()) t)
      (negative : (Batch.Residual.mk e.derived proof binding).accepted = false) :
      Visit h live full residual r packet s t (.error (mixedError .invalid)) []
  | owner (call : OwnerCall h live) (slot : r.group = some call.group)
      (decoded : decodeResidual packet = .ok e) (cards : e.receipts = [proof,binding])
      (associated : (Batch.Residual.mk e.derived proof binding).associated call.group = true)
      (reached : residual r.position r.job e s = .ok (.ok ()) call.atWorld)
      (accepted : (Batch.Residual.mk e.derived proof binding).accepted = true) :
      Visit h live full residual r packet s call.afterWorld
        (call.result.bind fun answer => checkedReply r (ownerReply ⟨e.derived,proof,binding⟩ answer)) [call]

inductive Visits (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) (full residual : ExtraCheck) :
    List (Request p × Json) → World → World → Except Failure (List (Batch.Reply p)) →
      List (OwnerCall h live) → Prop
  | nil : Visits h live full residual [] s s (.ok []) []
  | stop (head : Visit h live full residual r packet s t (.error e) calls) :
      Visits h live full residual ((r,packet) :: rest) s t (.error e) calls
  | next (head : Visit h live full residual r packet s t (.ok answer) first)
      (tail : Visits h live full residual rest t u out later) :
      Visits h live full residual ((r,packet) :: rest) s u (out.map (answer :: ·)) (first ++ later)

/-- Run the single native exchange of the local-only route, retaining
cumulative output debits and the trace rows written before interpretation. -/
def receiveNative := @receive

/-- A visit may check a local occurrence without sending a native packet,
or may send exactly one native packet and then visit its framed response. -/
inductive IncrementalVisit (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json))
    (full residual : ExtraCheck) (gate : NU8LocalSapling.Gate) (r : Request p) :
    Nat → Array Json → World → Nat → Array Json → World →
      Except Failure (Batch.Reply p) → List (OwnerCall h live) → Prop
  | localRow {log : Array Json} (slot : r.packet = none) (reached : gate r.position r.job s = .ok decision t) :
      IncrementalVisit h live limits native trace full residual gate r used log s used log t
        (decision.bind fun e => checkedReply r (.individual e false)) []
  | failed {log : Array Json} (slot : r.packet = some q)
      (received : receiveNative limits native trace q used log s = .ok (.error f) t) :
      IncrementalVisit h live limits native trace full residual gate r used log s used log t (.error f) []
  | nativeRow {log : Array Json} (slot : r.packet = some q)
      (received : receiveNative limits native trace q used log s = .ok (.ok (packet,used',log')) t)
      (visited : Visit h live full residual r packet t u out calls) :
      IncrementalVisit h live limits native trace full residual gate r used log s used' log' u out calls

inductive IncrementalVisits (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json))
    (full residual : ExtraCheck) (gate : NU8LocalSapling.Gate) :
    List (Request p) → Nat → Array Json → World → World →
      Except Failure (List (Batch.Reply p)) → List (OwnerCall h live) → Prop
  | nil {log : Array Json} :
      IncrementalVisits h live limits native trace full residual gate [] used log s s (.ok []) []
  | stop {log : Array Json} (head : IncrementalVisit h live limits native trace full residual gate r used log s used' log' t
      (.error f) calls) :
      IncrementalVisits h live limits native trace full residual gate (r :: rs) used log s t (.error f) calls
  | next {log : Array Json} (head : IncrementalVisit h live limits native trace full residual gate r used log s used' log' t
      (.ok row) first) (tail : IncrementalVisits h live limits native trace full residual gate rs used' log' t u out later) :
      IncrementalVisits h live limits native trace full residual gate (r :: rs) used log s u
        (out.map (row :: ·)) (first ++ later)

/-- Exact primitive boundaries from the live collector. A framing failure has
no visited packets. A row failure retains all earlier reached group calls. -/
inductive RunTrace (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json)) (full residual : ExtraCheck) :
    Option NU8LocalSapling.Gate → World → World → Except Failure (List (Batch.Reply p)) →
      List (OwnerCall h live) → Prop
  | requests (failed : requestsFor p limits gate.isSome = .error e) :
      RunTrace h live limits native trace full residual gate s s (.error (wireFailure "unsupported")) []
  | exchange (built : requestsFor p limits = .ok reqs)
      (failed : collectWithTrace limits native (reqs.filterMap (·.packet)) trace s = .ok (.error e) t) :
      RunTrace h live limits native trace full residual none s t (.error (wireFailure e)) []
  | rows (built : requestsFor p limits = .ok reqs)
      (received : collectWithTrace limits native (reqs.filterMap (·.packet)) trace s = .ok (.ok packets) t)
      (visited : Visits h live full residual (reqs.zip packets) t u out calls) :
      RunTrace h live limits native trace full residual none s u out calls
  | admission (built : requestsFor p limits true = .ok reqs)
      (refused : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = false) :
      RunTrace h live limits native trace full residual (some gate) s s (.error (wireFailure "limit")) []
  | incremental (built : requestsFor p limits true = .ok reqs)
      (admitted : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = true)
      (visited : IncrementalVisits h live limits native trace full residual gate reqs 0 #[] s t out calls) :
      RunTrace h live limits native trace full residual (some gate) s t out calls

private theorem visit_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t out}
    (ran : visit h live full residual r packet s = .ok out t) :
    ∃ calls, Visit h live full residual r packet s t out calls := by
  unfold visit at ran
  cases slot : r.group with
  | none =>
    simp only [slot] at ran
    cases decoded : decodeEvidence packet with
    | error e =>
      simp only [decoded] at ran
      cases ran
      exact ⟨[],.fullDecode slot decoded⟩
    | ok e =>
      simp only [decoded] at ran
      obtain ⟨decision,w,reached,done⟩ := returned_bind ran
      cases done
      exact ⟨[],.fullCheck slot decoded reached⟩
  | some g =>
    simp only [slot] at ran
    cases decoded : decodeResidual packet with
    | error e =>
      simp only [decoded] at ran
      cases ran
      exact ⟨[],.residualDecode slot decoded⟩
    | ok e =>
      simp only [decoded] at ran
      match cards : e.receipts with
      | [proof,binding] =>
        simp only [cards] at ran
        let observed : Batch.Residual := ⟨e.derived,proof,binding⟩
        cases associated : observed.associated g with
        | false =>
          simp only [observed,associated,Bool.false_eq_true,↓reduceIte] at ran
          cases ran
          exact ⟨[],.residualForeign slot decoded cards associated⟩
        | true =>
          simp only [observed,associated,↓reduceIte] at ran
          obtain ⟨decision,w,reached,ran⟩ := returned_bind ran
          cases decision with
          | error f =>
            cases ran
            exact ⟨[],.residualCheck slot decoded cards associated reached⟩
          | ok u₁ =>
            cases u₁
            cases accepted : observed.accepted with
            | false =>
              simp only [observed,accepted,Bool.false_eq_true,↓reduceIte] at ran
              cases ran
              exact ⟨[],.residualNegative slot decoded cards associated reached accepted⟩
            | true =>
              simp only [observed,accepted,↓reduceIte] at ran
              obtain ⟨owned,x,calling,done⟩ := returned_bind ran
              let call : OwnerCall h live := ⟨g,w,x,owned,calling⟩
              cases done
              exact ⟨[call],.owner call slot decoded cards associated reached accepted⟩
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp only [cards] at ran
        cases ran
        exact ⟨[],.residualCards slot decoded (by simp [cards])⟩

private theorem request_shape {p : Parallel.Plan} {lim localMode j i r}
    (ran : request p lim localMode (j,i) = .ok r) :
    (r.job,r.position) = (j,i) ∧
      (if localMode && j.pool == .sapling then r.packet = none ∧ r.group = none
       else r.packet.isSome = true ∧ r.group = (select p i).filter Batch.eligible) := by
  unfold request at ran
  by_cases isLocal : (localMode && j.pool == .sapling) = true
  · simp only [isLocal,↓reduceIte,pure,Except.pure,Except.ok.injEq] at ran
    subst r
    simp only [isLocal,↓reduceIte,eq_self,and_self]
  · simp only [isLocal,Bool.false_eq_true,↓reduceIte] at ran
    cases h : NU8RedJubjub.request p.owner.session p.mixed lim i j with
    | error e => simp [h,bind,Except.bind] at ran
    | ok packet =>
      simp only [h,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ran
      subst r
      simp only [isLocal,Bool.false_eq_true,↓reduceIte,Option.isSome_some,eq_self,and_self]

/-- Request `i` is the frozen `i`th job, including for repeated bytes. -/
theorem requests_ordered {p : Parallel.Plan} {limits localMode reqs}
    (built : requestsFor p limits localMode = .ok reqs) :
    reqs.map (fun r => (r.job,r.position)) = p.shielded.zipIdx := by
  unfold requestsFor at built
  generalize p.shielded.zipIdx = jobs at built ⊢
  induction jobs generalizing reqs with
  | nil => cases built; rfl
  | cons ji jobs ih =>
    obtain ⟨r,rs,head,tail,rfl⟩ := EthLib.Base.mapM_cons_ok.mp built
    obtain ⟨j,i⟩ := ji
    simp only [List.map_cons,(request_shape head).1,ih tail]

private theorem selected_position {p : Parallel.Plan} {i g} (chosen : select p i = some g) :
    g.position = i := by
  unfold select at chosen
  repeat' first | split at chosen | contradiction
  cases chosen
  rfl

theorem requests_group {p : Parallel.Plan} {limits localMode reqs r g}
    (built : requestsFor p limits localMode = .ok reqs) (member : r ∈ reqs) (slot : r.group = some g) :
    r.job = .modern g.modern := by
  unfold requestsFor at built
  obtain ⟨i,hi,atRow⟩ := List.getElem_of_mem member
  have bound : i < p.shielded.zipIdx.length := EthLib.Base.mapM_ok_length built ▸ hi
  have atJob := EthLib.Base.mapM_ok_getElem built i bound
  rw [atRow] at atJob
  have indexed : p.shielded.zipIdx[i] = (p.shielded[i]'(by simpa using bound),i) := by simp
  change request p limits localMode (p.shielded.zipIdx[i]) = .ok r at atJob
  rw [indexed] at atJob
  have shape := request_shape atJob
  simp only [Prod.mk.injEq] at shape
  have filtered : r.group = (select p i).filter Batch.eligible := by
    split at shape
    · have impossible := shape.2.2.symm.trans slot
      cases impossible
    · exact shape.2.2
  have found := Option.filter_eq_some_iff.mp (filtered.symm.trans slot)
  have position := selected_position found.1
  have physical := Batch.group_at g
  rw [position, List.getElem?_eq_getElem (by simpa using bound)] at physical
  exact shape.1.1.trans (Option.some.inj physical)

private theorem frames_length {limitsJobs : List Json} {response : Packet} {packets}
    (ran : (frames limitsJobs response).result = .ok packets) : packets.length = limitsJobs.length := by
  cases response with
  | error => cases ran
  | ok text =>
    unfold frames at ran
    dsimp only at ran
    split at ran
    · rename_i empty
      cases ran
      simp [List.isEmpty_iff.mp empty]
    · split at ran
      · cases ran
      · rename_i size
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at size
        rw [EthLib.Base.bind_ok_iff] at ran
        obtain ⟨_,_,endOf⟩ := ran
        cases endOf
        simp [size.2]

/-- Framing does not permit the subsequent `zip` to silently drop a request. -/
theorem packets_length {limits native jobs trace s t packets}
    (ran : collectWithTrace limits native jobs trace s = .ok (.ok packets) t) :
    packets.length = jobs.length := by
  unfold collectWithTrace at ran
  obtain ⟨response,_,_,ran⟩ := returned_bind ran
  dsimp only at ran
  split at ran
  · exact frames_length (EST.Out.ok.inj ran).1
  · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
    exact frames_length (EST.Out.ok.inj ran).1

theorem requests_slot {p : Parallel.Plan} {limits localMode reqs r}
    (built : requestsFor p limits localMode = .ok reqs) (member : r ∈ reqs) :
    if localMode && r.job.pool == .sapling then r.packet = none ∧ r.group = none
    else r.packet.isSome = true := by
  unfold requestsFor at built
  generalize p.shielded.zipIdx = jobs at built
  induction jobs generalizing reqs with
  | nil => cases built; cases member
  | cons ji jobs ih =>
    obtain ⟨first,rest,head,tail,rfl⟩ := EthLib.Base.mapM_cons_ok.mp built
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨shape,slot⟩ := request_shape head
      rw [(Prod.mk.inj shape).1]
      by_cases localRow : (localMode && ji.1.pool == .sapling) = true
      · simpa only [localRow,↓reduceIte] using slot
      · simp only [localRow] at slot ⊢
        exact slot.1
    · exact ih later tail

theorem native_requests_length {p : Parallel.Plan} {limits reqs}
    (built : requestsFor p limits = .ok reqs) :
    (reqs.filterMap (·.packet)).length = reqs.length := by
  have sent : ∀ r ∈ reqs, (r : Request p).packet.isSome = true := fun r mem => requests_slot built mem
  clear built
  induction reqs with
  | nil => rfl
  | cons r rs ih =>
    have packet := sent r (List.mem_cons_self ..)
    cases has : r.packet with
    | none => simp only [has,Option.isSome_none,Bool.false_eq_true] at packet
    | some q =>
      simp only [List.filterMap_cons,has,List.length_cons,Nat.succ.injEq]
      exact ih fun r mem => sent r (List.mem_cons_of_mem _ mem)

private theorem bulk_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual reqs packets s t result acc}
    (lengths : reqs.length = packets.length) (sent : ∀ r ∈ reqs, (r : Request p).packet.isSome = true)
    (ran : bulk h live full residual acc reqs packets s = .ok result t) :
    ∃ calls out, Visits h live full residual (reqs.zip packets) s t out calls ∧
      result = out.map (acc.toList ++ ·) := by
  induction reqs generalizing acc packets s result with
  | nil =>
    simp only [bulk] at ran
    cases ran
    exact ⟨[],.ok [],.nil,by simp [Except.map]⟩
  | cons r rs ih =>
    cases packets with
    | nil => simp at lengths
    | cons packet packets =>
      have pkt := sent r (List.mem_cons_self ..)
      cases present : r.packet with
      | none => simp only [present,Option.isSome_none,Bool.false_eq_true] at pkt
      | some q =>
        simp only [bulk,present] at ran
        obtain ⟨answer,v,visited,tail⟩ := returned_bind ran
        obtain ⟨calls,visited⟩ := visit_returned visited
        cases answer with
        | error f =>
          cases tail
          exact ⟨calls,.error f,.stop visited,rfl⟩
        | ok row =>
          obtain ⟨later,out,more,eq⟩ := ih (Nat.succ.inj lengths)
            (fun r mem => sent r (List.mem_cons_of_mem _ mem)) tail
          refine ⟨calls ++ later,out.map (row :: ·),.next visited more,?_⟩
          cases out <;> simpa [Except.map,Array.toList_push,List.append_assoc] using eq

private theorem incremental_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate reqs used log s t result acc}
    (ran : incremental h live limits native trace full residual (localVisit gate) reqs used log acc s = .ok result t) :
    ∃ calls out, IncrementalVisits h live limits native trace full residual gate reqs used log s t out calls ∧
      result = out.map (acc.toList ++ ·) := by
  induction reqs generalizing used log acc s result with
  | nil =>
    simp only [incremental] at ran
    cases ran
    exact ⟨[],.ok [],.nil,by simp [Except.map]⟩
  | cons r rs ih =>
    simp only [incremental] at ran
    have finish {answer v used' log' calls}
        (seen : IncrementalVisit h live limits native trace full residual gate r used log s used' log' v
          answer calls) (tail : (match (generalizing := false) answer with
            | .error f => pure (.error f)
            | .ok row => incremental h live limits native trace full residual (localVisit gate) rs used' log' (acc.push row) :
            IO (Except Failure (List (Batch.Reply p)))) v = .ok result t) :
        ∃ calls out, IncrementalVisits h live limits native trace full residual gate (r :: rs) used log s t out calls ∧
          result = out.map (acc.toList ++ ·) := by
      cases answer with
      | error f =>
        cases tail
        exact ⟨calls,.error f,.stop seen,rfl⟩
      | ok row =>
        obtain ⟨later,out,more,eq⟩ := ih tail
        refine ⟨calls ++ later,out.map (row :: ·),.next seen more,?_⟩
        cases out <;> simpa [Except.map,Array.toList_push,List.append_assoc] using eq
    cases slot : r.packet with
    | none =>
      simp only [slot] at ran
      obtain ⟨answer,v,checked,tail⟩ := returned_bind ran
      unfold localVisit at checked
      obtain ⟨decision,w,reached,checked⟩ := returned_bind checked
      cases checked
      exact finish (answer := _) (v := v) (.localRow slot reached) tail
    | some q =>
      simp only [slot] at ran
      obtain ⟨received,v,read,tail⟩ := returned_bind ran
      cases received with
      | error f =>
        cases tail
        exact ⟨[],.error f,.stop (.failed slot read),rfl⟩
      | ok payload =>
        obtain ⟨packet,used',log'⟩ := payload
        obtain ⟨answer,w,visited,tail⟩ := returned_bind tail
        obtain ⟨calls,seen⟩ := visit_returned visited
        exact finish (answer := answer) (v := w) (.nativeRow slot read seen) tail

/-- All typed returns, including a late local refusal or failure after a
charged Action row, retain the exact sequence of earlier owner calls. -/
theorem wire_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate s t result}
    (ran : run h live limits native trace full residual gate s = .ok result t) :
    ∃ calls, RunTrace h live limits native trace full residual gate s t result calls := by
  unfold run at ran
  cases built : requestsFor p limits gate.isSome with
  | error e =>
    change p.shielded.zipIdx.mapM (request p limits gate.isSome) = _ at built
    simp only [built] at ran
    cases ran
    exact ⟨[],.requests built⟩
  | ok reqs =>
    have h := built
    change p.shielded.zipIdx.mapM (request p limits gate.isSome) = _ at h
    simp only [h] at ran
    cases gate with
    | none =>
      obtain ⟨received,u,exchange,ran⟩ := returned_bind ran
      cases received with
      | error e =>
        cases ran
        exact ⟨[],.exchange built exchange⟩
      | ok packets =>
        have length := (native_requests_length built).symm.trans (packets_length exchange).symm
        obtain ⟨calls,out,visits,same⟩ := bulk_returned length (fun r mem => requests_slot built mem) ran
        have eq : result = out := by cases out <;> simpa [Except.map] using same
        exact ⟨calls,eq.symm ▸ RunTrace.rows built exchange visits⟩
    | some gate =>
      cases admissible : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) with
      | false =>
        simp only [admissible,Bool.false_eq_true,↓reduceIte] at ran
        cases ran
        exact ⟨[],.admission built admissible⟩
      | true =>
        simp only [admissible,↓reduceIte] at ran
        obtain ⟨calls,out,visits,same⟩ := incremental_returned ran
        have eq : result = out := by cases out <;> simpa [Except.map] using same
        exact ⟨calls,eq.symm ▸ RunTrace.incremental built admissible visits⟩

private theorem checkedReply_value {p : Parallel.Plan} {r : Request p} {row actual}
    (ok : checkedReply r row = .ok actual) : row = actual := by
  unfold checkedReply at ok
  cases h : Batch.check r.position r.job row
  · simp only [h,Except.mapError,Except.map] at ok
    cases ok
  · exact Except.ok.inj (by simpa only [h,Except.mapError,Except.map] using ok)

private theorem Visit.aggregate_owner {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t calls} {g : Batch.Group p} {e : Batch.Residual} {cert : Positive g}
    (v : Visit h live full residual r packet s t (.ok (.aggregate g e cert)) calls) :
    Returned (NU8BatchOwner.run h live g) (.ok (.inr cert)) := by
  generalize he : (Except.ok (.aggregate g e cert) : Except Failure (Batch.Reply p)) = answer at v
  cases v
  case fullCheck =>
    rename_i e₀ decision slot decoded reached
    cases hd : decision with
    | error f => simp [hd,Except.bind] at he
    | ok u =>
      have impossible := checkedReply_value (by simpa only [hd,Except.bind] using he.symm)
      cases impossible
  case owner =>
    rename_i e₀ proof binding call slot decoded cards associated reached accepted
    cases hc : call.result with
    | error f => simp [hc,Except.bind] at he
    | ok a =>
      cases a with
      | inl rs =>
        have impossible := checkedReply_value (by simpa only [hc,Except.bind,ownerReply] using he.symm)
        cases impossible
      | inr positive =>
        have exactRow := checkedReply_value (by simpa only [hc,Except.bind] using he.symm)
        simp only [ownerReply] at exactRow
        cases exactRow
        exact ⟨call.atWorld,call.afterWorld,hc ▸ call.returned⟩
  all_goals cases he

private def OwnerReplies (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) :
    Except Failure (List (Batch.Reply p)) → Prop
  | .error _ => True
  | .ok rows => ∀ (g : Batch.Group p) (e : Batch.Residual) (cert : Positive g),
      .aggregate g e cert ∈ rows → Returned (NU8BatchOwner.run h live g) (.ok (.inr cert))

private theorem OwnerReplies.prepend {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {out : Except Failure (List (Batch.Reply p))} {row}
    (tail : OwnerReplies h live out)
    (head : ∀ (g : Batch.Group p) (e : Batch.Residual) (cert : Positive g),
      row = .aggregate g e cert → Returned (NU8BatchOwner.run h live g) (.ok (.inr cert))) :
    OwnerReplies h live (out.map (row :: ·)) := by
  cases out with
  | error => trivial
  | ok rows =>
    intro g e cert seen
    rcases List.mem_cons.mp seen with here | later
    · exact head g e cert here.symm
    · exact tail g e cert later

private theorem Visits.owner_replies {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual steps s t out calls}
    (v : Visits h live full residual steps s t out calls) : OwnerReplies h live out := by
  induction v with
  | nil => intro _ _ _ seen; cases seen
  | stop => trivial
  | next head _ ih => exact ih.prepend fun _ _ _ eq => (eq ▸ head).aggregate_owner

private theorem IncrementalVisit.aggregate_owner {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate r used log s used' log' t calls}
    {g : Batch.Group p} {e : Batch.Residual} {cert : Positive g}
    (v : IncrementalVisit h live limits native trace full residual gate r used log s used' log' t
      (.ok (.aggregate g e cert)) calls) : Returned (NU8BatchOwner.run h live g) (.ok (.inr cert)) := by
  generalize he : (Except.ok (.aggregate g e cert) : Except Failure (Batch.Reply p)) = out at v
  cases v with
  | failed => cases he
  | nativeRow _ _ head => exact Visit.aggregate_owner (he.symm ▸ head)
  | localRow slot reached =>
    rename_i decision
    cases hd : decision with
    | error f => simp [hd,Except.bind] at he
    | ok e =>
      have impossible := checkedReply_value (by simpa only [hd,Except.bind] using he.symm)
      cases impossible

private theorem IncrementalVisits.owner_replies {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate reqs used log s t out calls}
    (v : IncrementalVisits h live limits native trace full residual gate reqs used log s t out calls) :
    OwnerReplies h live out := by
  induction v with
  | nil => intro _ _ _ seen; cases seen
  | stop => trivial
  | next head _ ih => exact ih.prepend fun _ _ _ eq => (eq ▸ head).aggregate_owner

/-- A published aggregate row was returned by this invocation's actual
owner token, whether native framing was bulk or interleaved with Sapling. -/
theorem RunTrace.owner_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate s t rows calls}
    (run : RunTrace h live limits native trace full residual gate s t (.ok rows) calls)
    {g : Batch.Group p} {e : Batch.Residual} {cert : Positive g}
    (seen : .aggregate g e cert ∈ rows) : Returned (NU8BatchOwner.run h live g) (.ok (.inr cert)) := by
  cases run with
  | rows _ _ v => exact v.owner_replies g e cert seen
  | incremental _ _ v => exact v.owner_replies g e cert seen

private theorem decoder_noAction {packet : Json} {e : MixedShielded.Evidence}
    (ok : decodeEvidence packet = .ok e) : e.action? = none := by
  unfold decodeEvidence at ok
  split at ok
  · unfold decodeFailure at ok
    obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    cases ok
  · obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    unfold decodeCalls at ok
    repeat' obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    cases ok
    rfl

/-- Native packet decoding has no local Action provenance to associate with
    any session. -/
theorem decoded_actionSessions {packets : List Json} {es : List MixedShielded.Evidence} (session : Nat)
    (decoded : packets.mapM decodeEvidence = .ok es) : MixedShielded.ActionSessions session es := by
  intro e found a hit
  obtain ⟨i,bound,rfl⟩ := List.getElem_of_mem found
  have within : i < packets.length := EthLib.Base.mapM_ok_length decoded ▸ bound
  rw [decoder_noAction (EthLib.Base.mapM_ok_getElem decoded i within)] at hit
  cases hit

private theorem Visit.noAction {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t calls row}
    (v : Visit h live full residual r packet s t (.ok row) calls) : row.action? = none := by
  generalize he : (Except.ok row : Except Failure (Batch.Reply p)) = answer at v
  cases v
  case fullCheck =>
    rename_i e decision slot decoded reached
    cases hd : decision with
    | error f => simp [hd,Except.bind] at he
    | ok u =>
      have same := checkedReply_value (by simpa only [hd,Except.bind] using he.symm)
      cases same
      exact decoder_noAction decoded
  case owner =>
    rename_i e proof binding call slot decoded cards associated reached accepted
    cases hc : call.result with
    | error f => simp [hc,Except.bind] at he
    | ok output =>
      cases output with
      | inl rs =>
        have same := checkedReply_value (by simpa only [hc,Except.bind,ownerReply] using he.symm)
        cases same
        rfl
      | inr positive =>
        have same := checkedReply_value (by simpa only [hc,Except.bind,ownerReply] using he.symm)
        cases same
        rfl
  all_goals cases he

private theorem Visit.not_localAggregate {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t calls} {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (v : Visit h live full residual r packet s t (.ok (.localAggregate g a cert)) calls) : False := by
  have observed := v.noAction
  cases observed

private theorem IncrementalVisit.not_localAggregate {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate r used log s used' log' t calls}
    {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (v : IncrementalVisit h live limits native trace full residual gate r used log s used' log' t
      (.ok (.localAggregate g a cert)) calls) : False := by
  generalize he : (Except.ok (.localAggregate g a cert) : Except Failure (Batch.Reply p)) = out at v
  cases v with
  | failed => cases he
  | nativeRow _ _ head => exact Visit.not_localAggregate (he.symm ▸ head)
  | localRow slot reached =>
    rename_i decision
    cases hd : decision with
    | error f => simp [hd,Except.bind] at he
    | ok e =>
      have impossible := checkedReply_value (by simpa only [hd,Except.bind] using he.symm)
      cases impossible

private def Lacks (row : Batch.Reply p) : Except Failure (List (Batch.Reply p)) → Prop
  | .error _ => True
  | .ok rows => row ∉ rows

private theorem Lacks.prepend {row head : Batch.Reply p} {out : Except Failure (List (Batch.Reply p))}
    (tail : Lacks row out) (different : row ≠ head) : Lacks row (out.map (head :: ·)) := by
  cases out with
  | error => trivial
  | ok rows => exact fun found => (List.mem_cons.mp found).elim different tail

private theorem Visits.lacks_localAggregate {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual steps s t out calls} {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (v : Visits h live full residual steps s t out calls) : Lacks (.localAggregate g a cert) out := by
  induction v with
  | nil => simp [Lacks]
  | stop => trivial
  | next head _ ih => exact ih.prepend fun same => (same.symm ▸ head).not_localAggregate

private theorem IncrementalVisits.lacks_localAggregate {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate reqs used log s t out calls}
    {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (v : IncrementalVisits h live limits native trace full residual gate reqs used log s t out calls) :
    Lacks (.localAggregate g a cert) out := by
  induction v with
  | nil => simp [Lacks]
  | stop => trivial
  | next head _ ih => exact ih.prepend fun same => (same.symm ▸ head).not_localAggregate

/-- The native residual route never supplies locally checked proof or Binding
evidence for a positive aggregate. -/
theorem RunTrace.no_localAggregate {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate s t rows calls}
    (run : RunTrace h live limits native trace full residual gate s t (.ok rows) calls)
    {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g} :
    .localAggregate g a cert ∉ rows := by
  cases run with
  | rows _ _ v => exact v.lacks_localAggregate
  | incremental _ _ v => exact v.lacks_localAggregate

private theorem IncrementalVisit.local_evidence {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate r used log s used' log' t calls row}
    (visit : IncrementalVisit h live limits native trace full residual gate r used log s used' log' t (.ok row) calls)
    (withoutPacket : r.packet = none) :
    ∃ e, row = .individual e false ∧ gate r.position r.job s = .ok (.ok e) t := by
  generalize he : (Except.ok row : Except Failure (Batch.Reply p)) = answer at visit
  cases visit with
  | failed slot => rw [withoutPacket] at slot; cases slot
  | nativeRow slot => rw [withoutPacket] at slot; cases slot
  | localRow slot reached =>
    rename_i decision
    cases decision with
    | error f => cases he
    | ok e => exact ⟨e,(checkedReply_value he.symm).symm,reached⟩

private theorem IncrementalVisits.local_at {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate reqs used log s t out calls}
    (v : IncrementalVisits h live limits native trace full residual gate reqs used log s t out calls) :
    ∀ (rows : List (Batch.Reply p)), out = .ok rows →
      ∀ {i : Nat} {r : Request p}, reqs[i]? = some r → r.packet = none →
      ∃ e, rows[i]? = some (.individual e false) ∧ Returned (gate r.position r.job) (.ok e) := by
  induction v with
  | nil => intro _ _ _ _ absent; cases absent
  | stop => intro _ no; cases no
  | next head tail ih =>
    rename_i row first rs u out later log
    intro rows ok i r found noPacket
    cases out with
    | error => cases ok
    | ok rest =>
      cases ok
      cases i with
      | zero =>
        cases Option.some.inj found
        obtain ⟨e,eq,got⟩ := head.local_evidence noPacket
        exact ⟨e,congrArg some eq,_,_,got⟩
      | succ i => exact ih rest rfl found noPacket

/-- Every originally scheduled Sapling job on a successful local-only route
ran the selected gate, without making a native authorization call for that
job. Its result occupies that same position in the successful wire output. -/
theorem RunTrace.local_at {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual gate s t rows calls}
    (run : RunTrace h live limits native trace full residual (some gate) s t (.ok rows) calls)
    {i j} (jobAt : p.shielded[i]? = some j) (sapling : j.pool = .sapling) :
    ∃ e, rows[i]? = some (.individual e false) ∧ Returned (gate i j) (.ok e) := by
  cases run with
  | incremental built admitted reached =>
    rename_i reqs
    have order := congrArg (·[i]?) (requests_ordered built)
    simp only [List.getElem?_map,List.getElem?_zipIdx,jobAt,Nat.zero_add,Option.map_some] at order
    cases reqAt : reqs[i]? with
    | none => simp only [reqAt,Option.map_none] at order; cases order
    | some r =>
      simp only [reqAt,Option.map_some,Option.some.injEq,Prod.mk.injEq] at order
      have slot := requests_slot built (List.mem_of_getElem? reqAt)
      simp only [order.1,sapling,beq_self_eq_true,Bool.and_true,↓reduceIte] at slot
      obtain ⟨e,reply,run⟩ := reached.local_at _ rfl reqAt slot.1
      exact ⟨e,reply,by simpa only [order.1,order.2] using run⟩

/-- The locally owned call returns checked SpendAuth data, even when the
following proof or Binding check rejects and the wire returns no row. -/
structure CheckedOwnerCall (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) where
  group : Batch.Group p
  atWorld : World
  afterWorld : World
  result : Except Failure (NU8BatchOwner.CheckedSpends group)
  returned : NU8BatchOwner.runChecked h live group atWorld = .ok result afterWorld

abbrev ReachedOwnerCall (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) :=
  OwnerCall h live ⊕ CheckedOwnerCall h live

def localJoined (r : Request p) (g : Batch.Group p) (a : LocalActionCheck.Residual)
    (owned : NU8BatchOwner.CheckedSpends g) : Except Failure (Batch.Reply p) :=
  localOwnerReplyAt r g a owned

def localDisposition (owned : NU8BatchOwner.CheckedSpends g) : NU8LocalAction.SpendAuth :=
  match owned with | .inl _ => .audit | .inr _ => .conditional

/-- Only the checks and diagnostic operations entered after the actual owner
return. In particular a proof refusal retains the returned positive. -/
inductive LocalOwnerTail (p : Parallel.Plan) (check : LocalActionCheck.Checker)
    (observe : NU8LocalAction.Observer) (r : Request p) (g : Batch.Group p) :
    Except Failure (NU8BatchOwner.CheckedSpends g) → World → World → Except Failure (Batch.Reply p) → Prop
  | ownerRefused
      (logged : NU8LocalAction.ownerRefused observe r.position r.job s = .ok () t) :
      LocalOwnerTail p check observe r g (.error f) s t (.error f)
  | rejected
      (checked : NU8LocalAction.checkResidual check p.owner.session p.mixed observe r.position r.job s =
        .ok (.error f) t) :
      LocalOwnerTail p check observe r g (.ok owned) s t (.error f)
  | joinRefused
      (checked : NU8LocalAction.checkResidual check p.owner.session p.mixed observe r.position r.job s =
        .ok (.ok a) mid)
      (joined : localJoined r g a owned = .error f)
      (logged : NU8LocalAction.ownerRefused observe r.position r.job mid = .ok () t) :
      LocalOwnerTail p check observe r g (.ok owned) s t (.error f)
  | accepted
      (checked : NU8LocalAction.checkResidual check p.owner.session p.mixed observe r.position r.job s =
        .ok (.ok a) mid)
      (joined : localJoined r g a owned = .ok row)
      (logged : NU8LocalAction.accept observe r.position r.job (localDisposition owned) a mid = .ok () t) :
      LocalOwnerTail p check observe r g (.ok owned) s t (.ok row)

inductive LocalRowTrace (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (check : LocalActionCheck.Checker) (observe : NU8LocalAction.Observer)
    (sapling : Option NU8LocalSapling.Gate) (r : Request p) :
    World → World → Except Failure (Batch.Reply p) → List (ReachedOwnerCall h live) → Prop
  | individual (covered : LocalActionCheck.covers r.job = true) (slot : r.group = none)
      (checked : NU8LocalAction.check check p.owner.session p.mixed observe r.position r.job s = .ok result t) :
      LocalRowTrace h live check observe sapling r s t
        (result.bind fun a => checkedReply r (.individual a false)) []
  | owned (call : CheckedOwnerCall h live) (covered : LocalActionCheck.covers r.job = true)
      (slot : r.group = some call.group)
      (tail : LocalOwnerTail p check observe r call.group call.result call.afterWorld t out) :
      LocalRowTrace h live check observe sapling r call.atWorld t out [.inr call]
  | sapling (uncovered : LocalActionCheck.covers r.job = false) (selected : sapling = some gate)
      (checked : gate r.position r.job s = .ok result t) :
      LocalRowTrace h live check observe sapling r s t
        (result.bind fun a => checkedReply r (.individual a false)) []
  | schedule (uncovered : LocalActionCheck.covers r.job = false) (selected : sapling = none) :
      LocalRowTrace h live check observe sapling r s s (.error (.provider "local shielded schedule")) []

/-- Incremental local wire execution, retaining each prefix even when its
last entered row cannot produce an accepted reply. -/
inductive LocalVisits (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json)) (full residual : ExtraCheck)
    (sapling : Option NU8LocalSapling.Gate) (check : LocalActionCheck.Checker) (observe : NU8LocalAction.Observer) :
    List (Request p) → Nat → Array Json → World → World → Except Failure (List (Batch.Reply p)) →
      List (ReachedOwnerCall h live) → Prop
  | nil {log : Array Json} :
      LocalVisits h live limits native trace full residual sapling check observe [] used log s s (.ok []) []
  | stopLocal {log : Array Json} (slot : r.packet = none)
      (head : LocalRowTrace h live check observe sapling r s t (.error f) calls) :
      LocalVisits h live limits native trace full residual sapling check observe (r :: rs) used log s t (.error f) calls
  | nextLocal {log : Array Json} (slot : r.packet = none)
      (head : LocalRowTrace h live check observe sapling r s t (.ok row) first)
      (tail : LocalVisits h live limits native trace full residual sapling check observe rs used log t u out later) :
      LocalVisits h live limits native trace full residual sapling check observe (r :: rs) used log s u
        (out.map (row :: ·)) (first ++ later)
  | failed {log : Array Json} (slot : r.packet = some q)
      (received : receiveNative limits native trace q used log s = .ok (.error f) t) :
      LocalVisits h live limits native trace full residual sapling check observe (r :: rs) used log s t (.error f) []
  | stopNative {log : Array Json} (slot : r.packet = some q)
      (received : receiveNative limits native trace q used log s = .ok (.ok (packet,used',log')) t)
      (head : Visit h live full residual r packet t u (.error f) calls) :
      LocalVisits h live limits native trace full residual sapling check observe (r :: rs) used log s u
        (.error f) (calls.map Sum.inl)
  | nextNative {log : Array Json} (slot : r.packet = some q)
      (received : receiveNative limits native trace q used log s = .ok (.ok (packet,used',log')) t)
      (head : Visit h live full residual r packet t u (.ok row) first)
      (tail : LocalVisits h live limits native trace full residual sapling check observe rs used' log' u v out later) :
      LocalVisits h live limits native trace full residual sapling check observe (r :: rs) used log s v
        (out.map (row :: ·)) (first.map Sum.inl ++ later)

def localRequestsFor (p : Parallel.Plan) (limits : Limits) (localSapling : Bool) : Except String (List (Request p)) :=
  p.shielded.zipIdx.mapM (requestLocalAction p limits localSapling)

inductive LocalRunTrace (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json)) (full residual : ExtraCheck)
    (sapling : Option NU8LocalSapling.Gate) (check : LocalActionCheck.Checker) (observe : NU8LocalAction.Observer) :
    World → World → Except Failure (List (Batch.Reply p)) → List (ReachedOwnerCall h live) → Prop
  | requests (failed : localRequestsFor p limits sapling.isSome = .error e) :
      LocalRunTrace h live limits native trace full residual sapling check observe s s
        (.error (wireFailure "unsupported")) []
  | admission (built : localRequestsFor p limits sapling.isSome = .ok reqs)
      (refused : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = false) :
      LocalRunTrace h live limits native trace full residual sapling check observe s s (.error (wireFailure "limit")) []
  | visited (built : localRequestsFor p limits sapling.isSome = .ok reqs)
      (admitted : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = true)
      (visits : LocalVisits h live limits native trace full residual sapling check observe reqs 0 #[] s t out calls) :
      LocalRunTrace h live limits native trace full residual sapling check observe s t out calls

private theorem localRow_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {check observe sapling r s t out}
    (ran : visitLocalAction h live check observe sapling r s = .ok out t) :
    ∃ calls, LocalRowTrace h live check observe sapling r s t out calls := by
  unfold visitLocalAction at ran
  cases covered : LocalActionCheck.covers r.job with
  | false =>
    simp only [covered,Bool.false_eq_true,↓reduceIte] at ran
    cases selected : sapling with
    | none =>
      simp only [selected] at ran
      cases ran
      exact ⟨[],.schedule covered rfl⟩
    | some gate =>
      simp only [selected,localVisit] at ran
      obtain ⟨_,_,reached,done⟩ := returned_bind ran
      cases done
      exact ⟨[],.sapling covered rfl reached⟩
  | true =>
    simp only [covered,↓reduceIte] at ran
    cases slot : r.group with
    | none =>
      simp only [slot,localVisit] at ran
      obtain ⟨_,_,reached,done⟩ := returned_bind ran
      cases done
      exact ⟨[],.individual covered slot reached⟩
    | some g =>
      simp only [slot] at ran
      obtain ⟨answer,u,called,ran⟩ := returned_bind ran
      let call : CheckedOwnerCall h live := ⟨g,s,u,answer,called⟩
      refine ⟨[.inr call],.owned call covered slot ?_⟩
      cases answer with
      | error f =>
        obtain ⟨_,_,logged,done⟩ := returned_bind ran
        cases done
        exact .ownerRefused logged
      | ok owned =>
        obtain ⟨result,mid,checked,ran⟩ := returned_bind ran
        cases result with
        | error f =>
          cases ran
          exact .rejected checked
        | ok a =>
          cases joined : localOwnerReplyAt r g a owned with
          | error f =>
            simp only [joined] at ran
            obtain ⟨_,_,logged,done⟩ := returned_bind ran
            cases done
            exact .joinRefused checked joined logged
          | ok row =>
            simp only [joined] at ran
            obtain ⟨⟨⟩,_,logged,done⟩ := returned_bind ran
            cases done
            cases owned <;> exact .accepted checked joined logged

private theorem localVisits_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual sapling check observe reqs used log acc s t result}
    (ran : incremental h live limits native trace full residual (visitLocalAction h live check observe sapling)
      reqs used log acc s = .ok result t) :
    ∃ calls out, LocalVisits h live limits native trace full residual sapling check observe reqs used log s t out calls ∧
      result = out.map (acc.toList ++ ·) := by
  induction reqs generalizing used log acc s result with
  | nil =>
    simp only [incremental] at ran
    cases ran
    exact ⟨[],.ok [],.nil,by simp [Except.map]⟩
  | cons r rs ih =>
    simp only [incremental] at ran
    cases slot : r.packet with
    | none =>
      simp only [slot] at ran
      obtain ⟨answer,mid,checked,tail⟩ := returned_bind ran
      obtain ⟨calls,head⟩ := localRow_returned checked
      cases answer with
      | error f =>
        cases tail
        exact ⟨calls,.error f,.stopLocal slot head,rfl⟩
      | ok row =>
        obtain ⟨later,out,more,eq⟩ := ih tail
        refine ⟨calls ++ later,out.map (row :: ·),.nextLocal slot head more,?_⟩
        cases out <;> simpa [Except.map,Array.toList_push,List.append_assoc] using eq
    | some q =>
      simp only [slot] at ran
      obtain ⟨received,mid,read,tail⟩ := returned_bind ran
      cases received with
      | error f =>
        cases tail
        exact ⟨[],.error f,.failed slot read,rfl⟩
      | ok payload =>
        obtain ⟨packet,used',log'⟩ := payload
        obtain ⟨answer,w,visited,tail⟩ := returned_bind tail
        obtain ⟨calls,head⟩ := visit_returned visited
        cases answer with
        | error f =>
          cases tail
          exact ⟨calls.map Sum.inl,.error f,.stopNative slot read head,rfl⟩
        | ok row =>
          obtain ⟨later,out,more,eq⟩ := ih tail
          refine ⟨calls.map Sum.inl ++ later,out.map (row :: ·),.nextNative slot read head more,?_⟩
          cases out <;> simpa [Except.map,Array.toList_push,List.append_assoc] using eq

/-- Exact reached wire trace for either typed exit, including a conditional
positive checked call immediately followed by local proof rejection. -/
theorem local_wire_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual sapling check observe s t result}
    (ran : runLocalAction h live limits native trace full residual sapling check observe s = .ok result t) :
    ∃ calls, LocalRunTrace h live limits native trace full residual sapling check observe s t result calls := by
  unfold runLocalAction at ran
  cases built : localRequestsFor p limits sapling.isSome with
  | error e =>
    have eq := built
    unfold localRequestsFor at eq
    simp only [eq] at ran
    cases ran
    exact ⟨[],.requests built⟩
  | ok reqs =>
    have eq := built
    unfold localRequestsFor at eq
    simp only [eq] at ran
    cases admitted : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) with
    | false =>
      simp only [admitted,Bool.false_eq_true,↓reduceIte] at ran
      cases ran
      exact ⟨[],.admission built admitted⟩
    | true =>
      simp only [admitted,↓reduceIte] at ran
      obtain ⟨calls,out,visits,same⟩ := localVisits_returned ran
      have eq : result = out := by cases out <;> simpa [Except.map] using same
      exact ⟨calls,eq.symm ▸ LocalRunTrace.visited built admitted visits⟩

private theorem localVisit_not_localAggregate {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (ran : localVisit gate r s = .ok (.ok (.localAggregate g a cert)) t) : False := by
  unfold localVisit at ran
  obtain ⟨answer,_,_,ran⟩ := returned_bind ran
  cases answer with
  | error => cases ran
  | ok e => cases checkedReply_value (EST.Out.ok.inj ran).1

private theorem localOwnerReply_audit {g : Batch.Group p} {a : LocalActionCheck.Residual}
    {rs : NU8BatchOwner.AuditSpends g} {other : Batch.Group p} {residual : LocalActionCheck.Residual}
    {cert : Positive other} (ok : Batch.localOwnerReply g a (.inl rs) = .ok (.localAggregate other residual cert)) :
    False := by
  simp only [Batch.localOwnerReply] at ok
  split at ok <;> try cases ok
  split at ok <;> try cases ok
  split at ok <;> cases ok

private theorem visitLocalAction_owner_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {r : Request p} {check observe sapling s t}
    {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (ran : visitLocalAction h live check observe sapling r s = .ok (.ok (.localAggregate g a cert)) t) :
    Returned (NU8BatchOwner.runChecked h live g) (.ok (.inr cert)) := by
  unfold visitLocalAction at ran
  split at ran
  · cases group : r.group with
    | none =>
      simp only [group] at ran
      exact (localVisit_not_localAggregate ran).elim
    | some selected =>
      simp only [group] at ran
      obtain ⟨returned,u,called,ran⟩ := returned_bind ran
      cases returned with
      | error f =>
        obtain ⟨_,_,_,done⟩ := returned_bind ran
        cases done
      | ok owned =>
        obtain ⟨localResult,_,_,ran⟩ := returned_bind ran
        cases localResult with
        | error f => cases ran
        | ok residual =>
          cases checked : localOwnerReplyAt r selected residual owned with
          | error f =>
            simp only [checked] at ran
            obtain ⟨_,_,_,done⟩ := returned_bind ran
            cases done
          | ok row =>
            simp only [checked] at ran
            obtain ⟨_,_,_,done⟩ := returned_bind ran
            cases (EST.Out.ok.inj done).1
            unfold localOwnerReplyAt at checked
            cases interpreted : Batch.localOwnerReply selected residual owned with
            | error f => simp [interpreted,Except.mapError,Except.bind] at checked
            | ok row =>
              have same := checkedReply_value (by simpa only [interpreted,Except.mapError,Except.bind] using checked)
              subst row
              cases owned with
              | inl rs => exact (localOwnerReply_audit interpreted).elim
              | inr positive =>
                cases interpreted
                exact ⟨s,u,called⟩
  · cases sapling with
    | none => cases ran
    | some gate => exact (localVisit_not_localAggregate ran).elim

private theorem incremental_rows {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual reqs used log acc s rows t}
    {checkLocal : Request p → IO (Except Failure (Batch.Reply p))} {P : Batch.Reply p → Prop}
    (localRow : ∀ r row, Returned (checkLocal r) (.ok row) → P row)
    (nativeRow : ∀ r packet row, Returned (visit h live full residual r packet) (.ok row) → P row)
    (prior : ∀ row ∈ acc.toList, P row)
    (ran : incremental h live limits native trace full residual checkLocal reqs used log acc s = .ok (.ok rows) t) :
    ∀ row ∈ rows, P row := by
  induction reqs generalizing used log acc s with
  | nil =>
    simp only [incremental] at ran
    cases ran
    exact prior
  | cons r rs ih =>
    simp only [incremental] at ran
    have next (row : Batch.Reply p) (ok : P row) (other : Batch.Reply p) (seen : other ∈ (acc.push row).toList) :
        P other := by
      simp only [Array.toList_push,List.mem_append,List.mem_singleton] at seen
      exact seen.elim (prior other) (fun same => same.symm ▸ ok)
    cases slot : r.packet with
    | none =>
      simp only [slot] at ran
      obtain ⟨answer,w,head,tail⟩ := returned_bind ran
      cases answer with
      | error f => cases tail
      | ok row => exact ih (next row (localRow r row ⟨s,w,head⟩)) tail
    | some packet =>
      simp only [slot] at ran
      obtain ⟨received,w,_,tail⟩ := returned_bind ran
      cases received with
      | error f => cases tail
      | ok payload =>
        obtain ⟨reply,_,_⟩ := payload
        obtain ⟨answer,u,head,tail⟩ := returned_bind tail
        cases answer with
        | error f => cases tail
        | ok row => exact ih (next row (nativeRow r reply row ⟨w,u,head⟩)) tail

private theorem runLocalAction_rows {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual sapling check observe rows s t} {P : Batch.Reply p → Prop}
    (localRow : ∀ r row, Returned (visitLocalAction h live check observe sapling r) (.ok row) → P row)
    (nativeRow : ∀ r packet row, Returned (visit h live full residual r packet) (.ok row) → P row)
    (ran : runLocalAction h live limits native trace full residual sapling check observe s = .ok (.ok rows) t) :
    ∀ row ∈ rows, P row := by
  unfold runLocalAction at ran
  cases built : p.shielded.zipIdx.mapM (requestLocalAction p limits sapling.isSome) with
  | error f => simp only [built] at ran; cases ran
  | ok requests =>
    simp only [built] at ran
    by_cases fits : NU8ParallelWire.admit limits.requestBytes 0 (requests.filterMap (·.packet)) = true
    · simp only [fits,↓reduceIte] at ran
      exact incremental_rows localRow nativeRow (by simp) ran
    · simp only [fits] at ran
      cases ran

/-- Every conditional-positive full-local result was obtained from the live
owner used by this exact shielded replay, not reconstructed from a diagnostic. -/
theorem runLocalAction_owner_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual sapling check observe rows s t}
    {g : Batch.Group p} {a : LocalActionCheck.Residual} {cert : Positive g}
    (ran : runLocalAction h live limits native trace full residual sapling check observe s = .ok (.ok rows) t)
    (seen : .localAggregate g a cert ∈ rows) :
    Returned (NU8BatchOwner.runChecked h live g) (.ok (.inr cert)) := by
  refine runLocalAction_rows (P := fun row => row = .localAggregate g a cert → _) ?_ ?_ ran _ seen rfl
  · rintro r row ⟨u,v,ran⟩ rfl
    exact visitLocalAction_owner_returned ran
  · rintro r packet row ⟨u,v,ran⟩ rfl
    obtain ⟨_,visited⟩ := visit_returned ran
    exact visited.not_localAggregate.elim

private theorem localVisit_evidence {gate r s t row}
    (ran : localVisit (p := p) gate r s = .ok (.ok row) t) :
    ∃ e, row = .individual e false ∧ Returned (gate r.position r.job) (.ok e) := by
  unfold localVisit at ran
  obtain ⟨answer,w,entered,ran⟩ := returned_bind ran
  cases answer with
  | error => cases ran
  | ok e => exact ⟨e,(checkedReply_value (EST.Out.ok.inj ran).1).symm,s,w,entered⟩

private theorem actionChecker {check session plan observe i j s t e a}
    (ran : NU8LocalAction.check check session plan observe i j s = .ok (.ok e) t)
    (action : MixedShielded.Evidence.action? e = some a) : a.residual.checker = check := by
  unfold NU8LocalAction.check at ran
  cases source : LocalActionCheck.run check (LocalActionCheck.owner session plan.prepared i) j with
  | error f =>
    simp only [source,NU8LocalAction.reject] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    cases ran
  | ok out =>
    cases out with
    | none =>
      simp only [source,NU8LocalAction.reject] at ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      cases ran
    | some evidence =>
      simp only [source] at ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      cases Option.some.inj action
      exact (LocalActionCheck.run_source source).2.1

private theorem residualChecker {check session plan observe i j s t a}
    (ran : NU8LocalAction.checkResidual check session plan observe i j s = .ok (.ok a) t) :
    a.checker = check := by
  unfold NU8LocalAction.checkResidual at ran
  cases source : LocalActionCheck.runResidual check (LocalActionCheck.owner session plan.prepared i) j with
  | error f =>
    simp only [source,NU8LocalAction.reject] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    cases ran
  | ok out =>
    cases out with
    | none =>
      simp only [source,NU8LocalAction.reject] at ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      cases ran
    | some evidence =>
      simp only [source] at ran
      cases ran
      exact (LocalActionCheck.runResidual_source source).2.1

private theorem ownerReplyAt_checker {r : Request p} {g : Batch.Group p} {a owned row seen}
    (ok : localOwnerReplyAt r g a owned = .ok row) (action : row.action? = some seen) :
    seen.residual.checker = a.checker := by
  unfold localOwnerReplyAt at ok
  cases decoded : Batch.localOwnerReply g a owned with
  | error f => simp [decoded,Except.mapError,Except.bind] at ok
  | ok returned =>
    have same := checkedReply_value (by simpa only [decoded,Except.mapError,Except.bind] using ok)
    subst returned
    cases owned with
    | inr positive =>
      cases decoded
      cases Option.some.inj action
      rfl
    | inl spend =>
      simp only [Batch.localOwnerReply] at decoded
      split at decoded <;> try cases decoded
      split at decoded <;> try cases decoded
      split at decoded <;> cases decoded
      cases Option.some.inj action
      rfl

private theorem visitLocalAction_checker {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {check observe localTrace r row s t a}
    {keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys}
    (ran : visitLocalAction h live check observe
      (keys.map fun keys => NU8LocalSapling.check keys p.owner.session p.mixed localTrace) r s = .ok (.ok row) t)
    (action : row.action? = some a) : a.residual.checker = check := by
  unfold visitLocalAction at ran
  by_cases covers : LocalActionCheck.covers r.job = true <;> simp only [covers,↓reduceIte] at ran
  · cases group : r.group with
    | none =>
      simp only [group] at ran
      obtain ⟨e,rfl,u,v,ran⟩ := localVisit_evidence ran
      exact actionChecker ran action
    | some g =>
      simp only [group] at ran
      obtain ⟨owned,_,_,ran⟩ := returned_bind ran
      cases owned with
      | error f => obtain ⟨_,_,_,ran⟩ := returned_bind ran; cases ran
      | ok owned =>
        obtain ⟨residual,_,proof,ran⟩ := returned_bind ran
        cases residual with
        | error f => cases ran
        | ok residual =>
          cases checked : localOwnerReplyAt r g residual owned with
          | error f =>
            simp only [checked] at ran
            obtain ⟨_,_,_,ran⟩ := returned_bind ran
            cases ran
          | ok returned =>
            simp only [checked] at ran
            obtain ⟨_,_,_,ran⟩ := returned_bind ran
            cases (EST.Out.ok.inj ran).1
            exact (ownerReplyAt_checker checked action).trans (residualChecker proof)
  · cases keys with
    | none => cases ran
    | some keys =>
      obtain ⟨e,rfl,u,v,ran⟩ := localVisit_evidence ran
      have sapling : r.job.pool = .sapling := by
        simpa [LocalActionCheck.covers] using covers
      obtain ⟨_,rfl,_⟩ := NU8LocalSapling.checked ran sapling
      cases action

/-- Each Action observation returned by the real live collector used the
    selected verifier, including a proof/Binding result attached to a positive group. -/
theorem runLocalAction_checker {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual localTrace check observe rows s t row a}
    {keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys}
    (ran : runLocalAction h live limits native trace full residual
      (keys.map fun keys => NU8LocalSapling.check keys p.owner.session p.mixed localTrace)
      check observe s = .ok (.ok rows) t)
    (reached : row ∈ rows) (action : row.action? = some a) : a.residual.checker = check := by
  refine runLocalAction_rows (P := fun row => ∀ a, row.action? = some a → a.residual.checker = check)
    ?_ ?_ ran row reached a action
  · rintro r row ⟨u,v,ran⟩ a found
    exact visitLocalAction_checker ran found
  · rintro r packet row ⟨u,v,ran⟩ a found
    obtain ⟨_,visited⟩ := visit_returned ran
    rw [visited.noAction] at found
    cases found

end Zcash.Runtime.NU8BatchWire
