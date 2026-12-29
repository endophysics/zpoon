module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8MixedShieldedWire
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
def requestsFor (p : Parallel.Plan) (limits : Limits) : Except String (List (Request p)) :=
  p.shielded.zipIdx.mapM (request p limits)

/-- The exact reached group call, including an owner refusal or a successful
call preceding a later wire failure. This does not interpret the mutex. -/
structure OwnerCall (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p) where
  group : Batch.Group p
  atWorld : World
  afterWorld : World
  result : Except Failure (Sum (List Authorization.Shielded.Receipt) (Positive group))
  returned : NU8BatchOwner.run h live group atWorld = .ok result afterWorld

/-- The wire's last gate on either a full observation or an owner answer. -/
def checkedReply (r : Request p) (answer : Batch.Reply p) : Except Failure (Batch.Reply p) :=
  ((Batch.check r.position r.job answer).mapError mixedError).map fun _ => answer

def ownerReply (e : Batch.Residual) {g : Batch.Group p} :
    Sum (List Authorization.Shielded.Receipt) (Positive g) → Batch.Reply p
  | .inl receipts => .individual ⟨e.derived,e.proof :: receipts ++ [e.binding]⟩ true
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

/-- Exact primitive boundaries from the live collector. A framing failure has
no visited packets. A row failure retains all earlier reached group calls. -/
inductive RunTrace (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token p)
    (limits : Limits) (native : String) (trace : IO.Ref (List Json)) (full residual : ExtraCheck) :
    World → World → Except Failure (List (Batch.Reply p)) → List (OwnerCall h live) → Prop
  | requests (failed : requestsFor p limits = .error e) :
      RunTrace h live limits native trace full residual s s (.error (wireFailure "unsupported")) []
  | exchange (built : requestsFor p limits = .ok reqs)
      (failed : collectWithTrace limits native (reqs.map (·.packet)) trace s = .ok (.error e) t) :
      RunTrace h live limits native trace full residual s t (.error (wireFailure e)) []
  | rows (built : requestsFor p limits = .ok reqs)
      (received : collectWithTrace limits native (reqs.map (·.packet)) trace s = .ok (.ok packets) t)
      (visited : Visits h live full residual (reqs.zip packets) t u out calls) :
      RunTrace h live limits native trace full residual s u out calls

private theorem io_bind_assoc {x : IO α} {f : α → IO β} {g : β → IO γ} {s : World} :
    ((x >>= f) >>= g) s = (x >>= fun a => f a >>= g) s := by
  change EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
  cases hx : x s <;> simp only [EST.bind,hx]

private theorem skipPure {x : α} {f : α → IO β} {s value t}
    (step : (pure x >>= f) s = .ok value t) : f x s = .ok value t := step

/-- The actual return determines a finite trace of reached primitive decisions.
This covers all ordinary IO returns, not only successful collection. -/
theorem wire_returned {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual s t result}
    (ran : run h live limits native trace full residual s = .ok result t) :
    ∃ calls, RunTrace h live limits native trace full residual s t result calls := by
  unfold run at ran
  dsimp only at ran
  cases built : p.shielded.zipIdx.mapM (request p limits) with
  | error e =>
    simp only [built] at ran
    cases ran
    exact ⟨[],.requests built⟩
  | ok requests =>
    simp only [built] at ran
    obtain ⟨received,u,exchange,ran⟩ := returned_bind ran
    cases received with
    | error e =>
      cases ran
      exact ⟨[],.exchange built exchange⟩
    | ok packets =>
      replace ran := skipPure ran
      apply Exists.elim ?_ (fun calls visits => ⟨calls,.rows built exchange visits⟩)
      clear exchange built
      generalize requests.zip packets = steps at ran ⊢
      clear! s requests packets
      suffices reached : ∃ calls out, Visits h live full residual steps u t out calls ∧
          result = out.map ((#[] : Array (Batch.Reply p)).toList ++ ·) by
        obtain ⟨calls,out,visits,eq⟩ := reached
        have same : result = out := by cases out <;> simpa [Except.map] using eq
        exact ⟨calls,same.symm ▸ visits⟩
      generalize empty : (#[] : Array (Batch.Reply p)) = acc at ran ⊢
      clear empty
      induction steps generalizing u acc result with
      | nil =>
        cases ran
        exact ⟨[],.ok [],.nil,by simp [Except.map]⟩
      | cons step steps ih =>
        obtain ⟨r,packet⟩ := step
        simp only [List.forIn_cons] at ran
        rw [io_bind_assoc] at ran
        obtain ⟨answer,v,head,tail⟩ := returned_bind ran
        -- Each early return carries the error in the loop's EarlyReturn state.
        have failed e (calls : List (OwnerCall h live))
            (found : Visit h live full residual r packet u v (.error e) calls)
            (done : answer = .done (some (.error e),acc)) :
            ∃ calls out, Visits h live full residual ((r,packet) :: steps) u t out calls ∧
              result = out.map (acc.toList ++ ·) := by
          subst answer
          cases tail
          exact ⟨calls,.error e,.stop found,rfl⟩
        have passed row (calls : List (OwnerCall h live))
            (found : Visit h live full residual r packet u v (.ok row) calls)
            (done : answer = .yield (none,acc.push row)) :
            ∃ calls out, Visits h live full residual ((r,packet) :: steps) u t out calls ∧
              result = out.map (acc.toList ++ ·) := by
          subst answer
          obtain ⟨later,out,visited,eq⟩ := ih v (acc.push row) tail
          refine ⟨calls ++ later,out.map (row :: ·),.next found visited,?_⟩
          cases out <;> simpa [Except.map,Array.toList_push,List.append_assoc] using eq
        cases slot : r.group with
        | none =>
          simp only [slot] at head
          cases decoded : decodeEvidence packet with
          | error e =>
            simp only [decoded] at head
            cases head
            exact failed _ [] (.fullDecode slot decoded) rfl
          | ok e =>
            simp only [decoded] at head
            replace head := skipPure head
            obtain ⟨decision,w,reached,head⟩ := returned_bind head
            cases decision with
            | error f =>
              cases head
              exact failed _ [] (.fullCheck slot decoded reached) rfl
            | ok u₁ =>
              cases u₁
              replace head := skipPure head
              cases checked : Batch.check r.position r.job (.individual e false : Batch.Reply p) with
              | error f =>
                simp only [checked] at head
                cases head
                exact failed _ [] (by simpa [checkedReply,checked,Except.bind,Except.map,Except.mapError]
                  using Visit.fullCheck slot decoded reached) rfl
              | ok u₁ =>
                cases u₁
                simp only [checked] at head
                cases head
                exact passed _ [] (by simpa [checkedReply,checked,Except.bind,Except.map,Except.mapError]
                  using Visit.fullCheck slot decoded reached) rfl
        | some g =>
          simp only [slot] at head
          cases decoded : decodeResidual packet with
          | error e =>
            simp only [decoded] at head
            cases head
            exact failed _ [] (.residualDecode slot decoded) rfl
          | ok e =>
            simp only [decoded] at head
            replace head := skipPure head
            match cards : e.receipts with
            | [proof,binding] =>
              simp only [cards] at head
              let observed : Batch.Residual := ⟨e.derived,proof,binding⟩
              cases associated : observed.associated g with
              | false =>
                simp only [observed,associated] at head
                cases head
                exact failed _ [] (.residualForeign slot decoded cards associated) rfl
              | true =>
                simp only [observed,associated] at head
                obtain ⟨decision,w,reached,head⟩ := returned_bind head
                cases decision with
                | error f =>
                  cases head
                  exact failed _ [] (.residualCheck slot decoded cards associated reached) rfl
                | ok u₁ =>
                  cases u₁
                  cases accepted : observed.accepted with
                  | false =>
                    simp only [observed,accepted] at head
                    cases head
                    exact failed _ [] (.residualNegative slot decoded cards associated reached accepted) rfl
                  | true =>
                    simp only [observed,accepted,↓reduceIte] at head
                    obtain ⟨owned,x,calling,head⟩ := returned_bind head
                    let call : OwnerCall h live := ⟨g,w,x,owned,calling⟩
                    have found := Visit.owner (full := full) call slot decoded cards associated reached accepted
                    cases owned with
                    | error e =>
                      cases head
                      exact failed _ [call] found rfl
                    | ok value =>
                      cases value
                      case' inl rs => let row := ownerReply observed (Sum.inl rs : _ ⊕ Positive g)
                      case' inr cert => let row := ownerReply observed (.inr cert)
                      all_goals
                        change Visit h live full residual r packet u x (checkedReply r row) [call] at found
                        replace head := skipPure head
                        change ((match Batch.check r.position r.job row with
                          | .error f => pure (.done (some (.error (mixedError f)),acc))
                          | _ => pure (.yield (none,acc.push row))) :
                            IO (ForInStep (Option (Except Failure (List (Batch.Reply p))) × Array (Batch.Reply p)))) x = _ at head
                        cases checked : Batch.check r.position r.job row with
                        | error f =>
                          simp only [checked] at head
                          cases head
                          exact failed _ [call] (by simpa [checkedReply,checked,Except.map,Except.mapError]
                            using found) rfl
                        | ok u₁ =>
                          cases u₁
                          simp only [checked] at head
                          cases head
                          exact passed _ [call] (by simpa [checkedReply,checked,Except.map,Except.mapError]
                            using found) rfl
            | [] | [_] | _ :: _ :: _ :: _ =>
              simp only [cards] at head
              cases head
              exact failed _ [] (.residualCards slot decoded (by simp [cards])) rfl

private theorem request_shape {p : Parallel.Plan} {lim j i r}
    (ran : request p lim (j,i) = .ok r) :
    (r.job,r.position) = (j,i) ∧ r.group = (select p i).filter Batch.eligible := by
  unfold request at ran
  cases h : NU8RedJubjub.request p.owner.session p.mixed lim i j with
  | error e => simp [h,bind,Except.bind] at ran
  | ok packet =>
    simp only [h,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ran
    subst r
    exact ⟨rfl,rfl⟩

/-- Request `i` is the frozen `i`th job, including for repeated bytes. -/
theorem requests_ordered {p : Parallel.Plan} {limits reqs}
    (built : requestsFor p limits = .ok reqs) :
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

theorem requests_group {p : Parallel.Plan} {limits reqs r g}
    (built : requestsFor p limits = .ok reqs) (member : r ∈ reqs) (slot : r.group = some g) :
    r.job = .modern g.modern := by
  unfold requestsFor at built
  obtain ⟨i,hi,atRow⟩ := List.getElem_of_mem member
  have bound : i < p.shielded.zipIdx.length := EthLib.Base.mapM_ok_length built ▸ hi
  have atJob := EthLib.Base.mapM_ok_getElem built i bound
  rw [atRow] at atJob
  have indexed : p.shielded.zipIdx[i] = (p.shielded[i]'(by simpa using bound),i) := by simp
  change request p limits (p.shielded.zipIdx[i]) = .ok r at atJob
  rw [indexed] at atJob
  have shape := request_shape atJob
  simp only [Prod.mk.injEq] at shape
  have found := Option.filter_eq_some_iff.mp (shape.2.symm.trans slot)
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

end Zcash.Runtime.NU8BatchWire
