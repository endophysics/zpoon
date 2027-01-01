module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck

public section
namespace Zcash.Runtime.NU8LocalSapling

open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire
open Zcash.Validation.Historical

/-- The selected key, original prepared proposal, session and positional
    job all belong to the same successful local invocation. -/
@[expose] def LocalSlot (keys : SaplingGroth16.Keys) (session : Nat) (p : MixedShielded.Plan)
    (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence) : Prop :=
  j.pool = .sapling → ∃ a : LocalSaplingCheck.Evidence,
    e = .localSapling a ∧ LocalSaplingCheck.run keys (LocalSaplingCheck.owner session p.prepared i) j =
      .ok (some a)

theorem checked {keys session p trace i j s r t}
    (ran : check keys session p trace i j s = .ok (.ok r) t) : LocalSlot keys session p i j r := by
  intro _
  unfold check at ran
  cases eq : LocalSaplingCheck.run keys (LocalSaplingCheck.owner session p.prepared i) j with
  | error err =>
    simp only [eq] at ran
    obtain ⟨_,_,_,done⟩ := returned_bind ran
    cases done
  | ok answer =>
    cases answer with
    | none => simp only [eq] at ran; cases ran
    | some a =>
      simp only [eq] at ran
      obtain ⟨_,_,_,done⟩ := returned_bind ran
      cases done
      exact ⟨a,rfl,rfl⟩

private theorem slot_shape {session p limits localMode covers j i slot}
    (ok : makeSlot session p limits localMode covers (j,i) = .ok slot) :
    (slot.job,slot.position) = (j,i) ∧
      (localMode = true → slot.job.pool = .sapling → slot.packet = none) := by
  unfold makeSlot at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨rfl,fun _ _ => rfl⟩
  · rename_i native
    cases made : (NU8RedJubjub.prepareRequest session p limits i j).mapError wireFailure with
    | error => simp [made,bind,Except.bind] at ok
    | ok emit =>
      simp only [made,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
      subst slot
      exact ⟨rfl,fun enabled sapling => (native (by simp [enabled,sapling])).elim⟩

private theorem scheduled {session p limits localMode covers}
    {xs : List (MixedShielded.Job × Nat)} {slots : List Slot}
    (ran : xs.mapM (makeSlot session p limits localMode covers) = .ok slots) :
    slots.map (fun x => (x.job,x.position)) = xs ∧
      ∀ slot ∈ slots, localMode = true → slot.job.pool = .sapling → slot.packet = none := by
  induction xs generalizing slots with
  | nil => cases ran; exact ⟨rfl,by simp⟩
  | cons hd tl ih =>
    obtain ⟨j,i⟩ := hd
    simp only [List.mapM_cons,bind,Except.bind] at ran
    split at ran
    · contradiction
    · rename_i slot first
      split at ran
      · contradiction
      · rename_i slots rest
        cases ran
        obtain ⟨head,only⟩ := slot_shape first
        obtain ⟨tail,all⟩ := ih rest
        refine ⟨by simp only [List.map_cons,head,tail],?_⟩
        intro q mem enabled pool
        rcases List.mem_cons.mp mem with rfl | mem
        · exact only enabled pool
        · exact all q mem enabled pool

/-- Every slot returned by the real serial or pooled join is in source order.
    Sapling slots are witnessed by the actual local gate, not a row decoder. -/
inductive Collected (keys : SaplingGroth16.Keys) (session : Nat) (p : MixedShielded.Plan) :
    List (MixedShielded.Job × Nat) → List MixedShielded.Evidence → Prop
  | nil : Collected keys session p [] []
  | cons : LocalSlot keys session p i j e → Collected keys session p js es →
      Collected keys session p ((j,i) :: js) (e :: es)

private abbrev Result := Except Failure (List MixedShielded.Evidence × List Json)
private abbrev State := Option Result × Option (List NU8ParallelWire.DiskPacket) × Nat ×
  Array MixedShielded.Evidence × Diagnostics
private abbrev World := ST.Internal.Void IO.RealWorld

private def Turn (keys : SaplingGroth16.Keys) (session : Nat) (p : MixedShielded.Plan)
    (slot : Slot) (old : State) : ForInStep State → Prop
  | .done next => ∃ err, next.1 = some (.error err)
  | .yield next => ∃ answer, next.1 = none ∧ next.2.2.2.1 = old.2.2.2.1.push answer ∧
      LocalSlot keys session p slot.position slot.job answer

private def Resume (keys : SaplingGroth16.Keys) (session : Nat) (p : MixedShielded.Plan)
    (slots : List Slot) (old result : State) : Prop :=
  (∃ err, result.1 = some (.error err)) ∨
    result.1 = none ∧ ∃ answers, result.2.2.2.1.toList = old.2.2.2.1.toList ++ answers ∧
      Collected keys session p (slots.map fun x => (x.job,x.position)) answers

private theorem loop {keys session p} (slots : List Slot) (body : Slot → State → IO (ForInStep State))
    (turn : ∀ slot ∈ slots, ∀ old s step t, body slot old s = .ok step t → Turn keys session p slot old step)
    {old result : State} {s t : World} (fresh : old.1 = none)
    (ran : forIn slots old body s = .ok result t) : Resume keys session p slots old result := by
  induction slots generalizing old result s t with
  | nil =>
    rw [List.forIn_nil] at ran
    cases ran
    exact .inr ⟨fresh,[],List.append_nil _ |>.symm,.nil⟩
  | cons slot slots ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step,u,entered,next⟩ := returned_bind ran
    have one := turn slot (by simp) old s step u entered
    cases step with
    | done final => cases next; exact .inl one
    | yield soFar =>
      obtain ⟨answer,cont,pushed,fromGate⟩ := one
      rcases ih (fun q mem => turn q (List.mem_cons_of_mem _ mem)) cont next with refused | ⟨clear,es,kept,rest⟩
      · exact .inl refused
      · refine .inr ⟨clear,answer :: es,?_,.cons fromGate rest⟩
        simpa only [pushed,Array.toList_push,List.append_assoc,List.singleton_append] using kept

private def Returns (x : IO α) (s : World) (P : α → Prop) : Prop :=
  ∀ a t, x s = .ok a t → P a

private theorem pureReturn {x : α} {s : World} {P : α → Prop} (h : P x) : Returns (pure x) s P := by
  intro a t ran
  cases ran
  exact h

private theorem pass {x : α} {f : α → IO β} {s : World} {P : β → Prop}
    (h : Returns (f x) s P) : Returns (pure x >>= f) s P := h

private theorem through {x : IO α} {f : α → IO β} {s : World} {P : β → Prop}
    (h : ∀ a u, (x s = .ok a u) → Returns (f a) u P) : Returns (x >>= f) s P := by
  intro r t ran
  obtain ⟨a,u,entered,next⟩ := returned_bind ran
  exact h a u entered r t next

/-- Invert the live dispatcher through its temporary directory, retaining the
actual ordered consumer of the selected spool rather than a second fetch. -/
private theorem runSelected_joined {session pool observe localSapling localAction compare limits native p trace s es rows t}
    (ran : runSelected session pool observe localSapling localAction compare limits native p trace s =
      .ok (.ok (es,rows)) t) :
    ∃ slots packets u v,
      schedule session p limits localSapling.isSome ((localAction.map Prod.fst).getD (fun _ => false)) = .ok slots ∧
      joinSelected observe localSapling localAction compare limits native trace slots packets u = .ok (.ok (es,rows)) v := by
  let covers := (localAction.map Prod.fst).getD (fun _ => false)
  unfold runSelected at ran
  cases made : schedule session p limits localSapling.isSome covers with
  | error err => simp only [covers] at made; simp only [made] at ran; cases ran
  | ok slots =>
    simp only [covers] at made
    simp only [made,NU8ParallelWire.withAdmittedRequests] at ran
    by_cases cap : NU8ParallelWire.admitFrom limits.requestBytes Slot.packet slots = true <;>
      simp only [cap,↓reduceIte] at ran
    case' neg => cases ran
    cases pool with
    | none => exact ⟨slots,none,s,t,rfl,ran⟩
    | some pool =>
      simp only [NU8ParallelWire.withShieldedSpool] at ran
      rcases NU8ParallelWire.withSpool_returned ran with bad | ⟨_,_,_,_,entered⟩
      · cases bad
      · iterate 2 obtain ⟨_,_,_,entered⟩ := returned_bind entered
        obtain ⟨out,_,_,entered⟩ := returned_bind entered
        obtain ⟨_,u,_,entered⟩ := returned_bind entered
        cases out with
        | error f => cases entered
        | ok packets => exact ⟨slots,some packets,u,_,rfl,entered⟩

theorem collected {session pool observe keys localTrace limits native p trace s es rows t}
    (ran : run session pool observe keys localTrace limits native p trace s = .ok (.ok (es,rows)) t) :
    Collected keys session p (MixedShielded.jobs p).zipIdx es := by
  unfold run at ran
  obtain ⟨slots,parallel,_,_,made,joined⟩ := runSelected_joined ran
  have shaped := scheduled (show schedule session p limits = .ok slots from made)
  rw [← shaped.1]
  unfold joinSelected at joined
  simp only [Option.map_none] at joined
  obtain ⟨ended,_,iterated,rest⟩ := returned_bind joined
  suffices spine : Resume keys session p slots (none,parallel,0,#[],{}) ended by
    rcases spine with ⟨err,closed⟩ | ⟨clear,answers,kept,source⟩
    · simp only [closed] at rest; cases rest
    · simp only [clear] at rest
      split at rest <;> cases rest
      simpa only [kept,Array.toList_empty,List.nil_append] using source
  refine loop slots _ ?_ rfl iterated
  intro slot mem old w step z got
  revert step z
  change Returns _ w (Turn keys session p slot old)
  cases packet : slot.packet with
  | none =>
    by_cases sapling : (slot.job.pool == .sapling) = true
    · simp only [sapling,↓reduceIte]
      refine through ?_
      intro answer u received
      cases answer with
      | error e => exact pureReturn ⟨e,rfl⟩
      | ok e => exact pureReturn ⟨e,rfl,rfl,checked received⟩
    · simp only [sapling]
      exact pureReturn ⟨_,rfl⟩
  | some q =>
    have notSapling : slot.job.pool ≠ .sapling := by
      intro eq
      rw [shaped.2 slot mem rfl eq] at packet
      contradiction
    cases present : old.2.1
    case' none => refine through ?_; intro packet _ _
    case' some pending =>
      cases pending
      case' nil => exact pureReturn ⟨_,rfl⟩
      case' cons disk pending => refine through ?_; intro packet _ _
    all_goals
      split
      · refine through ?_; intro _ _ _
        split
        · refine pass ?_
          refine through ?_; intro decision _ _
          cases decision with
          | error f => exact pureReturn ⟨f,rfl⟩
          | ok value => exact pureReturn ⟨_,rfl,rfl,fun pool => (notSapling pool).elim⟩
        · exact pureReturn ⟨_,rfl⟩
        · exact pureReturn ⟨_,rfl⟩
      · exact pureReturn ⟨_,rfl⟩

/-- This lookup cannot resolve to a native receipt at a Sapling position,
    even for duplicate transactions or an output-only bundle. -/
theorem Collected.at {keys session p jobs es} (collected : Collected keys session p jobs es)
    {i : Nat} {j : MixedShielded.Job} {index : Nat} {e : MixedShielded.Evidence}
    (job : jobs[i]? = some (j,index)) (answer : es[i]? = some e) :
    LocalSlot keys session p index j e := by
  induction collected generalizing i j index e with
  | nil => simp at job
  | cons first _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at job answer
      obtain ⟨rfl,rfl⟩ := job
      subst e
      exact first
    | succ i => exact ih job answer

end Zcash.Runtime.NU8LocalSapling
