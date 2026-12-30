module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8LocalSapling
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

private def mkSlot (session : Nat) (p : MixedShielded.Plan) (limits : Limits)
    (x : MixedShielded.Job × Nat) : Except Failure Slot := do
  let (j,i) := x
  if j.pool == .sapling then return ⟨j,i,none⟩
  let q ← (NU8RedJubjub.request session p limits i j).mapError wireFailure
  return ⟨j,i,some q⟩

private theorem slot_shape {session p limits j i slot}
    (ok : mkSlot session p limits (j,i) = .ok slot) :
    (slot.job,slot.position) = (j,i) ∧ (slot.job.pool = .sapling → slot.packet = none) := by
  by_cases pool : j.pool = .sapling
  · simp [mkSlot,pool,pure,Except.pure] at ok
    subst slot
    exact ⟨rfl,fun _ => rfl⟩
  · unfold mkSlot at ok
    dsimp only at ok
    have no : (j.pool == .sapling) = false := by simpa using pool
    simp only [no,Bool.false_eq_true,↓reduceIte] at ok
    cases packet : (NU8RedJubjub.request session p limits i j).mapError wireFailure with
    | error e => simp [packet,bind,Except.bind] at ok
    | ok q =>
      simp only [packet,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
      subst slot
      exact ⟨rfl,fun eq => False.elim (pool eq)⟩

private theorem scheduled {session p limits} {xs : List (MixedShielded.Job × Nat)} {slots : List Slot}
    (ran : xs.mapM (mkSlot session p limits) = .ok slots) :
    slots.map (fun x => (x.job,x.position)) = xs ∧
      ∀ slot ∈ slots, slot.job.pool = .sapling → slot.packet = none := by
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
        intro q mem pool
        rcases List.mem_cons.mp mem with rfl | mem
        · exact only pool
        · exact all q mem pool

/-- Every slot returned by the real serial or pooled join is in source order.
    Sapling slots are witnessed by the actual local gate, not a row decoder. -/
inductive Collected (keys : SaplingGroth16.Keys) (session : Nat) (p : MixedShielded.Plan) :
    List (MixedShielded.Job × Nat) → List MixedShielded.Evidence → Prop
  | nil : Collected keys session p [] []
  | cons : LocalSlot keys session p i j e → Collected keys session p js es →
      Collected keys session p ((j,i) :: js) (e :: es)

private abbrev Result := Except Failure (List MixedShielded.Evidence × List Json)
private abbrev State := Option Result × Option (List Packet) × Nat × Array MixedShielded.Evidence × Array Json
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

theorem collected {session pool observe keys localTrace limits native p trace s es rows t}
    (ran : run session pool observe keys localTrace limits native p trace s = .ok (.ok (es,rows)) t) :
    Collected keys session p (MixedShielded.jobs p).zipIdx es := by
  unfold run runSelected at ran
  simp only [Option.isSome_some, Option.map_none, Option.getD_none] at ran
  cases made : schedule session p limits with
  | error err => simp only [made] at ran; cases ran
  | ok slots =>
    have shaped := scheduled (show (MixedShielded.jobs p).zipIdx.mapM
      (mkSlot session p limits) = .ok slots from made)
    rw [← shaped.1]
    simp only [made] at ran
    obtain ⟨encoded,u,ret,ran⟩ := returned_bind ran
    change EST.Out.ok slots s = .ok encoded u at ret
    cases ret
    by_cases cap : NU8ParallelWire.admit limits.requestBytes 0
        ((slots.filterMap fun x => x.packet.map fun q => (x.job,q)).map Prod.snd) = true <;>
      simp only [cap,↓reduceIte] at ran
    · cases pool
      case' some pool =>
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        obtain ⟨replies,_,_,ran⟩ := returned_bind ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        cases replies
        case' error => cases ran
      all_goals
        obtain ⟨parallel,_,_,ran⟩ := returned_bind ran
        obtain ⟨ended,_,iterated,rest⟩ := returned_bind ran
        suffices reached : (∃ err, ended.1 = some (.error err)) ∨
            ended.1 = none ∧ Collected keys session p (slots.map fun x => (x.job,x.position))
              ended.2.2.2.1.toList by
          rcases reached with ⟨err,closed⟩ | ⟨clear,source⟩
          · simp only [closed] at rest
            cases rest
          · simp only [clear] at rest
            split at rest
            · cases rest
              exact source
            · cases rest
        suffices spine : Resume keys session p slots (none,parallel,0,#[],#[]) ended by
          rcases spine with refused | ⟨clear,answers,arr,reached⟩
          · exact .inl refused
          · exact .inr ⟨clear,by simpa only [arr,Array.toList_empty,List.nil_append] using reached⟩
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
          · simp only [sapling,↓reduceIte]
            exact pureReturn ⟨_,rfl⟩
        | some q =>
          have notSapling : slot.job.pool ≠ .sapling := by
            intro eq
            rw [shaped.2 slot mem eq] at packet
            contradiction
          cases present : old.2.1
          case' none => refine through ?_; intro packet _ _
          case' some pending =>
            cases pending
            case' nil => exact pureReturn ⟨_,rfl⟩
            case' cons packet pending => refine pass ?_
          all_goals
            split
            · exact pureReturn ⟨_,rfl⟩
            · refine through ?_; intro _ _ _
              split
              · refine pass ?_
                refine through ?_; intro decision _ _
                cases decision with
                | error f => exact pureReturn ⟨f,rfl⟩
                | ok value =>
                  exact pureReturn ⟨_,rfl,rfl,fun pool => False.elim (notSapling pool)⟩
              · exact pureReturn ⟨_,rfl⟩
              · exact pureReturn ⟨_,rfl⟩
    · cases ran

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
