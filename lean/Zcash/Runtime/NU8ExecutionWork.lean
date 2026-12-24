module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Experimental.NU8.Resources.PreparationWork
public import Zcash.Experimental.NU8.Resources.Replacement
public import Zcash.Runtime.NU8DriverReplies

@[expose] public section

namespace Zcash.Runtime.NU8ExecutionWork
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Resources Acceptance

/-- The token at the reached demand, not a purported trace, number of passes
or per-provider quota. Distinct private parents can use different worlds. -/
structure Context where
  providers : NU8Acceptance.Providers
  session : Nat
  log : NU8DriverWork.Log
  world : NU8CostIO.World

def reply (u : Context) (c : Economics.Candidate) (plan : MixedShielded.Plan) : Except Failure Answers :=
  match NU8DriverWork.production u.providers u.session u.log c plan u.world with
  | .error .. => .error (.operational "native exchange")
  | .ok r _ => r

@[no_expose] def preparation (m : Meaning) (q : Scope) : PreparationWork.Run Failure Economics.Candidate :=
  PreparationWork.chain (PreparationWork.lift (admit q)) fun _ => PreparationWork.run (Digest.send m.sha) q

private theorem preparation_erases (m q) : (preparation m q).result =
    (admit q).bind (fun _ => (Attempt.prepare m.sha q).result) := by
  simp only [preparation,PreparationWork.chain_result,PreparationWork.lift,(PreparationWork.bound ..).1,
    Attempt.prepare,ResolutionRoute.erases]

def demand (m : Meaning) (b : Backend Id) (q : Scope) : Option (Economics.Candidate × Acceptance.Work) := do
  let c ← (preparation m q).result.toOption
  let w ← (Attempt.beginStage b q c).result.toOption
  return (c,w)

/-- The Id observation agrees with the production collector at its actual
input. The only primitive assumption is successful historical hash/verify
reply association and width. No successful call, VM trace or bound premise. -/
def Linked (u : Context) (m : Meaning) (b : Backend Id) (q : Scope) : Prop :=
  ∀ c w, demand m b q = some (c,w) →
    NU8LegacyWork.Associated u.providers.scripts.legacy ∧
    b.build = u.providers.scripts.pq.identity ∧ b.collect c w.plan = reply u c w.plan

def execution (u : Context) (m : Meaning) (c : Economics.Candidate) (w : Acceptance.Work) :=
  NU8DriverWork.post m.transparent.script u.providers u.session u.log c w

/-- Classifying a raised IO error does not lose its prefix. A collected
semantic error is not turned into a successful authorization. -/
def outcome (u : Context) (m : Meaning) (c : Economics.Candidate) (w : Acceptance.Work) : Except Failure Authorized :=
  match (execution u m c w).code u.world with
  | .error .. => .error (.operational "native exchange")
  | .ok r _ => r

private theorem bind_world (x : IO α) (next : α → IO β) (s : NU8CostIO.World) :
    (x >>= next) s = match x s with
    | .error e w => .error e w
    | .ok v w => next v w := by
  change EST.bind x next s = _
  unfold EST.bind
  cases x s <;> rfl

theorem outcome_eq {u m b q c w} (linked : Linked u m b q) (h : demand m b q = some (c,w)) :
    outcome u m c w = (b.collect c w.plan).bind (authorize b.build c w) := by
  obtain ⟨_,build,returned⟩ := linked c w h
  unfold outcome execution
  rw [NU8DriverWork.post_erases,build,returned]
  unfold reply
  rw [bind_world]
  cases NU8DriverWork.production u.providers u.session u.log c w.plan u.world with
  | error => rfl
  | ok r => cases r <;> rfl

inductive Axis where
  | prepare (unit : PreparationWork.Axis)
  | script (unit : NU8CostIO.Axis)

abbrev Cost := Axis → Nat
def zero : Cost := fun _ => 0
def Below (a b : Cost) := ∀ i, a i ≤ b i
def add (a b : Cost) : Cost := fun i => a i + b i
def combine (a : PreparationWork.Cost) (b : NU8CostIO.Cost) : Cost
  | .prepare i => a i
  | .script i => b i

def Run (u : Context) (m : Meaning) (b : Backend Id) (q : Scope) (n : Cost) : Prop :=
  ∃ localWork, n = combine (preparation m q).spent localWork ∧
    match demand m b q with
    | none => localWork = NU8CostIO.zero
    | some (c,w) => (execution u m c w).spent u.world localWork ∧
      outcome u m c w = (b.collect c w.plan).bind (authorize b.build c w) ∧
      localWork (.entries .authorize) =
        NU8DriverReplies.authorizationEntries u.providers u.session u.log c w.plan u.world

def budget (m : Meaning) (q : Scope) (src : Option Policy.Prepared) : Cost :=
  combine (preparation m q).ceiling ((src.map NU8DriverWork.total).getD NU8CostIO.zero)

theorem source_at_demand {m b q src c w} (d : Attempt.Domain m b q src)
    (h : demand m b q = some (c,w)) : src = some c.prepared := by
  unfold demand at h
  rw [preparation_erases] at h
  cases a : admit q with
  | error => simp [a,Except.bind,Except.toOption] at h
  | ok =>
    cases step : Economics.staged (Digest.send m.sha) q with
    | error => simp [a,Except.bind,Attempt.prepare,ResolutionRoute.erases,step,Except.toOption] at h
    | ok candidate =>
      cases hs : (Attempt.beginStage b q candidate).result <;>
        simp [a,Except.bind,Attempt.prepare,ResolutionRoute.erases,step,Except.toOption,hs] at h
      obtain ⟨rfl,rfl⟩ := h
      exact d.projection candidate step

theorem run_bound {u m b q src} (d : Attempt.Domain m b q src) (linked : Linked u m b q) :
    ∃ n, Run u m b q n ∧ Below n (budget m q src) := by
  cases h : demand m b q with
  | none =>
    refine ⟨_,⟨NU8CostIO.zero,rfl,by rw [h]⟩,?_⟩
    intro i
    cases i with
    | prepare k => exact (preparation m q).bound k
    | script => exact Nat.zero_le _
  | some pair =>
    obtain ⟨c,w⟩ := pair
    obtain ⟨cost,walk,cap,entries⟩ := NU8DriverReplies.post_bound m.transparent.script u.providers
      (linked c w h).1 u.session u.log c w u.world
    refine ⟨_,⟨cost,rfl,by rw [h]; exact ⟨walk,outcome_eq linked h,entries⟩⟩,?_⟩
    rw [source_at_demand d h]
    intro i
    cases i with
    | prepare k => exact (preparation m q).bound k
    | script k => exact cap k

/-- Two distinct inequalities. The first is the existing reservation
vector. The second follows the reached local owners, with no supplied run. -/
theorem attempt_bound {u m b q src} (d : Attempt.Domain m b q src) (linked : Linked u m b q) :
    (Attempt.run m.sha b q).result = validateM (m := Id) b q ∧
    Attempt.Below (Attempt.run m.sha b q).spent (Attempt.budget m.sha q src) ∧
    ∃ n, Run u m b q n ∧ Below n (budget m q src) :=
  ⟨Attempt.erases d.send,Attempt.bound d,run_bound d linked⟩

open Selection
variable {m : Meaning}

abbrev Contexts := (session : Nat) → Scope → {u : Context // u.session = session}

def active (c : Controller) (x : Selection.Request) : Bool :=
  match route c.active.image with
  | .ok .activation | .ok .modern => x.block.receipts.isEmpty
  | _ => false

def Edge (us : Contexts) (v : Replacement.Host m) (c : Controller) (x : Selection.Request) (n : Cost) : Prop :=
  if active c x then
    let q := modernScope c x
    Run (us c.session q).val m (v.backend c.session q) q n
  else n = zero

def edgeLimit (m : Meaning) (c : Controller) (x : Selection.Request) (src : Option Policy.Prepared) :=
  if active c x then budget m (modernScope c x) src else zero

/-- Demand-local: an unsuccessful `checkM` never asks for IO identities
or a private parent at an unvisited successor. -/
def Connected (us : Contexts) (v : Replacement.Host m) (c : Controller) : List Selection.Request → Prop
  | [] => True
  | x :: xs => (active c x = true →
      Linked (us c.session (modernScope c x)).val m (v.backend c.session (modernScope c x)) (modernScope c x)) ∧
    ∀ ok, checkM v.validators c x = .ok ok → Connected us v (install ok) xs

def Branch (us : Contexts) (v : Replacement.Host m) (c : Controller) : List Selection.Request → Cost → Prop
  | [], n => n = zero
  | x :: xs, n => ∃ first, Edge us v c x first ∧
    match checkM v.validators c x with
    | .error _ => n = first
    | .ok ok => ∃ rest, Branch us v (install ok) xs rest ∧ n = add first rest

def ceiling (m : Meaning) : List Selection.Request → List Replacement.Parent → Cost
  | x :: xs, (c,src) :: rest => add (edgeLimit m c x src) (ceiling m xs rest)
  | _, _ => zero

theorem branch_bound {us} {v : Replacement.Host m} {c xs parents}
    (source : Replacement.Evolves v c xs parents) (linked : Connected us v c xs) :
    ∃ n, Branch us v c xs n ∧ Below n (ceiling m xs parents) := by
  induction source with
  | nil => exact ⟨zero,rfl,fun _ => Nat.le_refl _⟩
  | @cons c x xs src rest _ domain _ ih =>
    rw [Connected] at linked
    have first : ∃ n, Edge us v c x n ∧ Below n (edgeLimit m c x src) := by
      unfold Edge edgeLimit
      by_cases yes : active c x = true
      · simp only [yes,↓reduceIte]
        apply run_bound _ (linked.1 yes)
        unfold active at yes
        cases h : route c.active.image with
        | error => simp [h] at yes
        | ok lane =>
          cases lane with
          | historical => simp [h] at yes
          | activation | modern => exact domain _ h (by decide) (by simpa only [h] using yes)
      · simp only [yes]
        exact ⟨zero,rfl,fun _ => Nat.le_refl _⟩
    obtain ⟨n,entered,head⟩ := first
    rw [ceiling]
    cases h : checkM v.validators c x with
    | error =>
      refine ⟨n,?_,fun i => Nat.le_trans (head i) (Nat.le_add_right ..)⟩
      rw [Branch,h]; exact ⟨n,entered,rfl⟩
    | ok ok =>
      obtain ⟨k,run,tail⟩ := ih ok h (linked.2 ok h)
      refine ⟨add n k,?_,fun i => Nat.add_le_add (head i) (tail i)⟩
      rw [Branch,h]; exact ⟨n,entered,k,run,rfl⟩

def LinkedSuffix (us : Contexts) (v : Replacement.Host m) (s : Book) (key : Ticket) :=
  ∀ t, Replacement.selected s key = some t → ∀ base,
    rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) = .ok base →
    Connected us v ⟨base,s.current.generation,s.current.session⟩ (replacement s.current.active t.path)

def Suffix (us : Contexts) (v : Replacement.Host m) (s : Book) (key : Ticket) (n : Cost) : Prop :=
  match Replacement.selected s key with
  | none => n = zero
  | some t => match rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) with
    | .error _ => n = zero
    | .ok base => Branch us v ⟨base,s.current.generation,s.current.session⟩ (replacement s.current.active t.path) n

def suffixLimit (m : Meaning) (s : Book) (key : Ticket) (parents : List Replacement.Parent) :=
  match Replacement.selected s key with
  | none => zero
  | some t => ceiling m (replacement s.current.active t.path) parents

theorem replacement_bound {us} {v : Replacement.Host m} {s key parents}
    (source : Replacement.Sources v s key parents) (linked : LinkedSuffix us v s key) :
    (Replacement.execute v s key).1 = publishM v.validators s key ∧
    Attempt.Below (Replacement.execute v s key).2 (Replacement.ceiling v s key parents) ∧
    ∃ n, Suffix us v s key n ∧ Below n (suffixLimit m s key parents) := by
  refine ⟨Replacement.erases ..,Replacement.bound source,?_⟩
  unfold Suffix suffixLimit
  cases h : Replacement.selected s key with
  | none => exact ⟨zero,rfl,fun _ => Nat.le_refl _⟩
  | some t =>
    dsimp only
    cases e : rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) with
    | error => exact ⟨zero,rfl,fun _ => Nat.zero_le _⟩
    | ok base => exact branch_bound (source t h base e) (linked t h base e)

end Zcash.Runtime.NU8ExecutionWork
