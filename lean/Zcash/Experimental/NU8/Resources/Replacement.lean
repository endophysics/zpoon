module

public import Zcash.Experimental.NU8.Resources.Nomination

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Replacement
open Selection Attempt

/-- The historical actor is opaque. We count its invocations and source
bytes, not its internal work. Every activation and modern invocation uses
`validateM` at the precise generation and parent selected by `checkM`. -/
structure Host (m : Acceptance.Meaning) where
  historical : Nat → Zcash.Chain.Historical.Branch.Checker Id
  backend : Nat → Acceptance.Scope → Acceptance.Backend Id
  send : ∀ session q, (backend session q).send = Acceptance.Digest.send m.sha

variable {m : Acceptance.Meaning}

def Host.validators (v : Host m) : Validators Id :=
  ⟨v.historical,fun s q => Acceptance.validateM (v.backend s q) q⟩

def Host.metered (v : Host m) : Validators Id :=
  ⟨v.historical,fun s q => (Attempt.run m.sha (v.backend s q) q).result⟩

theorem Host.erases (v : Host m) : v.metered = v.validators := by
  have eq := funext fun s => funext (fun q => Attempt.erases (q := q) (v.send s q))
  exact congrArg (Validators.mk v.historical) eq

def dispatch (c : Controller) (x : Request) (modern : Cost) : Cost :=
  match route c.active.image with
  | .error _ => zero
  | .ok .historical => fun i => match i with
    | .historicalChecks => 1 | .sourceBytes => x.block.source.raw.size | _ => 0
  | .ok .activation | .ok .modern => if x.block.receipts.isEmpty then modern else zero

def price (v : Host m) (c : Controller) (x : Request) :=
  let q := modernScope c x
  dispatch c x (Attempt.run m.sha (v.backend c.session q) q).spent

abbrev Parent := Controller × Option Policy.Prepared

def allowance (m : Acceptance.Meaning) (c : Controller) (x : Request) (src : Option Policy.Prepared) :=
  dispatch c x (Attempt.budget m.sha (modernScope c x) src)

/-- One source projection per original suffix occurrence. Only a *successful*
edge demands a projection at the child. Failure does not require the rest
of the branch to be valid or even decodable. -/
inductive Evolves (v : Host m) : Controller → List Request → List Parent → Prop where
  | nil : Evolves v c [] []
  | cons {c : Controller} {x : Request} {xs : List Request} {src : Option Policy.Prepared} {rest : List Parent}
      (sizes : rest.length = xs.length)
      (domain : ∀ lane, route c.active.image = .ok lane → lane ≠ .historical →
        x.block.receipts.isEmpty = true →
        Attempt.Domain m (v.backend c.session (modernScope c x)) (modernScope c x) src)
      (tail : ∀ ok, checkM v.validators c x = Except.ok ok → Evolves v (install ok) xs rest) :
      Evolves v c (x :: xs) ((c,src) :: rest)

def budget (v : Host m) : List Request → List Parent → Cost
  | x :: xs, (c,src) :: rest => add (allowance m c x src) (budget v xs rest)
  | _, _ => zero

def rebuild (v : Host m) (c : Controller) (n : Nat) : List Request → Except Stop Controller × Cost
  | [] => (.ok c,zero)
  | x :: xs =>
    let one := price v c x
    match checkM v.metered c x with
    | .error e => (.error ⟨e,n,c.generation⟩,one)
    | .ok ok => let r := rebuild v (install ok) (n+1) xs; (r.1,add one r.2)

theorem rebuild_erases (v : Host m) (c : Controller) (n : Nat) (xs : List Request) :
    (rebuild v c n xs).1 = rebuildM v.validators c n xs := by
  induction xs generalizing c n with
  | nil => rfl
  | cons x xs ih =>
    rw [rebuild,v.erases]
    cases h : checkM v.validators c x <;>
      simp only [rebuildM,Zcash.Chain.Retained.rebuildM,h,bind,pure,ih]

theorem rebuild_bound {v : Host m} {c xs parents} (source : Evolves v c xs parents) (n : Nat) :
    Below (rebuild v c n xs).2 (budget v xs parents) := by
  induction source generalizing n with
  | nil => exact fun _ => Nat.le_refl _
  | @cons c x xs src rest sizes domain tail ih =>
    have head : Below (price v c x) (allowance m c x src) := by
      simp only [price,allowance,dispatch]
      cases h : route c.active.image with
      | error => exact fun _ => Nat.le_refl _
      | ok lane =>
        cases lane with
        | historical => exact fun _ => Nat.le_refl _
        | activation | modern =>
          cases e : x.block.receipts.isEmpty with
          | false => exact fun _ => Nat.le_refl _
          | true => exact Attempt.bound (domain _ h (by decide) e)
    rw [rebuild,v.erases,budget]
    cases h : checkM v.validators c x with
    | error => exact fun i => Nat.le_trans (head i) (Nat.le_add_right ..)
    | ok ok => exact plus head (ih ok h (n+1))

/-- The nomination and ticket comparisons do not run the validator. A
failed pop is a visited handle and retires the generation without a rebuild. -/
def unwind (c : Controller) (p : Path) : List Nat → Except Refusal Path × Nat
  | [] => (.ok p,0)
  | k :: ks => match pop c.session c.generation p k with
    | .error e => (.error e,1)
    | .ok path => let r := unwind c path ks; (r.1,r.2+1)

theorem unwind_sound (c : Controller) (p : Path) (ks : List Nat) :
    (unwind c p ks).1 = rewind c.session c.generation p ks ∧ (unwind c p ks).2 ≤ ks.length := by
  induction ks generalizing p with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons k ks ih =>
    cases h : pop c.session c.generation p k with
    | error => simp [unwind,rewind,h]
    | ok path =>
      have next := ih path
      simp only [unwind,rewind,Zcash.Chain.Retained.rewind,h,List.length_cons]
      exact ⟨next.1,Nat.add_le_add_right next.2 1⟩

def ticketReads (a b : Ticket) :=
  (WalkCompare.compare a.root b.root).elements + (WalkCompare.compare a.active b.active).elements +
  (WalkCompare.compare a.selected b.selected).elements

def administrative (s : Book) (comparisons reads popped clean : Nat) : Cost
  | .pathComparisons => comparisons
  | .tickets => reads
  | .handleVisits => popped
  | .cleanup => clean
  | .publicationsObserved => 1
  | .comparisonBitsReserved => (comparisons + reads + popped + 1) *
    (1 + (s.tips.map fun t => t.path.image.work.log2 + t.rank.log2 +
      (t.path.frames.map fun f => 8 * f.request.block.source.raw.size).sum).sum +
      8 * (s.current.active.frames.map fun f => f.request.block.source.raw.size).sum)
  | _ => 0

def selected (s : Book) (key : Ticket) :=
  match nominate s with
  | .error _ => none
  | .ok t => if key = ticket s t then some t else none

def Sources (v : Host m) (s : Book) (key : Ticket) (parents : List Parent) :=
  ∀ t, selected s key = some t → ∀ base,
    rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) = .ok base →
    Evolves v ⟨base,s.current.generation,s.current.session⟩ (replacement s.current.active t.path) parents

def execute (v : Host m) (s : Book) (key : Ticket) : Result × Cost :=
  let rank := Nomination.run s
  match rank.1 with
  | .error _ => (⟨s,.stale,0⟩,administrative s rank.2 0 0 0)
  | .ok t =>
    let reads := ticketReads key (ticket s t)
    if key = ticket s t then
      let a := s.current.active
      let xs := replacement a t.path
      let back := unwind s.current a (handles a t.path)
      match back.1 with
      | .error e => (Selection.finish s t ⟨retire s.current,some e,0⟩,administrative s rank.2 reads back.2 1)
      | .ok base =>
        let r := rebuild v ⟨base,s.current.generation,s.current.session⟩ 0 xs
        let outcome := settle s.current xs.length r.1
        (Selection.finish s t outcome,add (administrative s rank.2 reads back.2 (outcome.progress + 1)) r.2)
    else (⟨s,.stale,0⟩,administrative s rank.2 reads 0 0)

def ceiling (v : Host m) (s : Book) (key : Ticket) (parents : List Parent) : Cost :=
  let xs := match selected s key with | some t => replacement s.current.active t.path | none => []
  add (administrative s (Nomination.budget s) (key.root.length + key.active.length + key.selected.length)
    s.current.active.frames.length (xs.length + 1)) (budget v xs parents)

theorem erases (v : Host m) (s : Book) (key : Ticket) :
    (execute v s key).1 = publishM v.validators s key := by
  simp only [execute,(Nomination.sound s).1,publishM,bind,pure,switchM,Zcash.Chain.Retained.switchM,
    (unwind_sound ..).1,rebuild_erases]
  cases nominate s with
  | error => rfl
  | ok t =>
    by_cases valid : key = ticket s t
    · simp only [valid,↓reduceIte]
      cases rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) <;> rfl
    · simp [valid]

theorem progress (v : Host m) (c start : Controller) (xs : List Request) :
    (settle start xs.length (rebuild v c 0 xs).1).progress ≤ xs.length := by
  have h : ∀ n c stop, (rebuild v c n xs).1 = Except.error stop → stop.progress ≤ n + xs.length := by
    induction xs with
    | nil => intro n c stop e; cases e
    | cons x xs ih =>
      intro n p stop e
      rw [rebuild] at e
      cases step : checkM v.metered p x with
      | error => simp [step] at e; subst stop; simp
      | ok ok =>
        simp only [step] at e
        have := ih (n+1) (install ok) stop e
        rw [List.length_cons]; omega
  cases r : (rebuild v c 0 xs).1 with
  | error stop => simpa [settle] using h 0 c stop r
  | ok => exact Nat.le_refl _

private theorem admin_le {s : Book} {a b d e f g h i : Nat} (ha : a ≤ b) (hd : d ≤ e) (hf : f ≤ g) (hh : h ≤ i) :
    Below (administrative s a d f h) (administrative s b e g i) := by
  intro u
  cases u <;> simp only [administrative] <;> first | exact Nat.le_refl _ | omega | apply Nat.mul_le_mul_right; omega

theorem bound {v : Host m} {s key parents} (source : Sources v s key parents) :
    Below (execute v s key).2 (ceiling v s key parents) := by
  obtain ⟨eq,n⟩ := Nomination.sound s
  simp only [execute,eq,ceiling]
  cases nom : nominate s with
  | error =>
    intro i
    exact Nat.le_trans (admin_le n (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) i) (Nat.le_add_right ..)
  | ok t =>
    have reads := Nat.add_le_add (Nat.add_le_add (WalkCompare.compare_bounds key.root (ticket s t).root).2.2.1
      (WalkCompare.compare_bounds key.active (ticket s t).active).2.2.1)
      (WalkCompare.compare_bounds key.selected (ticket s t).selected).2.2.1
    by_cases valid : key = ticket s t
    · have choice : selected s key = some t := by simp [selected,nom,valid]
      simp only [ite_eq_left valid,choice]
      obtain ⟨back,visits⟩ := unwind_sound s.current s.current.active (handles s.current.active t.path)
      have popBound := Nat.le_trans visits (SelectionCost.geometry s.current.active t.path).1
      rw [back]
      cases undo : rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) with
      | error =>
        intro i
        exact Nat.le_trans (admin_le n reads popBound (Nat.le_add_left _ _) i) (Nat.le_add_right ..)
      | ok base =>
        exact plus (admin_le n reads popBound (Nat.add_le_add_right (progress v _ _ _) 1))
          (rebuild_bound (source t choice base undo) 0)
    · simp only [ite_eq_right valid]
      intro i
      exact Nat.le_trans (admin_le n reads (Nat.zero_le _) (Nat.zero_le _) i) (Nat.le_add_right ..)

/-- The result projection includes generation retirement, failed private
progress and atomic publication. Price only the original selected suffix. -/
theorem replacement_bound {v : Host m} {s key parents} (source : Sources v s key parents) :
    (execute v s key).1 = publishM v.validators s key ∧
    ∀ axis, (execute v s key).2 axis ≤ ceiling v s key parents axis :=
  ⟨erases ..,bound source⟩

end Zcash.Experimental.NU8.Resources.Replacement
