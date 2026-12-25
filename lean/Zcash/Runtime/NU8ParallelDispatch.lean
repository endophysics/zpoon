module

public import Init.System.IO
import Init.Data.List.Nat.Range
import all Init.System.ST

public section

namespace Zcash.Runtime.NU8ParallelDispatch

abbrev World := ST.Internal.Void IO.RealWorld

/-- The only executable inputs to the wave driver. The handle is privately
indexed by the controller's actual slot and source job, not by a reply echo. -/
structure Driver (α ρ σ : Type) where
  Handle : Nat → α → Type
  launch (slot : Nat) (job : α) : BaseIO (Handle slot job)
  wait {slot : Nat} {job : α} : Handle slot job → BaseIO ρ
  observe {slot : Nat} {job : α} : Handle slot job → ρ → Bool → BaseIO Unit
  push : σ → ρ → σ
  closed : σ → Bool

structure Flight (d : Driver α ρ σ) where
  slot : Nat
  job : α
  handle : d.Handle slot job

private structure Packet (d : Driver α ρ σ) (width : Nat) (jobs : List α) where
  flights : List (Flight d)
  pending : List α
  next : Nat
  le : pending.length ≤ jobs.length
  lt : 0 < width → jobs ≠ [] → pending.length < jobs.length

private def issue (d : Driver α ρ σ) (first : Nat) (width : Nat) (jobs : List α) :
    BaseIO (Packet d width jobs) :=
  match width, jobs with
  | 0, js => pure ⟨[],js,first,Nat.le_refl _,by omega⟩
  | _ + 1, [] => pure ⟨[],[],first,Nat.le_refl _,by simp⟩
  | k + 1, j :: js => do
    let h ← d.launch first j
    let p ← issue d (first + 1) k js
    return ⟨⟨first,j,h⟩ :: p.flights,p.pending,p.next,by have := p.le; simp; omega,
      by have := p.le; simp; omega⟩

private def drain (d : Driver α ρ σ) (state : σ) (fs : List (Flight d)) : BaseIO σ :=
  match fs with
  | [] => pure state
  | f :: rest => do
    let r ← d.wait f.handle
    d.observe f.handle r (d.closed state)
    drain d (d.push state r) rest

/-- `extra + 1` is the width. The only jobs in flight belong to the current
wave; the original source list is borrowed and its suffix is never enqueued.
The width and size proofs are erased; no event ledger is allocated at runtime. -/
def run (d : Driver α ρ σ) (extra : Nat) (first : Nat) (jobs : List α) (state : σ) : BaseIO σ :=
  match jobs with
  | [] => pure state
  | j :: js =>
    if d.closed state then pure state else do
      let p ← issue d first (extra + 1) (j :: js)
      let next ← drain d state p.flights
      run d extra p.next p.pending next
termination_by jobs.length
decreasing_by exact p.lt (Nat.zero_lt_succ _) (List.cons_ne_nil _ _)

structure Event (α ρ : Type) where
  slot : Nat
  job : α
  reply : ρ
  speculative : Bool

/-- Exact world-linked launches. Reaching width zero leaves all remaining
source jobs unissued; exhausting the source can leave unused width. -/
inductive Issued (d : Driver α ρ σ) : Nat → Nat → List α → World →
    List (Flight d) → List α → Nat → World → Prop where
  | full : Issued d 0 first jobs s [] jobs first s
  | empty : Issued d (k + 1) first [] s [] [] first s
  | cons (here : d.launch first j s = ⟨h,u⟩)
      (rest : Issued d k (first + 1) js u fs pending next t) :
      Issued d (k + 1) first (j :: js) s (⟨first,j,h⟩ :: fs) pending next t

/-- Every flight is waited on and recorded once, even when the semantic fold
has closed. The observer receives the *pre-event* cut as its retirement flag. -/
inductive Joined (d : Driver α ρ σ) : List (Flight d) → σ → World →
    List (Event α ρ) → σ → World → Prop where
  | nil : Joined d [] state s [] state s
  | cons (got : d.wait f.handle s = ⟨r,u⟩)
      (wrote : d.observe f.handle r (d.closed state) u = ⟨(),v⟩)
      (rest : Joined d fs (d.push state r) v es final t) :
      Joined d (f :: fs) state s (⟨f.slot,f.job,r,d.closed state⟩ :: es) final t

/-- The phase ordering is part of the relation: all launches in a wave come
before any join, and no new wave starts until every flight has been drained. -/
inductive Executed (d : Driver α ρ σ) (extra : Nat) : Nat → List α → σ → World →
    List (List (Event α ρ)) → σ → World → Prop where
  | empty : Executed d extra first [] state s [] state s
  | closed (stop : d.closed state = true) : Executed d extra first jobs state s [] state s
  | wave (openCut : d.closed state = false)
      (sent : Issued d (extra + 1) first (j :: js) s fs pending next p)
      (got : Joined d fs state p es middle q)
      (more : Executed d extra next pending middle q waves final t) :
      Executed d extra first (j :: js) state s (es :: waves) final t

private theorem bind_eq (x : BaseIO α) (f : α → BaseIO β) {s a u} (h : x s = ⟨a,u⟩) :
    (x >>= f) s = f a u := by
  change ST.bind x f s = _
  simp only [ST.bind,h]

private theorem issue_records (d : Driver α ρ σ) {width first jobs s p t}
    (ran : issue d first width jobs s = ⟨p,t⟩) :
    Issued d width first jobs s p.flights p.pending p.next t := by
  induction width generalizing first jobs s t with
  | zero =>
    simp only [issue] at ran
    cases ran
    exact .full
  | succ k ih =>
    cases jobs with
    | nil =>
      simp only [issue] at ran
      cases ran
      exact .empty
    | cons j js =>
      simp only [issue] at ran
      cases h_eq : d.launch first j s with
      | mk h u =>
        rw [bind_eq _ _ h_eq] at ran
        cases p_eq : issue d (first + 1) k js u with
        | mk packet v =>
          rw [bind_eq _ _ p_eq] at ran
          cases ran
          exact .cons h_eq (ih p_eq)

private theorem drain_records (d : Driver α ρ σ) {fs state s final t}
    (ran : drain d state fs s = ⟨final,t⟩) : ∃ es, Joined d fs state s es final t := by
  induction fs generalizing state s with
  | nil =>
    simp only [drain] at ran
    cases ran
    exact ⟨[],.nil⟩
  | cons f fs ih =>
    simp only [drain] at ran
    cases h : d.wait f.handle s with
    | mk r u =>
      rw [bind_eq _ _ h] at ran
      cases g : d.observe f.handle r (d.closed state) u with
      | mk value v =>
        cases value
        rw [bind_eq _ _ g] at ran
        obtain ⟨es,rest⟩ := ih ran
        exact ⟨_,.cons h g rest⟩

/-- Extract the whole physical ledger from an equation of the executable
loop, not from assumptions about its order, completeness or reduction. -/
theorem run_records (d : Driver α ρ σ) (extra : Nat) {first jobs state s final t}
    (ran : run d extra first jobs state s = ⟨final,t⟩) :
    ∃ waves, Executed d extra first jobs state s waves final t := by
  rw [run.eq_def] at ran
  cases source : jobs with
  | nil =>
    rw [source] at ran
    cases ran
    exact ⟨[],.empty⟩
  | cons j js =>
    rw [source] at ran
    by_cases stop : d.closed state = true
    · simp only [stop, ite_true] at ran
      cases ran
      exact ⟨[],.closed stop⟩
    · have openCut : d.closed state = false := Bool.eq_false_iff.mpr stop
      simp only [openCut, Bool.false_eq_true, ↓reduceIte] at ran
      cases sent : issue d first (extra + 1) (j :: js) s with
      | mk packet p =>
        rw [bind_eq _ _ sent] at ran
        cases got : drain d state packet.flights p with
        | mk middle q =>
          rw [bind_eq _ _ got] at ran
          obtain ⟨es,joined⟩ := drain_records d got
          obtain ⟨waves,more⟩ := run_records d extra ran
          exact ⟨es :: waves,.wave openCut (issue_records d sent) joined more⟩
termination_by jobs.length
decreasing_by simpa only [source] using packet.lt (Nat.zero_lt_succ _) (List.cons_ne_nil _ _)

variable {α ρ σ : Type} {d : Driver α ρ σ}

private structure Layout (first width : Nat) (jobs : List α) (fs : List (Flight d))
    (pending : List α) (next : Nat) : Prop where
  source : jobs = fs.map Flight.job ++ pending
  slots : fs.map Flight.slot = List.range' first fs.length
  width : fs.length = min width jobs.length
  next : next = first + fs.length

private theorem Issued.layout (h : Issued d width first jobs s fs pending next t) :
    Layout first width jobs fs pending next := by
  induction h with
  | full => exact ⟨rfl,rfl,rfl,(Nat.add_zero _).symm⟩
  | empty => exact ⟨rfl,rfl,(Nat.min_zero _).symm,(Nat.add_zero _).symm⟩
  | cons _ _ ih =>
    constructor
    · simp [← ih.source]
    · simp only [List.map_cons, List.length_cons, List.range'_succ, ← ih.slots]
    · simp only [List.length_cons, ih.width]
      omega
    · simp only [List.length_cons, ih.next, Nat.add_assoc, Nat.add_comm 1]

theorem Issued.exact_width (h : Issued d width first jobs s fs pending next t) :
    fs.length = min width jobs.length := h.layout.width

private theorem Issued.actual (h : Issued d width first jobs s fs pending next t) {f}
    (mem : f ∈ fs) : ∃ s u, d.launch f.slot f.job s = ⟨f.handle,u⟩ := by
  induction h with
  | full | empty => cases mem
  | cons here _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,here⟩
    · exact ih later

/-- Only per-handle behavior is supplied to the ledger proof. -/
@[expose] def Authentic (d : Driver α ρ σ) (P : α → ρ → Prop) : Prop :=
  ∀ (f : Flight d) s u v t r, d.launch f.slot f.job s = ⟨f.handle,u⟩ →
    d.wait f.handle v = ⟨r,t⟩ → P f.job r

private theorem Joined.account (h : Joined d fs state s es final t) :
    es.map Event.job = fs.map Flight.job ∧ es.map Event.slot = fs.map Flight.slot ∧
    final = es.foldl (fun c e => d.push c e.reply) state := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ _ _ ih => simp [ih.1,ih.2.1,ih.2.2]

theorem Joined.exact_count (h : Joined d fs state s es final t) : es.length = fs.length := by
  simpa only [List.length_map] using congrArg List.length h.account.2.1

private theorem Joined.actual (h : Joined d fs state s es final t) (auth : Authentic d P)
    (launches : ∀ f ∈ fs, ∃ s u, d.launch f.slot f.job s = ⟨f.handle,u⟩) :
    ∀ e ∈ es, P e.job e.reply := by
  induction h with
  | nil => simp
  | cons got _ _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨_,_,launched⟩ := launches _ (List.mem_cons_self ..)
      exact auth _ _ _ _ _ _ launched got
    · exact ih (fun f mem => launches f (List.mem_cons_of_mem _ mem)) e later

/-- Event retirement is determined by the cut *before* each source slot. -/
def Flagged (d : Driver α ρ σ) (state : σ) : List (Event α ρ) → Prop
  | [] => True
  | e :: es => e.speculative = d.closed state ∧ Flagged d (d.push state e.reply) es

theorem Flagged.at_index {es : List (Event α ρ)} (h : Flagged d state es)
    {i : Nat} {e} (row : es[i]? = some e) :
    e.speculative = d.closed ((es.take i).foldl (fun c e => d.push c e.reply) state) := by
  induction es generalizing state i with
  | nil => simp at row
  | cons head tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at row
      cases row
      exact h.1
    | succ i => exact ih h.2 row

private theorem Joined.flagged (h : Joined d fs state s es final t) : Flagged d state es := by
  induction h with
  | nil => trivial
  | cons _ _ _ ih => exact ⟨rfl,ih⟩

private theorem flagged_append {es tail : List (Event α ρ)}
    (head : Flagged d state es)
    (tailFlags : Flagged d (es.foldl (fun c e => d.push c e.reply) state) tail) :
    Flagged d state (es ++ tail) := by
  induction es generalizing state with
  | nil => exact tailFlags
  | cons e es ih => exact ⟨head.1,ih head.2 tailFlags⟩

/-- Pure consequences of the exact effect ledger: the contiguous source
prefix and unique slots are not input assumptions. -/
structure Summary (d : Driver α ρ σ) (width first : Nat) (jobs : List α)
    (state : σ) (waves : List (List (Event α ρ))) (final : σ) (P : α → ρ → Prop) : Prop where
  source : ∃ pending, jobs = waves.flatten.map Event.job ++ pending ∧
    (pending = [] ∨ d.closed final = true)
  slots : waves.flatten.map Event.slot = List.range' first waves.flatten.length
  fold : final = waves.flatten.foldl (fun c e => d.push c e.reply) state
  flagged : Flagged d state waves.flatten
  width : ∀ es ∈ waves, 0 < es.length ∧ es.length ≤ width
  authentic : ∀ e ∈ waves.flatten, P e.job e.reply

theorem Summary.unique {width first : Nat} (h : Summary d width first jobs state waves final P) :
    (waves.flatten.map Event.slot).Nodup := by
  rw [h.slots]
  exact List.nodup_range'

theorem Executed.summarize (actual : Executed d extra first jobs state s waves final t)
    (auth : Authentic d P) : Summary d (extra + 1) first jobs state waves final P := by
  induction actual with
  | empty => exact ⟨⟨[],rfl,.inl rfl⟩,rfl,rfl,trivial,by simp,by simp⟩
  | closed stop => exact ⟨⟨_,rfl,.inr stop⟩,rfl,rfl,trivial,by simp,by simp⟩
  | wave _ sent got _ ih =>
    obtain ⟨jobEq, slotEq, foldEq⟩ := got.account
    obtain ⟨sfx, source, drained⟩ := ih.source
    have layout := sent.layout
    have len := got.exact_count
    constructor
    · exact ⟨sfx,by simp only [List.flatten_cons,List.map_append,List.append_assoc,jobEq,
        ← source, ← layout.source],drained⟩
    · simp only [List.flatten_cons,List.map_append,List.length_append,slotEq,layout.slots,ih.slots,
        layout.next,len,List.range'_append_1]
    · rw [List.flatten_cons,List.foldl_append, ← foldEq]
      exact ih.fold
    · exact flagged_append got.flagged (foldEq ▸ ih.flagged)
    · intro es mem
      rcases List.mem_cons.mp mem with rfl | rest
      · rw [len, layout.width]
        exact ⟨by simp, Nat.min_le_left ..⟩
      · exact ih.width _ rest
    · intro e mem
      rcases List.mem_append.mp (by simpa only [List.flatten_cons] using mem) with head | tail
      · exact got.actual auth (fun _ m => sent.actual m) e head
      · exact ih.authentic e tail

namespace Mutation

def witness : Driver Unit Unit Bool where
  Handle := fun _ _ => Unit
  launch := fun _ _ => pure ()
  wait := fun _ => pure ()
  observe := fun _ _ _ => pure ()
  push := fun _ _ => true
  closed := fun _ => false

/-- An executable one-wave mutation: issue the same wave, but lose the
first dispatched handle without draining it. -/
def omitFirst (d : Driver α ρ σ) (extra first : Nat) (jobs : List α) (state : σ) : BaseIO σ := do
  let p ← issue d first (extra + 1) jobs
  drain d state p.flights.tail

/-- Identical input and witness driver distinguish the real loop from the
mutation. The unchanged world-linked producer contract rejects the latter. -/
theorem omitted_rejected (s : World) :
    run witness 0 0 [()] false s = ⟨true,s⟩ ∧
    omitFirst witness 0 0 [()] false s = ⟨false,s⟩ ∧
    ¬ ∃ waves, Executed witness 0 0 [()] false s waves false s := by
  refine ⟨?_,rfl,?_⟩
  · rw [run.eq_def]
    change run witness 0 1 [] true s = _
    rw [run.eq_def]
    rfl
  · rintro ⟨waves,h⟩
    have summary := h.summarize (P := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    obtain ⟨pending,source,drained⟩ := summary.source
    have absent : pending = [] := by simpa [witness] using drained
    have folded := summary.fold
    cases layout : waves.flatten with
    | nil => simp [layout,absent] at source
    | cons head tail =>
      have keep : ∀ es : List (Event Unit Unit), es.foldl (fun c e => witness.push c e.reply) true = true := by
        intro es
        induction es with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [layout,List.foldl_cons] at folded
      exact Bool.false_ne_true (folded.trans (keep tail))

end Mutation

end Zcash.Runtime.NU8ParallelDispatch
