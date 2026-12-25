module

public import Zcash.Pools.Orchard.NoteTree.Witness.Exec
public import Zcash.Pools.Orchard.NoteTree.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Witness

private theorem shift_one (h : Nat) : (1 <<< h) = capacity h := by
  simp [Nat.shiftLeft_eq, capacity]

/-- At each recursive split the residual index fits the current interval.
Its highest remaining direction bit selects exactly the right half. -/
theorem split_testBit (inRange : i < capacity (h + 1)) :
    i.testBit h = decide (capacity h ≤ i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (i / capacity h % 2 = 1) = decide (capacity h ≤ i)
  by_cases right : capacity h ≤ i
  · have quotient : i / capacity h = 1 :=
      Nat.div_eq_of_lt_le (by simpa using right) (by simpa [Nat.two_mul, ← capacity_succ] using inRange)
    simp [right, quotient]
  · simp [right, Nat.div_eq_of_lt (Nat.lt_of_not_ge right)]

/-- The append copies only the route into the chosen half. The whole
opposite subtree, not just its hash, remains the original subtree. -/
theorem Tree.put_preserves_right (merge : Nat → α → α → α) (padding : EmptyRoots α (h + 1))
    (tree : Tree α (h + 1)) (value : α) (left : i < capacity h) :
    (Tree.put merge padding tree i value).right = tree.right := by
  cases padding
  simp [put, shift_one, left, right]

theorem Tree.put_preserves_left (merge : Nat → α → α → α) (padding : EmptyRoots α (h + 1))
    (tree : Tree α (h + 1)) (value : α) (right : capacity h ≤ i) :
    (Tree.put merge padding tree i value).left = tree.left := by
  cases padding
  simp [put, shift_one, Nat.not_lt_of_ge right, left]

/-- Every retained populated subtree has the reference root of its own
source interval. Children represent the two halves of that same interval. -/
inductive Tree.Represents (merge : Nat → α → α → α) (unfilled : α) :
    {h : Nat} → Tree α h → List α → Prop where
  | empty : Represents merge unfilled (h := h) .empty []
  | leaf (value : α) : Represents merge unfilled (.leaf value) [value]
  | fork {h : Nat} {left right : Tree α h} {leaves : List α} :
      leaves ≠ [] →
      Represents merge unfilled left (leaves.take (capacity h)) →
      Represents merge unfilled right (leaves.drop (capacity h)) →
      Represents merge unfilled (.fork (interval merge unfilled (h + 1) leaves) left right) leaves

private theorem Tree.Represents.left {tree : Tree α (h + 1)}
    (rep : tree.Represents merge unfilled leaves) :
    tree.left.Represents merge unfilled (leaves.take (capacity h)) := by
  cases rep with
  | empty => simpa [Tree.left] using (Tree.Represents.empty (merge := merge) (unfilled := unfilled) (h := h))
  | fork _ left _ => exact left

private theorem Tree.Represents.right {tree : Tree α (h + 1)}
    (rep : tree.Represents merge unfilled leaves) :
    tree.right.Represents merge unfilled (leaves.drop (capacity h)) := by
  cases rep with
  | empty => simpa [Tree.right] using (Tree.Represents.empty (merge := merge) (unfilled := unfilled) (h := h))
  | fork _ _ right => exact right

private theorem Tree.Represents.root {tree : Tree α h} {padding : EmptyRoots α h}
    (rep : tree.Represents merge unfilled leaves) (ok : padding.Correct merge unfilled) :
    tree.root padding = interval merge unfilled h leaves := by
  cases rep with
  | empty => exact ok.root
  | leaf => rfl
  | fork => rfl

private theorem Tree.Represents.put {tree : Tree α h} {padding : EmptyRoots α h}
    (rep : tree.Represents merge unfilled leaves) (ok : padding.Correct merge unfilled)
    (space : leaves.length < capacity h) (value : α) :
    (Tree.put merge padding tree leaves.length value).Represents merge unfilled (leaves ++ [value]) := by
  induction h generalizing leaves with
  | zero =>
    have absent : leaves = [] := List.length_eq_zero_iff.mp (by simpa using space)
    subst leaves
    simpa [Tree.put] using (Tree.Represents.leaf (merge := merge) (unfilled := unfilled) value)
  | succ h ih =>
    cases padding with
    | fork _ lower =>
      have lo := rep.left
      have hi := rep.right
      have populated : leaves ++ [value] ≠ [] := by simp
      by_cases split : leaves.length < capacity h
      · have takeEq : (leaves ++ [value]).take (capacity h) = leaves ++ [value] :=
          List.take_of_length_le (by simp; omega)
        have dropEq : (leaves ++ [value]).drop (capacity h) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [List.take_of_length_le (Nat.le_of_lt split)] at lo
        rw [List.drop_eq_nil_of_le (Nat.le_of_lt split)] at hi
        have next := ih lo ok.lower split
        have rootEq : interval merge unfilled (h + 1) (leaves ++ [value]) =
            merge h (interval merge unfilled h (leaves ++ [value])) (interval merge unfilled h []) := by
          rw [interval, takeEq, dropEq]
        simp only [Tree.put, shift_one, ite_eq_left split, next.root ok.lower, hi.root ok.lower, ← rootEq]
        apply Tree.Represents.fork populated
        · rwa [takeEq]
        · rwa [dropEq]
      · have full : capacity h ≤ leaves.length := Nat.le_of_not_gt split
        have highSpace : (leaves.drop (capacity h)).length < capacity h := by
          rw [capacity_succ] at space
          simp
          omega
        have next := ih hi ok.lower highSpace
        simp only [Tree.put, shift_one, ite_eq_right split]
        rw [← List.length_drop, lo.root ok.lower, next.root ok.lower]
        have takeEq := List.take_append_of_le_length (l₂ := [value]) full
        have dropEq := List.drop_append_of_le_length (l₂ := [value]) full
        have rootEq : interval merge unfilled (h + 1) (leaves ++ [value]) =
            merge h (interval merge unfilled h (leaves.take (capacity h)))
              (interval merge unfilled h (leaves.drop (capacity h) ++ [value])) := by
          rw [interval, takeEq, dropEq]
        rw [← rootEq]
        apply Tree.Represents.fork populated
        · rwa [takeEq]
        · rwa [dropEq]

/-- Exact source interpretation and the fixed empty-root table. Public
source-bound callers establish this invariant from `build` or `append`,
not from a match between two root values. -/
structure Represents (merge : Nat → α → α → α) (unfilled : α) (store : Store α d)
    (leaves : List α) : Prop where
  count : store.count = leaves.length
  padding : store.emptyRoots.Correct merge unfilled
  tree : store.tree.Represents merge unfilled leaves

theorem Represents.root {store : Store α d} (rep : Represents merge unfilled store leaves) :
    store.root = interval merge unfilled d leaves := rep.tree.root rep.padding

private theorem Tree.Represents.unique {tree other : Tree α h}
    (rep : tree.Represents merge unfilled leaves) (also : other.Represents merge unfilled leaves) :
    tree = other := by
  induction rep with
  | empty => cases also with
    | empty => rfl
    | fork populated _ _ => exact (populated rfl).elim
  | leaf => cases also; rfl
  | fork _ left right ihl ihr => cases also with
    | empty => contradiction
    | fork _ lo hi => rw [ihl lo, ihr hi]

private theorem padding_unique {roots other : EmptyRoots α h}
    (ok : roots.Correct merge unfilled) (also : other.Correct merge unfilled) : roots = other := by
  induction ok with
  | leaf => cases also; rfl
  | fork value _ ih =>
    cases also with
    | fork value' child => rw [value, value', ih child]

/-- At fixed interpretation, the retained data is determined by the leaf
sequence, including its sparse shape, cache and exact count. -/
theorem Represents.unique {store other : Store α d}
    (rep : Represents merge unfilled store leaves) (also : Represents merge unfilled other leaves) :
    store = other := by
  have count := rep.count.trans also.count.symm
  have tree := rep.tree.unique also.tree
  have padding := padding_unique rep.padding also.padding
  cases store
  cases other
  congr

theorem empty_represents (merge : Nat → α → α → α) (unfilled : α) (d : Nat) :
    Represents merge unfilled (empty merge unfilled d) [] :=
  ⟨rfl, EmptyRoots.build_correct merge () unfilled d (Nat.le_refl d), .empty⟩

@[simp] theorem empty_count (merge : Nat → α → α → α) (unfilled : α) (d : Nat) :
    (empty merge unfilled d).count = 0 := rfl

private theorem appendSteps_count (merge : Nat → α → α → α) (store : Store α d) (extra : List α)
    (bound : store.count + extra.length ≤ capacity d) :
    (appendSteps merge store extra bound).count = store.count + extra.length := by
  induction extra generalizing store with
  | nil => simp [appendSteps]
  | cons value more ih => simp [appendSteps, ih, Store.push, Nat.add_right_comm, Nat.add_assoc]

private theorem appendSteps_padding (merge : Nat → α → α → α) (store : Store α d) (extra : List α)
    (bound : store.count + extra.length ≤ capacity d) :
    (appendSteps merge store extra bound).emptyRoots = store.emptyRoots := by
  induction extra generalizing store with
  | nil => rfl
  | cons value more ih => simp [appendSteps, ih, Store.push]

private theorem appendSteps_represents {store : Store α d} (rep : Represents merge unfilled store leaves)
    (extra : List α) (bound : store.count + extra.length ≤ capacity d) :
    Represents merge unfilled (appendSteps merge store extra bound) (leaves ++ extra) := by
  induction extra generalizing store leaves with
  | nil => simpa [appendSteps] using rep
  | cons value more ih =>
    have space : store.count < capacity d := by simp at bound; omega
    have room : leaves.length < capacity d := rep.count ▸ space
    have pushRep : Represents merge unfilled (store.push merge value space) (leaves ++ [value]) :=
      ⟨by simp [Store.push, rep.count], rep.padding, by
        simpa [Store.push, rep.count] using rep.tree.put rep.padding room value⟩
    have rest : (store.push merge value space).count + more.length ≤ capacity d := by
      simp [Store.push] at bound ⊢
      omega
    simpa [appendSteps, List.append_assoc] using ih pushRep rest

theorem append_exists_iff (merge : Nat → α → α → α) (store : Store α d) (extra : List α) :
    (∃ next, append merge store extra = some next) ↔ store.count + extra.length ≤ capacity d := by
  by_cases bound : store.count + extra.length ≤ capacity d <;> simp [append, bound]

theorem append_failure_iff (merge : Nat → α → α → α) (store : Store α d) (extra : List α) :
    append merge store extra = none ↔ capacity d < store.count + extra.length := by
  by_cases bound : store.count + extra.length ≤ capacity d
  · simp [append, bound, Nat.not_lt_of_ge bound]
  · simp [append, bound, Nat.lt_of_not_ge bound]

theorem append_represents {store next : Store α d} (rep : Represents merge unfilled store earlier)
    (step : append merge store extra = some next) : Represents merge unfilled next (earlier ++ extra) := by
  by_cases bound : store.count + extra.length ≤ capacity d
  · simp [append, bound] at step
    exact step ▸ appendSteps_represents rep extra bound
  · simp [append, bound] at step

theorem append_count {store next : Store α d} (step : append merge store extra = some next) :
    next.count = store.count + extra.length := by
  by_cases bound : store.count + extra.length ≤ capacity d
  · simp [append, bound] at step
    exact step ▸ appendSteps_count merge store extra bound
  · simp [append, bound] at step

theorem append_padding {store next : Store α d} (step : append merge store extra = some next) :
    next.emptyRoots = store.emptyRoots := by
  by_cases bound : store.count + extra.length ≤ capacity d
  · simp [append, bound] at step
    exact step ▸ appendSteps_padding merge store extra bound
  · simp [append, bound] at step

@[simp] theorem append_nil (merge : Nat → α → α → α) (store : Store α d) :
    append merge store [] = some store := by
  simp [append, store.bound, appendSteps]

private theorem appendSteps_split (merge : Nat → α → α → α) (store : Store α d)
    (first second : List α) (bound : store.count + (first ++ second).length ≤ capacity d) :
    appendSteps merge store (first ++ second) bound =
      appendSteps merge (appendSteps merge store first (by simp at bound; omega)) second
        (by rw [appendSteps_count]; simp at bound; omega) := by
  induction first generalizing store with
  | nil => rfl
  | cons value first ih =>
    simpa only [List.cons_append, appendSteps] using
      ih (store.push merge value (by simp at bound; omega)) (by simp [Store.push] at bound ⊢; omega)

/-- Both sides either fail without publishing a state or yield exactly the
same store, not merely equal roots. -/
theorem append_split (merge : Nat → α → α → α) (store : Store α d) (first second : List α) :
    append merge store (first ++ second) =
      (append merge store first).bind fun mid => append merge mid second := by
  by_cases partialFit : store.count + first.length ≤ capacity d
  · by_cases fit : store.count + (first ++ second).length ≤ capacity d
    · have rest : (appendSteps merge store first partialFit).count + second.length ≤ capacity d := by
        simpa only [appendSteps_count, List.length_append, Nat.add_assoc] using fit
      simp only [append, dite_eq_left partialFit, Option.bind_some, dite_eq_left fit,
        dite_eq_left rest, appendSteps_split]
    · have rest : ¬ (appendSteps merge store first partialFit).count + second.length ≤ capacity d := by
        simpa only [appendSteps_count, List.length_append, Nat.add_assoc] using fit
      simp only [append, dite_eq_left partialFit, Option.bind_some, dite_eq_right fit, dite_eq_right rest]
  · have fit : ¬ store.count + (first ++ second).length ≤ capacity d := by simp at partialFit ⊢; omega
    simp only [append, dite_eq_right partialFit, dite_eq_right fit, Option.bind_none]

theorem build_eq_append (merge : Nat → α → α → α) (unfilled : α) (d : Nat) (leaves : List α) :
    build merge unfilled d leaves = append merge (empty merge unfilled d) leaves := by
  by_cases bound : leaves.length ≤ capacity d <;> simp [build, append, bound]

@[simp] theorem build_nil (merge : Nat → α → α → α) (unfilled : α) (d : Nat) :
    build merge unfilled d [] = some (empty merge unfilled d) := by
  rw [build_eq_append, append_nil]

theorem build_exists_iff (merge : Nat → α → α → α) (unfilled : α) (d : Nat) (leaves : List α) :
    (∃ store, build merge unfilled d leaves = some store) ↔ leaves.length ≤ capacity d := by
  rw [build_eq_append, append_exists_iff, empty_count, Nat.zero_add]

theorem build_represents {store : Store α d} (made : build merge unfilled d leaves = some store) :
    Represents merge unfilled store leaves := by
  rw [build_eq_append] at made
  simpa using append_represents (empty_represents merge unfilled d) made

/-- Updating the store built from a prefix equals building the concatenated
source outright, including on failure. Consequently a lookup after either
construction returns the same full path at each position. -/
theorem append_build (merge : Nat → α → α → α) (unfilled : α) (d : Nat) (first second : List α) :
    ((build merge unfilled d first).bind fun store => append merge store second) =
      build merge unfilled d (first ++ second) := by
  rw [build_eq_append, build_eq_append, append_split]

theorem append_rebuild {store next : Store α d} (rep : Represents merge unfilled store earlier)
    (step : append merge store extra = some next) : build merge unfilled d (earlier ++ extra) = some next := by
  have nextRep := append_represents rep step
  have fits : (earlier ++ extra).length ≤ capacity d := nextRep.count ▸ next.bound
  obtain ⟨built, made⟩ := (build_exists_iff merge unfilled d (earlier ++ extra)).mpr fits
  rw [made, (build_represents made).unique nextRep]

theorem referenceSiblings_length (merge : Nat → α → α → α) (unfilled : α) (d : Nat)
    (leaves : List α) (i : Nat) : (referenceSiblings merge unfilled d leaves i).length = d := by
  induction d generalizing leaves i with
  | zero => rfl
  | succ d ih =>
    by_cases split : i < capacity d <;> simp [referenceSiblings, split, ih]

theorem Inclusion.length (ok : Inclusion merge unfilled d leaves i path) : path.siblings.length = d := by
  rw [ok.siblings, referenceSiblings_length]

private theorem reference_reconstruct {leaf : α} (d : Nat) {i : Nat} {leaves : List α}
    (read : leaves[i]? = some leaf) (bound : leaves.length ≤ capacity d) :
    Path.reconstruct merge d i leaf (referenceSiblings merge unfilled d leaves i).reverse =
      some (interval merge unfilled d leaves) := by
  induction d generalizing leaves i with
  | zero =>
    have strict := (List.getElem?_eq_some_iff.mp read).1
    have zero : i = 0 := by simp at bound; omega
    subst i
    cases leaves <;> simpa [referenceSiblings, Path.reconstruct, interval] using read.symm
  | succ d ih =>
    by_cases split : i < capacity d
    · have sub : (leaves.take (capacity d))[i]? = some leaf := by
        rwa [List.getElem?_take_of_lt split]
      have child := ih sub (List.length_take_le _ _)
      simp [referenceSiblings, split, Path.reconstruct, shift_one, child, interval]
    · have sub : (leaves.drop (capacity d))[i - capacity d]? = some leaf := by
        rw [List.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_not_gt split)]
        exact read
      have fit : (leaves.drop (capacity d)).length ≤ capacity d := by
        rw [capacity_succ] at bound
        simp
        omega
      have child := ih sub fit
      simp [referenceSiblings, split, Path.reconstruct, shift_one, child, interval]

/-- Canonical source paths satisfy the ordered root equation. There is no
converse from this equation to source membership. -/
theorem Inclusion.root_equation (ok : Inclusion merge unfilled d leaves i path) :
    path.recomputeRoot merge d = some path.root := by
  have fit : i < capacity d := Nat.lt_of_lt_of_le ok.strict ok.withinCapacity
  simpa [Path.recomputeRoot, shift_one, ok.index, ok.siblings, ok.root, fit] using
    reference_reconstruct (merge := merge) (unfilled := unfilled) d ok.leaf ok.withinCapacity

private theorem Tree.Represents.read {tree : Tree α h} {padding : EmptyRoots α h}
    (rep : tree.Represents merge unfilled leaves) (ok : padding.Correct merge unfilled)
    (strict : i < leaves.length) (siblings : List α) :
    Tree.read padding tree i siblings =
      leaves[i]?.map (fun leaf => (leaf, referenceSiblings merge unfilled h leaves i ++ siblings)) := by
  induction rep generalizing i siblings with
  | empty => simp at strict
  | leaf value =>
    have zero : i = 0 := by simpa using strict
    subst i
    simp [Tree.read, referenceSiblings]
  | @fork h left right leaves _ lo hi ihlo ihhi =>
    cases padding with
    | fork _ lower =>
      by_cases split : i < capacity h
      · have valid : i < (leaves.take (capacity h)).length := by simp [Nat.lt_min.mpr ⟨split, strict⟩]
        simp [Tree.read, shift_one, split, ihlo ok.lower valid, List.getElem?_take_of_lt split,
          hi.root ok.lower, referenceSiblings, List.append_assoc]
      · have valid : i - capacity h < (leaves.drop (capacity h)).length := by simp; omega
        simp [Tree.read, shift_one, split, ihhi ok.lower valid, List.getElem?_drop,
          Nat.add_sub_of_le (Nat.le_of_not_gt split), lo.root ok.lower, referenceSiblings, List.append_assoc]

private theorem lookup_eq {store : Store α d} (rep : Represents merge unfilled store leaves)
    (strict : i < leaves.length) :
    lookup store i = leaves[i]?.map (fun leaf => ⟨leaf, referenceSiblings merge unfilled d leaves i, store.root, i⟩) := by
  simp only [lookup, rep.count, ite_eq_left strict, rep.tree.read rep.padding strict [], List.append_nil]
  cases leaves[i]? <;> rfl

theorem lookup_correct {store : Store α d} (rep : Represents merge unfilled store leaves)
    (found : lookup store i = some path) : Inclusion merge unfilled d leaves i path := by
  by_cases strict : i < leaves.length
  · rw [lookup_eq rep strict] at found
    cases read : leaves[i]? with
    | none => simp [read] at found
    | some leaf =>
      simp only [read, Option.map_some, Option.some.injEq] at found
      cases found
      exact ⟨rfl, strict, rep.count ▸ store.bound, read, rfl, rep.root⟩
  · simp [lookup, rep.count, strict] at found

theorem lookup_complete {store : Store α d} (rep : Represents merge unfilled store leaves)
    (ok : Inclusion merge unfilled d leaves i path) : lookup store i = some path := by
  rw [lookup_eq rep ok.strict, ok.leaf, rep.root, ← ok.root, ← ok.siblings, ← ok.index]
  cases path
  rfl

theorem lookup_iff {store : Store α d} (rep : Represents merge unfilled store leaves) :
    lookup store i = some path ↔ Inclusion merge unfilled d leaves i path :=
  ⟨lookup_correct rep, lookup_complete rep⟩

theorem lookup_none_of_ge {store : Store α d} (outOfRange : store.count ≤ i) :
    lookup store i = none := by simp [lookup, Nat.not_lt_of_ge outOfRange]

theorem lookup_exists_iff {store : Store α d} (rep : Represents merge unfilled store leaves) (i : Nat) :
    (∃ path, lookup store i = some path) ↔ i < leaves.length := by
  refine ⟨fun ⟨_, found⟩ => (lookup_correct rep found).strict, fun strict => ?_⟩
  have read := List.getElem?_eq_some_getElem_iff strict |>.mpr trivial
  rw [lookup_eq rep strict, read]
  exact ⟨_, rfl⟩

theorem append_lookup_old {store next : Store α d} (rep : Represents merge unfilled store earlier)
    (step : append merge store extra = some next) (found : lookup store i = some old) :
    ∃ path, lookup next i = some path ∧ path.leaf = old.leaf ∧ path.index = old.index := by
  have oldOk := lookup_correct rep found
  have strict := oldOk.strict
  have nextRep := append_represents rep step
  have stays : i < (earlier ++ extra).length := by simp; omega
  obtain ⟨path, foundNext⟩ := (lookup_exists_iff nextRep i).mpr stays
  have nextOk := lookup_correct nextRep foundNext
  have leaf := nextOk.leaf
  rw [List.getElem?_append_left oldOk.strict, oldOk.leaf, Option.some.injEq] at leaf
  exact ⟨path, foundNext, leaf.symm, nextOk.index.trans oldOk.index.symm⟩

theorem append_lookup_new {store next : Store α d} (rep : Represents merge unfilled store earlier)
    (step : append merge store extra = some next) (read : extra[j]? = some value) :
    ∃ path, lookup next (earlier.length + j) = some path ∧ path.leaf = value ∧ path.index = earlier.length + j := by
  have strict := (List.getElem?_eq_some_iff.mp read).1
  have valid : earlier.length + j < (earlier ++ extra).length := by simp; omega
  have nextRep := append_represents rep step
  obtain ⟨path, found⟩ := (lookup_exists_iff nextRep _).mpr valid
  have ok := lookup_correct nextRep found
  have leaf := ok.leaf
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, read, Option.some.injEq] at leaf
  exact ⟨path, found, leaf.symm, ok.index⟩

end Zcash.Pools.Orchard.NoteTree.Witness
