module

public import Zcash.Commitments.TransactionMerkle.Exec
public import Zcash.Transaction.Identity.PreV5.Proofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Commitments.TransactionMerkle

open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- The allocation-conscious runtime builder has the literal source preimage
meaning required for one parent hash. -/
theorem parentInput_eq_ParentInput (left right : Hash32) :
    parentInput left right = ParentInput left right := by
  unfold parentInput
  rw [Hash32.appendWireBytes_eq, Hash32.appendWireBytes_eq,
    show ByteArray.emptyWithCapacity 64 = ByteArray.empty from rfl]
  simp [ParentInput]

/-- Every parent message is exactly two raw 32-byte wire identities. -/
theorem ParentInput_size (left right : Hash32) : (ParentInput left right).size = 64 := by
  simp [ParentInput]

theorem parentInput_size (left right : Hash32) : (parentInput left right).size = 64 := by
  rw [parentInput_eq_ParentInput]
  exact ParentInput_size left right

/-- Every planned round request has the exact parent-message width. -/
private theorem parentInputs_size_aux : (nodes : List Hash32) → (input : ByteArray) →
    input ∈ parentInputs nodes → input.size = 64
  | [], input, member => by
      simp [parentInputs] at member
  | [node], input, member => by
      simp only [parentInputs, List.mem_cons, List.not_mem_nil, or_false] at member
      subst input
      exact parentInput_size node node
  | left :: right :: nodes, input, member => by
      simp only [parentInputs, List.mem_cons] at member
      rcases member with rfl | member
      · exact parentInput_size left right
      · exact parentInputs_size_aux nodes input member
termination_by nodes => nodes.length
decreasing_by
  simp_wf
  omega

theorem parentInputs_size (nodes : List Hash32) {input : ByteArray}
    (member : input ∈ parentInputs nodes) : input.size = 64 :=
  parentInputs_size_aux nodes input member

/-- The source parent relation is exactly executable SHA256d on the literal
64-byte pair message. -/
theorem parent_iff (sha : Interpretation) (left right parent : Hash32) :
    Parent sha left right parent ↔
      Zcash.Transaction.Identity.PreV5.identify sha (ParentInput left right) = parent := by
  simpa [Parent] using
    (Zcash.Transaction.Identity.PreV5.identify_iff sha (ParentInput left right) parent).symm

private theorem runtime_parent_source (sha : Interpretation) (left right : Hash32) :
    Parent sha left right
      (Zcash.Transaction.Identity.PreV5.identify sha (parentInput left right)) := by
  apply (parent_iff sha left right _).mpr
  rw [parentInput_eq_ParentInput]

/-- The executable round satisfies the independently ordered pair relation. -/
theorem round_source (sha : Interpretation) : (nodes : List Hash32) →
    Round sha nodes (round sha nodes)
  | [] => by simpa [round, parentInputs] using Round.empty (sha := sha)
  | [node] => by
      simpa [round, parentInputs] using
        Round.odd (runtime_parent_source sha node node)
  | left :: right :: nodes => by
      simpa [round, parentInputs] using
        Round.pair (runtime_parent_source sha left right) (round_source sha nodes)

/-- No source round can choose a different order, padding, or parent identity
than `round` for its fixed SHA interpretation. -/
theorem Round.eq_round {sha : Interpretation} {nodes parents : List Hash32}
    (source : Round sha nodes parents) : parents = round sha nodes := by
  induction source with
  | empty => rfl
  | pair parentSource rest ih =>
      simp only [round, parentInputs, List.map_cons]
      rw [parentInput_eq_ParentInput, (parent_iff _ _ _ _).mp parentSource, ih]
      rfl
  | odd parentSource =>
      simp only [round, parentInputs, List.map_cons, List.map_nil]
      rw [parentInput_eq_ParentInput, (parent_iff _ _ _ _).mp parentSource]

/-- One parent per pair, with a final singleton padded within the round.
Full reduction still stops without hashing at a singleton root. -/
theorem Round.length_eq {sha : Interpretation} {nodes parents : List Hash32}
    (source : Round sha nodes parents) : parents.length = (nodes.length + 1) / 2 := by
  induction source with
  | empty => rfl
  | odd _ => simp only [List.length_cons, List.length_nil]
  | pair _ _ ih =>
      simp only [List.length_cons]
      omega

theorem round_length (sha : Interpretation) (nodes : List Hash32) :
    (round sha nodes).length = (nodes.length + 1) / 2 :=
  (round_source sha nodes).length_eq

/-- Mapping parent hashes preserves the preimage count. The choice of
interpretation witnesses the round but does not affect its length. -/
theorem parentInputs_length (nodes : List Hash32) :
    (parentInputs nodes).length = (nodes.length + 1) / 2 := by
  let sha : Interpretation := fun _ => ⟨Hash32.zero.toWireBytes, Hash32.toWireBytes_size _⟩
  simpa only [round, List.length_map] using round_length sha nodes

/-- The executable level flag detects precisely the historical final-real-pair
event and never regards odd padding as a real pair. -/
theorem legacyTailMutationAt_iff (nodes : List Hash32) :
    legacyTailMutationAt nodes = true ↔ LegacyTailMutation nodes := by
  cases paired : finalRealPair? nodes with
  | none =>
      have actual : legacyTailMutationAt nodes = false := by
        simp only [legacyTailMutationAt, paired]
      rw [actual]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨left, right, found, _⟩
        rw [paired] at found
        cases found
  | some pair =>
      rcases pair with ⟨left, right⟩
      have actual : legacyTailMutationAt nodes = (left == right) := by
        simp only [legacyTailMutationAt, paired]
      rw [actual]
      constructor
      · intro equal
        refine ⟨left, right, paired, ?_⟩
        simpa using equal
      · rintro ⟨first, second, found, equal⟩
        have same : (left, right) = (first, second) :=
          Option.some.inj (paired.symm.trans found)
        cases same
        simpa using equal

theorem mutationAt_iff : (nodes : List Hash32) →
    mutationAt nodes = true ↔ LegacyTailMutation nodes
  | [] => by
      simpa only [mutationAt, legacyTailMutationAt, finalRealPair?] using
        legacyTailMutationAt_iff []
  | [node] => by
      simpa only [mutationAt, legacyTailMutationAt, finalRealPair?] using
        legacyTailMutationAt_iff [node]
  | left :: right :: [] => by
      simpa only [mutationAt, legacyTailMutationAt, finalRealPair?] using
        legacyTailMutationAt_iff [left, right]
  | left :: right :: node :: nodes => by
      change mutationAt (node :: nodes) = true ↔ LegacyTailMutation (node :: nodes)
      exact mutationAt_iff (node :: nodes)

theorem mutationAt_eq_legacyTailMutationAt (nodes : List Hash32) :
    mutationAt nodes = legacyTailMutationAt nodes := by
  cases actual : mutationAt nodes with
  | false =>
      cases source : legacyTailMutationAt nodes with
      | false => rfl
      | true =>
          have event := (legacyTailMutationAt_iff nodes).mp source
          have contradiction := (mutationAt_iff nodes).mpr event
          simp [actual] at contradiction
  | true =>
      cases source : legacyTailMutationAt nodes with
      | false =>
          have event := (mutationAt_iff nodes).mp actual
          have contradiction := (legacyTailMutationAt_iff nodes).mpr event
          simp [source] at contradiction
      | true => rfl

/-- The membership invariant for the logarithmic runtime checker. `past` is
stored in reverse processing order, so extending it is constant-time. -/
private def Seen (seen : Std.TreeMap Hash32 Unit) (past : List Hash32) : Prop :=
  ∀ node, seen.contains node = true ↔ node ∈ past

private theorem seen_empty : Seen (∅ : Std.TreeMap Hash32 Unit) [] := by
  intro node
  simp

private theorem seen_insert {seen : Std.TreeMap Hash32 Unit} {past : List Hash32}
    {node : Hash32} (represented : Seen seen past) :
    Seen (seen.insert node ()) (node :: past) := by
  intro query
  unfold Seen at represented
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.getElem?_insert]
  by_cases same : node = query
  · subst query
    simp
  · have comparison : compare node query ≠ .eq := fun equal =>
      same (Std.LawfulEqCmp.eq_of_compare equal)
    simp only [comparison, ite_false]
    rw [← Std.TreeMap.contains_eq_isSome_getElem?]
    simpa [Ne.symm same] using (represented query)

private theorem duplicateIds_go_iff (seen : Std.TreeMap Hash32 Unit) (past : List Hash32)
    (represented : Seen seen past) (pastUnique : past.reverse.Nodup) :
    (nodes : List Hash32) →
      duplicateIds.go seen nodes = true ↔ ¬(past.reverse ++ nodes).Nodup
  | [] => by
      constructor
      · intro duplicate
        simp [duplicateIds.go] at duplicate
      · intro repeated
        exact False.elim (repeated (by simpa using pastUnique))
  | node :: nodes => by
      cases present : seen.contains node with
      | true =>
          have inPast : node ∈ past := (represented node).mp present
          have inPastReverse : node ∈ past.reverse := List.mem_reverse.mpr inPast
          have repeated : ¬(past.reverse ++ node :: nodes).Nodup := by
            intro unique
            have separated := List.nodup_append.mp unique
            exact (separated.2.2 node inPastReverse node (by simp)) rfl
          constructor
          · intro _
            exact repeated
          · intro _
            simp [duplicateIds.go, present]
      | false =>
          have absent : node ∉ past := by
            intro member
            have contradiction := (represented node).mpr member
            simp [present] at contradiction
          have absentReverse : node ∉ past.reverse := by
            simpa [List.mem_reverse] using absent
          have extendedUnique : (node :: past).reverse.Nodup := by
            rw [List.reverse_cons, List.nodup_append]
            refine ⟨pastUnique, by simp, ?_⟩
            intro left leftIn right rightIn
            simp only [List.mem_singleton] at rightIn
            subst right
            intro same
            subst left
            exact absentReverse leftIn
          have recursive := duplicateIds_go_iff (seen.insert node ()) (node :: past)
            (seen_insert represented) extendedUnique nodes
          simpa [duplicateIds.go, present, List.reverse_cons, List.append_assoc] using recursive

theorem duplicateIds_iff_not_nodup (nodes : List Hash32) :
    duplicateIds nodes = true ↔ ¬nodes.Nodup := by
  simpa [duplicateIds] using
    (duplicateIds_go_iff (∅ : Std.TreeMap Hash32 Unit) [] seen_empty (by simp) nodes)

/-- A source tree result is exactly the result of executable reduction. -/
theorem TreeSpec.reduce_eq {sha : Interpretation} {nodes : List Hash32} {result : Result}
    (source : TreeSpec sha nodes result) : reduce sha nodes = result := by
  refine @Nat.strongRecOn (fun length =>
    ∀ {current : List Hash32} {out : Result}, current.length = length →
      TreeSpec sha current out → reduce sha current = out) nodes.length ?_ nodes result rfl source
  intro length ih nodes result lengthEq source
  cases source with
  | empty => exact reduce_empty _
  | singleton => exact reduce_singleton _ _
  | step long sourceRound tail =>
      have parentEq := sourceRound.eq_round
      subst_vars
      rw [reduce_nonterminal _ _ long,
        ih _ (round_shrinks _ _ long) rfl tail,
        mutationAt_eq_legacyTailMutationAt]

/-- The executable reduction itself has an independent tree derivation. -/
theorem treeSpec_reduce (sha : Interpretation) (nodes : List Hash32) :
    TreeSpec sha nodes (reduce sha nodes) := by
  refine @Nat.strongRecOn (fun length =>
    ∀ current : List Hash32, current.length = length →
      TreeSpec sha current (reduce sha current)) nodes.length ?_ nodes rfl
  intro length ih current lengthEq
  cases current with
  | nil => simpa using (TreeSpec.empty (sha := sha))
  | cons left tail =>
      cases tail with
      | nil => simpa using (TreeSpec.singleton (sha := sha) (node := left))
      | cons right rest =>
          rw [reduce_step]
          simpa [mutationAt_eq_legacyTailMutationAt] using
            TreeSpec.step (by simp) (round_source sha (left :: right :: rest))
              (ih (round sha (left :: right :: rest)).length
                (by rw [← lengthEq]; exact round_shrinks sha _ (by simp))
                (round sha (left :: right :: rest)) rfl)

/-- The reduction's mutation bit is true exactly when the named historical
event appears at a real computed level. -/
theorem reduce_mutated_iff (sha : Interpretation) (nodes : List Hash32) :
    (reduce sha nodes).mutated = true ↔ LegacyTailMutationOccurs sha nodes := by
  suffices allCurrent : ∀ current : List Hash32, current.length = nodes.length →
      ((reduce sha current).mutated = true ↔ LegacyTailMutationOccurs sha current) by
    exact allCurrent nodes (by rfl)
  apply Nat.strongRecOn (motive := fun length =>
    ∀ current : List Hash32, current.length = length →
      ((reduce sha current).mutated = true ↔ LegacyTailMutationOccurs sha current))
  intro length ih current lengthEq
  cases current with
  | nil =>
      rw [reduce_empty]
      constructor
      · intro impossible
        cases impossible
      · intro occurred
        cases occurred with
        | here event =>
            rcases event with ⟨left, right, found, _⟩
            simp [finalRealPair?] at found
        | next long _ _ => simp at long
  | cons left tail =>
      cases tail with
      | nil =>
          rw [reduce_singleton]
          constructor
          · intro impossible
            cases impossible
          · intro occurred
            cases occurred with
            | here event =>
                rcases event with ⟨first, second, found, _⟩
                simp [finalRealPair?] at found
            | next long _ _ => simp at long
      | cons right rest =>
          rw [reduce_step, Bool.or_eq_true]
          have below := ih (round sha (left :: right :: rest)).length
            (by rw [← lengthEq]; exact round_shrinks sha _ (by simp))
            (round sha (left :: right :: rest)) rfl
          constructor
          · intro observed
            rcases observed with current | belowObserved
            · exact .here ((mutationAt_iff _).mp current)
            · exact .next (by simp) (round_source sha _) (below.mp belowObserved)
          · intro occurred
            cases occurred with
            | here event => exact Or.inl ((mutationAt_iff _).mpr event)
            | next long sourceRound later =>
                have same := sourceRound.eq_round
                subst_vars
                exact Or.inr (below.mpr later)

/-- The source relation records the same event result as executable reduction. -/
theorem TreeSpec.mutated_iff_occurs {sha : Interpretation} {nodes : List Hash32}
    {result : Result} (source : TreeSpec sha nodes result) :
    result.mutated = true ↔ LegacyTailMutationOccurs sha nodes := by
  rw [← source.reduce_eq]
  exact reduce_mutated_iff sha nodes

/-- Bidirectional source/executable correspondence for both root and mutation. -/
theorem reduce_iff (sha : Interpretation) (nodes : List Hash32) (result : Result) :
    TreeSpec sha nodes result ↔ reduce sha nodes = result := by
  constructor
  · exact TreeSpec.reduce_eq
  · intro reduced
    subst result
    exact treeSpec_reduce sha nodes

/-- Fixed SHA interpretation and leaf order determine one tree result. -/
theorem TreeSpec.deterministic {sha : Interpretation} {nodes : List Hash32}
    {left right : Result} (leftSource : TreeSpec sha nodes left)
    (rightSource : TreeSpec sha nodes right) : left = right :=
  leftSource.reduce_eq.symm.trans rightSource.reduce_eq

end Zcash.Commitments.TransactionMerkle
