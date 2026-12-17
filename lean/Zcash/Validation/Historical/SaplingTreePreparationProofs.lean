module

public import Zcash.Validation.Historical.SaplingTreeValidation
public import Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
public import Zcash.Pools.Sapling.Statement.Proofs
public import Zcash.Pools.Orchard.NoteTree.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeValidation

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Plan Frontier EmptyRoots Represents capacity appendMany appendOne)
open Zcash.Pools.Sapling.Statement (decodeBase encodeBase)
open SaplingTreeOccurrences (Occurrence fromOriginal)
open SaplingTreeStaged (Program Site)

theorem decodeLeaves_exact {occurrences : List Occurrence} {nodes : List Node}
    (decoded : occurrences.mapM decodeLeaf = .ok nodes) :
    nodes.map encodeBase = occurrences.map Occurrence.value := by
  induction occurrences generalizing nodes with
  | nil => cases decoded; rfl
  | cons occurrence rest ih =>
    cases head : decodeBase occurrence.value with
    | none => simp [List.mapM_cons, decodeLeaf, head, bind, Except.bind] at decoded
    | some node =>
      cases tail : rest.mapM decodeLeaf with
      | error error => simp [List.mapM_cons, decodeLeaf, head, tail, bind, Except.bind] at decoded
      | ok leaves =>
        have same : node :: leaves = nodes := by
          simpa [List.mapM_cons, decodeLeaf, head, tail, bind, pure, Except.bind, Except.pure] using decoded
        subst nodes
        have encoded : encodeBase node = occurrence.value :=
          BitVec.eq_of_toNat_eq <| (Zcash.Pools.Sapling.Statement.encodeBase_value node).trans
            ((Zcash.Pools.Sapling.Statement.decodeBase_eq_some_iff occurrence.value node).mp head).symm
        simp only [List.map_cons, encoded, ih tail]

/-- Hash-independent checks, before interpreting any compression response. -/
theorem prepare_checks {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {input : Input} (ok : prepare prepared projection = .ok input) :
    input.parent = prepared.before.sapling.current ∧
    input.initialRoot = prepared.before.profile.consensus.genesis.emptySaplingRoot ∧
    checkParent prepared.before.profile prepared.before.sapling = .ok input.frontier ∧
    (prepared.effective.sapling.active = false →
      prepared.before.sapling.active = false ∧ input.leaves = []) ∧
    (fromOriginal input.parent.leafCount projection).mapM decodeLeaf = .ok input.leaves ∧
    input.leaves.length = prepared.saplingCommitments ∧
    input.frontier.count + input.leaves.length ≤ capacity depth ∧
    input.leaves.length ≤ SaplingTreeStaged.maxCommitments := by
  let parent := prepared.before.sapling
  by_cases resource : prepared.saplingCommitments ≤ SaplingTreeStaged.maxCommitments
  · cases active : prepared.effective.sapling.active <;> cases wasActive : parent.active
    all_goals
      cases checked : checkParent prepared.before.profile parent with
      | error error =>
        simp [prepare, parent, Nat.not_lt.mpr resource, active, wasActive, checked,
          bind, Except.bind] at ok
      | ok frontier =>
        let occurrences := fromOriginal parent.current.leafCount projection
        by_cases sourceCount : occurrences.length = prepared.saplingCommitments
        · by_cases fits : prepared.saplingCommitments + frontier.count ≤ capacity depth
          · cases leavesEq : occurrences.mapM decodeLeaf with
            | error error =>
              simp [prepare, parent, Nat.not_lt.mpr resource, active, wasActive, checked,
                occurrences, sourceCount, Nat.not_lt.mpr fits, leavesEq, bind, Except.bind] at ok
            | ok leaves =>
              have exactLeaves := decodeLeaves_exact leavesEq
              have length : leaves.length = occurrences.length := by simpa using congrArg List.length exactLeaves
              cases empty : leaves.isEmpty <;>
                simp_all [prepare, parent, occurrences, bind, pure, Except.bind, Except.pure,
                  Nat.not_lt.mpr resource, Nat.not_lt.mpr fits, List.isEmpty_iff]
              all_goals
                subst input
                simp_all [pure, Except.pure]
                omega
          · simp [prepare, parent, Nat.not_lt.mpr resource, active, wasActive, checked,
              occurrences, sourceCount, Nat.lt_of_not_ge fits, bind, Except.bind] at ok
        · simp [prepare, parent, Nat.not_lt.mpr resource, active, wasActive, checked,
            occurrences, sourceCount, bind, Except.bind] at ok
  · simp [prepare, Nat.lt_of_not_ge resource, bind, Except.bind] at ok

end Zcash.Validation.Historical.SaplingTreeValidation
