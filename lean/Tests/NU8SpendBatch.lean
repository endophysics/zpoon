module

import Zcash.Experimental.NU8.Parallel.SpendBatch

namespace Zcash.Experimental.NU8.Parallel.SpendBatch.Tests

private def two : Width := ⟨2, by decide⟩
private def enough : Quota := ⟨2, by decide⟩
private def limited : Quota := ⟨1, by decide⟩

variable {p : Parallel.Plan} (g : Group p) {a b : Member}

private theorem pair_chunks (source : g.members = [a, b]) : g.chunks two = [[a, b]] := by
  rw [Group.chunks, source, partition.eq_def]
  change [a, b] :: partition two [] = [[a, b]]
  rw [partition.eq_def]

/-- The rehearsal is parameterized by the plan's exact two source Actions;
no crypto oracle or alternate caller inventory is installed. -/
example (source : g.members = [a, b]) :
    ∃ r : Execution g two .strict enough, r.verdict = .ok none ∧ r.discrepancies = [0] := by
  unfold Execution
  rw [pair_chunks g source]
  let received : Individuals [a, b] := ⟨[a.receipt true, b.receipt true], rfl⟩
  exact ⟨.individual ⟨false, 0⟩ trivial (by change 2 ≤ 2; decide) received .done, rfl, rfl⟩

example (source : g.members = [a, b]) :
    ∃ r : Execution g two .strict enough, r.verdict = .ok (some b.index) ∧ r.discrepancies = [0] := by
  unfold Execution
  rw [pair_chunks g source]
  let received : Individuals [a, b] := ⟨[a.receipt true, b.receipt false], rfl⟩
  exact ⟨.individual ⟨true, 0⟩ trivial (by change 2 ≤ 2; decide) received .done, rfl, rfl⟩

example (source : g.members = [a, b]) :
    ∃ r : Execution g two .conditional limited, r.verdict = .error (.quota 0 2 1) ∧
      r.observedIndividuals = [] := by
  unfold Execution
  rw [pair_chunks g source]
  exact ⟨.quotaRefusal ⟨false, 0⟩ rfl (by change 1 < 2; decide), rfl, rfl⟩

example (source : g.members = [a, b]) :
    ∃ r : Execution g two .conditional limited, r.verdict = .ok none ∧ r.observedIndividuals = [] := by
  unfold Execution
  rw [pair_chunks g source]
  exact ⟨.certified rfl ⟨⟨true, 0⟩, rfl⟩ .done, rfl, rfl⟩

private def one : Width := ⟨1, by decide⟩

example (source : g.members = [a, b]) :
    ∃ r : Execution g one .conditional limited, r.verdict = .error (.quota 1 1 0) ∧
      r.observedIndividuals = [a.receipt true] := by
  have chunks : g.chunks one = [[a], [b]] := by
    rw [Group.chunks, source, partition.eq_def]
    change [a] :: partition one [b] = [[a], [b]]
    rw [partition.eq_def]
    change [a] :: [b] :: partition one [] = [[a], [b]]
    rw [partition.eq_def]
  unfold Execution
  rw [chunks]
  let received : Individuals [a] := ⟨[a.receipt true], rfl⟩
  exact ⟨.individual ⟨false, 0⟩ rfl (by change 1 ≤ 1; decide) received
    (.quotaRefusal ⟨false, 0⟩ rfl (by change 0 < 1; decide)), rfl, rfl⟩

/-- Toy signed accounting discrepancies, not points, messages, verifier
equations or a forgery. Matching a total does not imply matching each line. -/
private def total (a b : Int) : Int := a * (7 - 5) + b * (3 - 5)

example : (7 : Int) ≠ 5 ∧ (3 : Int) ≠ 5 ∧ total 1 1 = 0 ∧ total 2 3 ≠ 0 := by decide
example (same : Int) : total same same = 0 := by
  change same * 2 + same * (-2) = 0
  rw [← Int.mul_add]
  simp
example : (0 : Int) * (7 - 5) = 0 ∧ (7 : Int) ≠ 5 := by decide

end Zcash.Experimental.NU8.Parallel.SpendBatch.Tests
