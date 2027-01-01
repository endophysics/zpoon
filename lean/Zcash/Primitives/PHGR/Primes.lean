module

public import Zcash.Primitives.PHGR.Field
import Zcash.Primitives.EthLib.Cryptography.Proofs.Pratt
import Mathlib.Tactic.NormNum.Prime

/-! Kernel-checked Lucas certificates for the two historical BN moduli. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography.Pratt

private theorem prime405928799 : Nat.Prime 405928799 := by
  refine prime_of_lucas 405928799 22 [(2, 1), (11, 1), (3691, 1), (4999, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime327599 : Nat.Prime 327599 := by
  refine prime_of_lucas 327599 19 [(2, 1), (19, 1), (37, 1), (233, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime11465965001 : Nat.Prime 11465965001 := by
  refine prime_of_lucas 11465965001 3 [(2, 3), (5, 4), (7, 1), (327599, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime327599

private theorem prime1853641 : Nat.Prime 1853641 := by
  refine prime_of_lucas 1853641 17 [(2, 3), (3, 2), (5, 1), (19, 1), (271, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime4562087 : Nat.Prime 4562087 := by
  refine prime_of_lucas 4562087 5 [(2, 1), (17, 1), (109, 1), (1231, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime173171039 : Nat.Prime 173171039 := by
  refine prime_of_lucas 173171039 13 [(2, 1), (73, 1), (89, 1), (13327, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime1263766531 : Nat.Prime 1263766531 := by
  refine prime_of_lucas 1263766531 10 [(2, 1), (3, 1), (5, 1), (13, 1), (911, 1), (3557, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime35385462869 : Nat.Prime 35385462869 := by
  refine prime_of_lucas 35385462869 2 [(2, 2), (7, 1), (1263766531, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime1263766531

private theorem prime2480874801745591 : Nat.Prime 2480874801745591 := by
  refine prime_of_lucas 2480874801745591 6 [(2, 1), (3, 2), (5, 1), (19, 1), (41, 1), (35385462869, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime35385462869

private theorem prime13427688667394608761327070753331941386769 : Nat.Prime 13427688667394608761327070753331941386769 := by
  refine prime_of_lucas 13427688667394608761327070753331941386769 17 [(2, 4), (3, 1), (7, 1), (11, 1), (1853641, 1), (4562087, 1), (173171039, 1), (2480874801745591, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1853641
  · exact prime4562087
  · exact prime173171039
  · exact prime2480874801745591

theorem q_prime : Nat.Prime q := by
  refine prime_of_lucas 21888242871839275222246405745257275088696311157297823662689037894645226208583 3 [(2, 1), (3, 2), (13, 1), (29, 1), (67, 1), (229, 1), (311, 1), (983, 1), (11003, 1), (405928799, 1), (11465965001, 1), (13427688667394608761327070753331941386769, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime405928799
  · exact prime11465965001
  · exact prime13427688667394608761327070753331941386769

private theorem prime237073 : Nat.Prime 237073 := by
  refine prime_of_lucas 237073 15 [(2, 4), (3, 1), (11, 1), (449, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime93001 : Nat.Prime 93001 := by
  refine prime_of_lucas 93001 14 [(2, 3), (3, 1), (5, 3), (31, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime12048837557 : Nat.Prime 12048837557 := by
  refine prime_of_lucas 12048837557 2 [(2, 2), (7, 2), (661, 1), (93001, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime93001

private theorem prime5156902474397 : Nat.Prime 5156902474397 := by
  refine prime_of_lucas 5156902474397 2 [(2, 2), (107, 1), (12048837557, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime12048837557

private theorem prime1670836401704629 : Nat.Prime 1670836401704629 := by
  refine prime_of_lucas 1670836401704629 2 [(2, 2), (3, 4), (5156902474397, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime5156902474397

private theorem prime41927 : Nat.Prime 41927 := by
  refine prime_of_lucas 41927 5 [(2, 1), (20963, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl
  · norm_num
  · norm_num

private theorem prime1593227 : Nat.Prime 1593227 := by
  refine prime_of_lucas 1593227 2 [(2, 1), (19, 1), (41927, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime41927

private theorem prime639533339 : Nat.Prime 639533339 := by
  refine prime_of_lucas 639533339 2 [(2, 1), (229, 1), (853, 1), (1637, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime65865678001877903 : Nat.Prime 65865678001877903 := by
  refine prime_of_lucas 65865678001877903 5 [(2, 1), (83, 1), (379, 1), (1637, 1), (639533339, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime639533339

private theorem prime13818364434197438864469338081 : Nat.Prime 13818364434197438864469338081 := by
  refine prime_of_lucas 13818364434197438864469338081 3 [(2, 5), (5, 1), (823, 1), (1593227, 1), (65865678001877903, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime1593227
  · exact prime65865678001877903

theorem r_prime : Nat.Prime r := by
  refine prime_of_lucas 21888242871839275222246405745257275088548364400416034343698204186575808495617 5 [(2, 28), (3, 2), (13, 1), (29, 1), (983, 1), (11003, 1), (237073, 1), (405928799, 1), (1670836401704629, 1), (13818364434197438864469338081, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime237073
  · exact prime405928799
  · exact prime1670836401704629
  · exact prime13818364434197438864469338081

instance : Fact q.Prime := ⟨q_prime⟩
instance : Fact r.Prime := ⟨r_prime⟩

end Zcash.Primitives.PHGR
