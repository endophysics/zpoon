module

public import Zcash.Pools.Sprout.Statement.Ed25519
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime
import Zcash.Primitives.EthLib.Cryptography.Proofs.Pratt

@[expose] public section
namespace Zcash.Pools.Sprout.Statement.Ed25519

-- Public factorizations used as certificates, not assumed as axioms.
-- Each modular exponent and product is checked by reduction.
set_option maxRecDepth 8192 in
section

private theorem prime_14741173 : Nat.Prime 14741173 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 14741173 2
    [(2, 2), (3, 2), (409477, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_58964693 : Nat.Prime 58964693 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 58964693 2
    [(2, 2), (14741173, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · norm_num
  · exact prime_14741173

private theorem prime_3044861653679985063343 : Nat.Prime 3044861653679985063343 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 3044861653679985063343 5
    [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (137849, 1), (132667, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_198211423230930754013084525763697 : Nat.Prime 198211423230930754013084525763697 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 198211423230930754013084525763697 5
    [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_58964693
  · exact prime_3044861653679985063343

private theorem prime_292386187 : Nat.Prime 292386187 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 292386187 2
    [(2, 1), (3, 4), (307, 1), (5879, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_213441916511 : Nat.Prime 213441916511 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 213441916511 13
    [(2, 1), (5, 1), (73, 1), (292386187, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_292386187

private theorem prime_1224481 : Nat.Prime 1224481 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 1224481 13
    [(2, 5), (3, 1), (5, 1), (2551, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1257559732178653 : Nat.Prime 1257559732178653 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 1257559732178653 2
    [(2, 2), (3, 1), (7, 1), (23, 1), (1224481, 1), (531581, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1224481
  · norm_num

private theorem prime_4434155615661930479 : Nat.Prime 4434155615661930479 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 4434155615661930479 17
    [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1257559732178653

private theorem prime_172054593956031949258510691 : Nat.Prime 172054593956031949258510691 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 172054593956031949258510691 2
    [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4434155615661930479

private theorem prime_19757330305831588566944191468367130476339 : Nat.Prime 19757330305831588566944191468367130476339 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 19757330305831588566944191468367130476339 2
    [(2, 1), (269, 1), (213441916511, 1), (172054593956031949258510691, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_213441916511
  · exact prime_172054593956031949258510691

private theorem prime_276602624281642239937218680557139826668747 : Nat.Prime 276602624281642239937218680557139826668747 := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 276602624281642239937218680557139826668747 2
    [(2, 1), (7, 1), (19757330305831588566944191468367130476339, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_19757330305831588566944191468367130476339

/-- The standard Ed25519 scalar modulus is prime. -/
theorem ell_prime : Nat.Prime ell := by
  refine EthLib.Cryptography.Pratt.prime_of_lucas 7237005577332262213973186563042994240857116359379907606001950938285454250989 2
    [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1), (276602624281642239937218680557139826668747, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_198211423230930754013084525763697
  · exact prime_276602624281642239937218680557139826668747

end

end Zcash.Pools.Sprout.Statement.Ed25519
