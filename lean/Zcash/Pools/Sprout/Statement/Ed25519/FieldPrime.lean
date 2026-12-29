module

public import Zcash.Pools.Sprout.Statement.Ed25519
public import Mathlib.Data.Nat.Prime.Defs
import CompPoly.Fields.PrattCertificate

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

-- Public factorizations of p - 1 and its recursive prime factors; the certificate
-- checker verifies all factors and modular witnesses, independently of their source.

private theorem prime_1923133 : Nat.Prime 1923133 := by
  refine PrattCertificate'.out ⟨(2 : ZMod 1923133), by reduce_mod_char, ?_⟩
  refine .split [2 ^ 2, 3, 43, 3727] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 43 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3727 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime_31757755568855353 : Nat.Prime 31757755568855353 := by
  refine PrattCertificate'.out ⟨(10 : ZMod 31757755568855353), by reduce_mod_char, ?_⟩
  refine .split [2 ^ 3, 3, 31, 107, 223, 4153, 430751] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 31 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 107 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 223 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 4153 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 430751 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime_8574133 : Nat.Prime 8574133 := by
  refine PrattCertificate'.out ⟨(2 : ZMod 8574133), by reduce_mod_char, ?_⟩
  refine .split [2 ^ 2, 3, 7, 103, 991] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 103 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 991 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime_1919519569386763 : Nat.Prime 1919519569386763 := by
  refine PrattCertificate'.out ⟨(2 : ZMod 1919519569386763), by reduce_mod_char, ?_⟩
  refine .split [2, 3, 7, 19, 47 ^ 2, 127, 8574133] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 19 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 47 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 127 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 8574133 1 _ prime_8574133 (by reduce_mod_char; decide) (by norm_num)

private theorem prime_2773320623 : Nat.Prime 2773320623 := by
  refine PrattCertificate'.out ⟨(5 : ZMod 2773320623), by reduce_mod_char, ?_⟩
  refine .split [2, 2437, 569003] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2437 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 569003 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime_72106336199 : Nat.Prime 72106336199 := by
  refine PrattCertificate'.out ⟨(7 : ZMod 72106336199), by reduce_mod_char, ?_⟩
  refine .split [2, 13, 2773320623] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 13 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2773320623 1 _ prime_2773320623 (by reduce_mod_char; decide) (by norm_num)

private theorem prime_75445702479781427272750846543864801 : Nat.Prime 75445702479781427272750846543864801 := by
  refine PrattCertificate'.out ⟨(7 : ZMod 75445702479781427272750846543864801), by reduce_mod_char, ?_⟩
  refine .split [2 ^ 5, 3 ^ 2, 5 ^ 2, 75707, 72106336199, 1919519569386763] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 5 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 75707 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 72106336199 1 _ prime_72106336199 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1919519569386763 1 _ prime_1919519569386763 (by reduce_mod_char; decide) (by norm_num)

private theorem prime_74058212732561358302231226437062788676166966415465897661863160754340907 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 := by
  refine PrattCertificate'.out ⟨(2 : ZMod 74058212732561358302231226437062788676166966415465897661863160754340907), by reduce_mod_char, ?_⟩
  refine .split [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 353 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 57467 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 132049 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1923133 1 _ prime_1923133 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 31757755568855353 1 _ prime_31757755568855353 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 75445702479781427272750846543864801 1 _ prime_75445702479781427272750846543864801 (by reduce_mod_char; decide) (by norm_num)

/-- Curve25519 base-field primality, checked by the existing Pratt certificate checker. -/
theorem p_prime : Nat.Prime p := by
  change Nat.Prime 57896044618658097711785492504343953926634992332820282019728792003956564819949
  refine PrattCertificate'.out ⟨(2 : ZMod 57896044618658097711785492504343953926634992332820282019728792003956564819949), by reduce_mod_char, ?_⟩
  refine .split [2 ^ 2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 65147 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 74058212732561358302231226437062788676166966415465897661863160754340907 1 _ prime_74058212732561358302231226437062788676166966415465897661863160754340907 (by reduce_mod_char; decide) (by norm_num)

end Zcash.Pools.Sprout.Statement.Ed25519
