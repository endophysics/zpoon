module

public import Zcash.Pools.Sapling.Statement.Spec
public import CompPoly.Fields.PrattCertificate
public import CompElliptic.Fields.Sqrt
import CompElliptic.Fields.Residue

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Jubjub

open CompElliptic.Fields

-- Lucas/Pratt certificates for the two pinned, distinct prime moduli.
-- Factor data from FactorDB, checked by the existing CompPoly verifier.
set_option maxRecDepth 18000


private theorem prime10177 : Nat.Prime 10177 := by
  refine PrattCertificate'.out (p := 10177) ⟨7, by reduce_mod_char, ?_⟩
  refine .split [2^6, 3, 53] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 6 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 53 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime12281 : Nat.Prime 12281 := by
  refine PrattCertificate'.out (p := 12281) ⟨3, by reduce_mod_char, ?_⟩
  refine .split [2^3, 5, 307] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 307 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime18329 : Nat.Prime 18329 := by
  refine PrattCertificate'.out (p := 18329) ⟨3, by reduce_mod_char, ?_⟩
  refine .split [2^3, 29, 79] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 29 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 79 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime19861 : Nat.Prime 19861 := by
  refine PrattCertificate'.out (p := 19861) ⟨11, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 5, 331] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 331 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime20921 : Nat.Prime 20921 := by
  refine PrattCertificate'.out (p := 20921) ⟨3, by reduce_mod_char, ?_⟩
  refine .split [2^3, 5, 523] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 523 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime23629 : Nat.Prime 23629 := by
  refine PrattCertificate'.out (p := 23629) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 11, 179] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 179 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime44371 : Nat.Prime 44371 := by
  refine PrattCertificate'.out (p := 44371) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2, 3^2, 5, 17, 29] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 17 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 29 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime47737 : Nat.Prime 47737 := by
  refine PrattCertificate'.out (p := 47737) ⟨5, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3^3, 13, 17] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 13 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 17 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime62701 : Nat.Prime 62701 := by
  refine PrattCertificate'.out (p := 62701) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 5^2, 11, 19] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 19 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime74149 : Nat.Prime 74149 := by
  refine PrattCertificate'.out (p := 74149) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 37, 167] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 37 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 167 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime110573 : Nat.Prime 110573 := by
  refine PrattCertificate'.out (p := 110573) ⟨3, by reduce_mod_char, ?_⟩
  refine .split [2^2, 7, 11, 359] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 359 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime125527 : Nat.Prime 125527 := by
  refine PrattCertificate'.out (p := 125527) ⟨5, by reduce_mod_char, ?_⟩
  refine .split [2, 3, 20921] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 20921 1 _ prime20921 (by reduce_mod_char; decide) (by norm_num)

private theorem prime567097 : Nat.Prime 567097 := by
  refine PrattCertificate'.out (p := 567097) ⟨7, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3, 23629] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 23629 1 _ prime23629 (by reduce_mod_char; decide) (by norm_num)

private theorem prime609743 : Nat.Prime 609743 := by
  refine PrattCertificate'.out (p := 609743) ⟨5, by reduce_mod_char, ?_⟩
  refine .split [2, 7, 97, 449] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 97 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 449 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime859267 : Nat.Prime 859267 := by
  refine PrattCertificate'.out (p := 859267) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2, 3^2, 47737] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 47737 1 _ prime47737 (by reduce_mod_char; decide) (by norm_num)

private theorem prime906349 : Nat.Prime 906349 := by
  refine PrattCertificate'.out (p := 906349) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 47, 1607] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 47 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1607 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime2508409 : Nat.Prime 2508409 := by
  refine PrattCertificate'.out (p := 2508409) ⟨11, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3^4, 7^2, 79] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 4 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 79 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime2529403 : Nat.Prime 2529403 := by
  refine PrattCertificate'.out (p := 2529403) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2, 3, 23, 18329] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 23 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 18329 1 _ prime18329 (by reduce_mod_char; decide) (by norm_num)

private theorem prime2653753 : Nat.Prime 2653753 := by
  refine PrattCertificate'.out (p := 2653753) ⟨5, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3, 110573] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 110573 1 _ prime110573 (by reduce_mod_char; decide) (by norm_num)

private theorem prime2837227 : Nat.Prime 2837227 := by
  refine PrattCertificate'.out (p := 2837227) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2, 3, 7, 43, 1571] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 43 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1571 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)

private theorem prime6566909 : Nat.Prime 6566909 := by
  refine PrattCertificate'.out (p := 6566909) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 37, 44371] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 37 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 44371 1 _ prime44371 (by reduce_mod_char; decide) (by norm_num)

private theorem prime52437899 : Nat.Prime 52437899 := by
  refine PrattCertificate'.out (p := 52437899) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2, 43, 609743] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 43 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 609743 1 _ prime609743 (by reduce_mod_char; decide) (by norm_num)

private theorem prime63690073 : Nat.Prime 63690073 := by
  refine PrattCertificate'.out (p := 63690073) ⟨7, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3, 2653753] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2653753 1 _ prime2653753 (by reduce_mod_char; decide) (by norm_num)

private theorem prime187256983 : Nat.Prime 187256983 := by
  refine PrattCertificate'.out (p := 187256983) ⟨5, by reduce_mod_char, ?_⟩
  refine .split [2, 3, 11, 2837227] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2837227 1 _ prime2837227 (by reduce_mod_char; decide) (by norm_num)

private theorem prime254760293 : Nat.Prime 254760293 := by
  refine PrattCertificate'.out (p := 254760293) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 63690073] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 63690073 1 _ prime63690073 (by reduce_mod_char; decide) (by norm_num)

private theorem prime1036009829 : Nat.Prime 1036009829 := by
  refine PrattCertificate'.out (p := 1036009829) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 7, 499, 74149] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 499 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 74149 1 _ prime74149 (by reduce_mod_char; decide) (by norm_num)

private theorem prime2567293236931 : Nat.Prime 2567293236931 := by
  refine PrattCertificate'.out (p := 2567293236931) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2, 3, 5, 457, 187256983] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 457 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 187256983 1 _ prime187256983 (by reduce_mod_char; decide) (by norm_num)

private theorem prime16356472538621 : Nat.Prime 16356472538621 := by
  refine PrattCertificate'.out (p := 16356472538621) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 5, 23, 62701, 567097] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 23 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 62701 1 _ prime62701 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 567097 1 _ prime567097 (by reduce_mod_char; decide) (by norm_num)

private theorem prime35203613989421 : Nat.Prime 35203613989421 := by
  refine PrattCertificate'.out (p := 35203613989421) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 5, 1699, 1036009829] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1699 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1036009829 1 _ prime1036009829 (by reduce_mod_char; decide) (by norm_num)

private theorem prime431305263804409 : Nat.Prime 431305263804409 := by
  refine PrattCertificate'.out (p := 431305263804409) ⟨13, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3, 7, 2567293236931] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2567293236931 1 _ prime2567293236931 (by reduce_mod_char; decide) (by norm_num)

private theorem prime12954929948106929 : Nat.Prime 12954929948106929 := by
  refine PrattCertificate'.out (p := 12954929948106929) ⟨3, by reduce_mod_char, ?_⟩
  refine .split [2^4, 23, 35203613989421] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 4 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 23 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 35203613989421 1 _ prime35203613989421 (by reduce_mod_char; decide) (by norm_num)

private theorem prime623312455501769069 : Nat.Prime 623312455501769069 := by
  refine PrattCertificate'.out (p := 623312455501769069) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 7, 1361, 16356472538621] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1361 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 16356472538621 1 _ prime16356472538621 (by reduce_mod_char; decide) (by norm_num)

private theorem prime1710050753150114629 : Nat.Prime 1710050753150114629 := by
  refine PrattCertificate'.out (p := 1710050753150114629) ⟨6, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 11, 12954929948106929] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 12954929948106929 1 _ prime12954929948106929 (by reduce_mod_char; decide) (by norm_num)

private theorem prime203928654140967434528233 : Nat.Prime 203928654140967434528233 := by
  refine PrattCertificate'.out (p := 203928654140967434528233) ⟨5, by reduce_mod_char, ?_⟩
  refine .split [2^3, 3^2, 6566909, 431305263804409] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 3 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 6566909 1 _ prime6566909 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 431305263804409 1 _ prime431305263804409 (by reduce_mod_char; decide) (by norm_num)

private theorem prime255074062430788457494141376149 : Nat.Prime 255074062430788457494141376149 := by
  refine PrattCertificate'.out (p := 255074062430788457494141376149) ⟨2, by reduce_mod_char, ?_⟩
  refine .split [2^2, 3, 311, 5521, 19861, 623312455501769069] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 2 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 311 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5521 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 19861 1 _ prime19861 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 623312455501769069 1 _ prime623312455501769069 (by reduce_mod_char; decide) (by norm_num)

theorem rPrime : Nat.Prime jubjubR := by
  unfold jubjubR
  refine PrattCertificate'.out (p := 6554484396890773809930967563523245729705921265872317281365359162392183254199) ⟨6, by reduce_mod_char, ?_⟩
  refine .split [2, 3, 12281, 1710050753150114629, 203928654140967434528233, 255074062430788457494141376149] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 12281 1 _ prime12281 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1710050753150114629 1 _ prime1710050753150114629 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 203928654140967434528233 1 _ prime203928654140967434528233 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 255074062430788457494141376149 1 _ prime255074062430788457494141376149 (by reduce_mod_char; decide) (by norm_num)

theorem qPrime : Nat.Prime jubjubQ := by
  unfold jubjubQ
  refine PrattCertificate'.out (p := 52435875175126190479447740508185965837690552500527637822603658699938581184513) ⟨7, by reduce_mod_char, ?_⟩
  refine .split [2^32, 3, 11, 19, 10177, 125527, 859267, 906349^2, 2508409, 2529403, 52437899, 254760293^2] (fun f hf => ?_) (by norm_num)
  simp at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
  all_goals rw [hf]
  · exact .prime 2 32 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 19 1 _ (by norm_num) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 10177 1 _ prime10177 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 125527 1 _ prime125527 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 859267 1 _ prime859267 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 906349 2 _ prime906349 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2508409 1 _ prime2508409 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2529403 1 _ prime2529403 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 52437899 1 _ prime52437899 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 254760293 2 _ prime254760293 (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime jubjubQ) := ⟨qPrime⟩

/-- Canonical residue arithmetic over the Jubjub base field. -/
abbrev F := ZMod jubjubQ

/-- The selected twisted Edwards parameter, written as a canonical residue. -/
def d : F := 19257038036680949359750312669786877991949435402254120286184196891950884077233

def sqrtMinusOne : F := 3465144826073652318776269530687742778270252468765361963008

theorem d_fraction : d * 10241 = -10240 := by
  unfold d F jubjubQ; reduce_mod_char

theorem sqrtMinusOne_sq : sqrtMinusOne ^ 2 = -1 := by
  unfold sqrtMinusOne F jubjubQ; reduce_mod_char

theorem d_nonsquare : ¬ IsSquare d := by
  rintro ⟨x, h⟩
  have card : Fintype.card F = jubjubQ := ZMod.card _
  refine not_exists_pow_eq_of_pow_ne_one (F := F) (a := d) (n := 2)
    (by rw [card]; exact ⟨(jubjubQ - 1) / 2, by decide⟩) ?_ ?_ ⟨x, (pow_two x).trans h.symm⟩
  · unfold d F jubjubQ; reduce_mod_char; decide
  · rw [card]
    unfold d
    change (19257038036680949359750312669786877991949435402254120286184196891950884077233 :
      ZMod 52435875175126190479447740508185965837690552500527637822603658699938581184513) ^
      26217937587563095239723870254092982918845276250263818911301829349969290592256 ≠ 1
    reduce_mod_char
    decide

/-- Reuse the proved general Tonelli–Shanks implementation, with the exact
32-adic factorization of q - 1 and a kernel-checked primitive root. -/
def sqrtProfile : TonelliShanks F where
  twoAdicity := 32
  oddPart := 12208678567578594777604504606729831043093128246378069236549469339647
  rootOfUnity := 10238227357739495823651030575849232062558860180284477541189508159991286009131
  valid := {
    rootOfUnity_order := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      unfold F jubjubQ
      refine orderOf_eq_prime_pow (p := 2) (n := 31) ?_ ?_
      · reduce_mod_char
        decide
      · reduce_mod_char }

end Zcash.Pools.Sapling.Statement.Jubjub
