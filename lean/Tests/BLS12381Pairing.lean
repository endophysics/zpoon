module

import Zcash.Primitives.BLS12381.Proofs
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Compress
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
meta import Zcash.Primitives.BLS12381

namespace Tests.BLS12381Pairing

open EthLib.Cryptography.Bls

-- Appendix B, BLS12_381, coefficients e_0 ... e_11 of e(g1, g2):
-- https://www.ietf.org/archive/id/draft-irtf-cfrg-pairing-friendly-curves-11.txt
private def generatorVector : Array Nat := #[
  0x11619b45f61edfe3b47a15fac19442526ff489dcda25e59121d9931438907dfd448299a87dde3a649bdba96e84d54558,
  0x153ce14a76a53e205ba8f275ef1137c56a566f638b52d34ba3bf3bf22f277d70f76316218c0dfd583a394b8448d2be7f,
  0x095668fb4a02fe930ed44767834c915b283b1c6ca98c047bd4c272e9ac3f3ba6ff0b05a93e59c71fba77bce995f04692,
  0x16deedaa683124fe7260085184d88f7d036b86f53bb5b7f1fc5e248814782065413e7d958d17960109ea006b2afdeb5f,
  0x09c92cf02f3cd3d2f9d34bc44eee0dd50314ed44ca5d30ce6a9ec0539be7a86b121edc61839ccc908c4bdde256cd6048,
  0x111061f398efc2a97ff825b04d21089e24fd8b93a47e41e60eae7e9b2a38d54fa4dedced0811c34ce528781ab9e929c7,
  0x01ecfcf31c86257ab00b4709c33f1c9c4e007659dd5ffc4a735192167ce197058cfb4c94225e7f1b6c26ad9ba68f63bc,
  0x08890726743a1f94a8193a166800b7787744a8ad8e2f9365db76863e894b7a11d83f90d873567e9d645ccf725b32d26f,
  0x0e61c752414ca5dfd258e9606bac08daec29b3e2c57062669556954fb227d3f1260eedf25446a086b0844bcd43646c10,
  0x0fe63f185f56dd29150fc498bbeea78969e7e783043620db33f75a05a0a2ce5c442beaff9da195ff15164c00ab66bdde,
  0x10900338a92ed0b47af211636f7cfdec717b7ee43900eee9b5fc24f0000c5874d4801372db478987691c566a8c474978,
  0x1454814f3085f0e6602247671bc408bbce2007201536818c901dbd4d2095dd86c1ec8b888e59611f60a301af7776be3d]

private def coefficients (x : Fp12) : Array Nat :=
  #[x.c0.c0, x.c0.c1, x.c0.c2, x.c1.c0, x.c1.c1, x.c1.c2].foldl
    (fun acc c => acc.push c.c0.val |>.push c.c1.val) #[]

-- Reference powering without a cyclotomic formula or a Frobenius map.
private def pow (x : Fp12) (n : Nat) (acc : Fp12) : Fp12 :=
  if _h : n = 0 then acc else pow (x * x) (n / 2) (if n % 2 = 1 then acc * x else acc)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

#eval show IO Unit from do
  let p : G1 := G1.generator
  let q : G2 := G2.generator
  let e := Zcash.Primitives.BLS12381.pairing p q
  unless coefficients e == generatorVector do
    throw (IO.userError "BLS12-381 generator pairing does not match the published vector")
  let some f := pairFactor (p, q) | throw (IO.userError "generator was treated as infinity")
  unless e.beq (pow f ((Fp.modulus ^ 12 - 1) / Fr.modulus) Fp12.one) do
    throw (IO.userError "BLS12-381 final exponent differs from the exact reference power")
  let positive := #[(p, q), (p, q)]
  let signed := #[(p, q), (p, G2.neg q)]
  unless !Zcash.Primitives.BLS12381.pairingCheck positive &&
      Zcash.Primitives.BLS12381.pairingCheck signed do
    throw (IO.userError "BLS12-381 signed product does not distinguish the right-point sign")
  unless pairingCheckLines (signed.map fun (p, q) => (p, pairingLines q)) do
    throw (IO.userError "BLS12-381 prepared pairing check disagrees on the signed product")
  unless (Zcash.Primitives.BLS12381.pairing G1.zero q).isOne &&
      (Zcash.Primitives.BLS12381.pairing p G2.zero).isOne do
    throw (IO.userError "BLS12-381 pairing at infinity is not one")
  IO.println "BLS12-381: published vector, exact exponent, sign, prepared lines, and infinity passed"

run_cmd do
  let roots := #[``Zcash.Primitives.BLS12381.pairingLaws,
    ``Zcash.Primitives.BLS12381.pairingCheck_iff,
    ``Zcash.Primitives.BLS12381.pairing_neg_right,
    ``Ate.pairing_eq_ateValue, ``finalExponentiation_eq_pow,
    ``G1.toPoint_mulNat, ``G1.toPoint_add, ``G1.compress_uncompress, ``G2.compress_uncompress,
    ``G1.inSubgroup_iff_modulus_smul_eq_zero, ``G2.inSubgroup_iff_modulus_smul_eq_zero]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    let unexpected := axioms.filter fun ax => !([`propext, `Classical.choice, `Quot.sound].contains ax)
    unless unexpected.isEmpty do
      throwError "{root} depends on unexpected axioms: {unexpected}"
    Lean.logInfo m!"{root}: {axioms}"

end Tests.BLS12381Pairing
