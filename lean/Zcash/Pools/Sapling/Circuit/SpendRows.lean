module

public import Zcash.Pools.Sapling.Circuit.OutputRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows

/-- The SDK truncates the BLAKE2s output to 251 bits before variable-base
    multiplication, without ever unpacking a scalar field word. -/
def spendIvkBits : Vector Var 251 := auxSpan 24283 251

/-- The polarities of the selected 251 Boolean expressions, as read from
    the coefficients of the selection rows. The last five bits are unused.
    Matching checks the actual expressions term for term; the Blake
    digest-lifting proof must independently identify the same expressions. -/
def spendIvkInverted : Var → Bool
  | .primary _ => false
  | .aux idx =>
    let i := idx - 24283
    let h : Array Nat := #[0x6b08e647, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x10e527b5, 0xb05688c9, 0x42b533b3, 0x021c2e7b]
    (h[i / 32]?.getD 0).testBit (i % 32)

/-- The mathematical readback uses the SDK's Boolean expressions, not the
    uncomplemented `AllocatedBit` values underneath them. -/
def spendIvkValue (σ : Var → Fr) : Fin (2^251) :=
  ⟨bitsNat (spendIvkBits.toList.map (readSelect σ spendIvkInverted)),
    by simpa using bitsNat_lt (spendIvkBits.toList.map (readSelect σ spendIvkInverted))⟩

def spendAddressRows : List Constraint :=
  mulRows spendLayout.diversifiedBase 24560 spendIvkBits.toList spendIvkInverted

def spendAddressMatches (system : System) : Bool :=
  matchesRegion system 0 (checkedBaseRows spendLayout.authorizationKey 2) &&
  matchesRegion system 24590 (checkedBaseRows spendLayout.diversifiedBase 24541) &&
  matchesRegion system 24610 spendAddressRows

set_option maxRecDepth 10000 in
/-- The selected checked bases and exact PK_d multiplication. The digest
    upstream must establish that these same IVK wires are Boolean and carry
    the 251 low bits of the identified personalized hash. -/
theorem spend_address_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : spendAddressMatches s = true)
    (hb : ∀ b ∈ spendIvkBits.toList, bit (readBit (a.get b)) = a.get b) :
    let w := spendWitness a.get
    w.authorizationKey.WellFormed ∧ group.nonSmall w.authorizationKey = true ∧
    w.diversifiedBase.WellFormed ∧ group.nonSmall w.diversifiedBase = true ∧
    w.transmissionKey = group.scale (Int.ofNat (spendIvkValue a.get).val) w.diversifiedBase := by
  dsimp only
  have h1 : a.get one = 1 := by
    change (a.primary[0]?.getD 0) = 1
    rw [hs.2.1.2.2]
    rfl
  simp only [spendAddressMatches, Bool.and_eq_true] at hm
  obtain ⟨ak, hak, akNonSmall⟩ := checkedBase_reads h1 (holds_region hs hm.1.1)
  obtain ⟨gd, hgd, gdNonSmall⟩ := checkedBase_reads h1 (holds_region hs hm.1.2)
  have ea : (spendWitness a.get).authorizationKey = (ofAffine ak).val := hak.point
  have eg : (spendWitness a.get).diversifiedBase = (ofAffine gd).val := hgd.point
  have ne : spendIvkBits.toList ≠ [] := by
    have hl : spendIvkBits.toList.length = 251 := by simp
    intro eq
    rw [eq] at hl
    contradiction
  obtain ⟨b, bs, eq⟩ := List.ne_nil_iff_exists_cons.mp ne
  have rows := holds_region hs hm.2
  rw [spendAddressRows, eq] at rows
  have hout := mul_reads a.get h1 b bs hgd (eq ▸ hb) spendIvkInverted rows
  have readEq : mulOut spendLayout.diversifiedBase 24560 spendIvkBits.toList = spendLayout.transmissionKey := rfl
  have key := hout.point
  rw [← eq, readEq] at key
  refine ⟨ea ▸ (ofAffine ak).property, ea ▸ akNonSmall,
    eg ▸ (ofAffine gd).property, eg ▸ gdNonSmall, ?_⟩
  change spendLayout.transmissionKey.read a.get = _
  rw [key, eg]
  change _ = Coordinates.scale _ (ofAffine gd).val
  rw [scale_refines _ (ofAffine gd), toAffine_ofAffine,
    show ∀ n : Nat, (Int.ofNat n) • gd = n • gd from natCast_zsmul gd]
  rfl

end Zcash.Pools.Sapling.Circuit
