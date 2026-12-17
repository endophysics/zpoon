module

@[expose] public section

namespace Zcash.Accounting.Seeded

/-- Fixed subsidy schedule for the seeded configured-Regtest deployment;
this describes reward amounts, not the provenance of the supplied parent. -/
def RegtestSubsidy (height : UInt32) : Int :=
  if height.toNat = 0 then 0
  else
    let halvings := (height.toNat + 1) / 288
    if halvings < 30 then (625000000 : Int) / Int.ofNat ((2 : Nat) ^ halvings)
    else 0

end Zcash.Accounting.Seeded
