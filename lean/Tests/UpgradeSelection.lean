module

import Zcash.Validation.Seeded.Exec
meta import Zcash.Validation.Seeded.Exec

namespace Tests.UpgradeSelection

open Zcash.Types Zcash.Pools.Transparent Zcash.Validation.Seeded

private def coinbase (height : UInt32) : Transaction :=
  ⟨10, ByteArray.empty, 4, 0, 0, height, 0, 0, 0, 0, 0, 0, 0, 0,
    [⟨⟨0, 0xffffffff⟩, ByteArray.empty, 0xffffffff, some height⟩], [⟨0, ByteArray.empty⟩]⟩

private def maturityInput (code : UInt8) (height age : UInt32) : PreparationInput :=
  let parent : ParentId := ⟨2, 2, height - 1, 3, 0⟩
  let source : OutPoint := ⟨9, 0⟩
  let output : Output := ⟨1, ByteArray.empty⟩
  let spent : Utxo := ⟨output, height - age, true⟩
  let original := coinbase height
  let spend : Transaction := { original with
    id := 11
    expiry := 0
    inputs := [⟨source, ByteArray.empty, 0xffffffff, none⟩]
    outputs := [output] }
  let footprint : Snapshot :=
    ⟨parent, [⟨source, some spent⟩, ⟨⟨10, 0⟩, none⟩, ⟨⟨11, 0⟩, none⟩]⟩
  let block : Block := ⟨4, parent.blockHash, 0, [original, spend]⟩
  ⟨footprint, block, code, 5, 6, 7⟩

/-- Exercise a transparent policy directly, without package or revision branching
inside the transparent validator. -/
private def spendWithPolicy (policy : MaturityPolicy) (code : UInt8) (height : UInt32) (age : UInt32 := 100) :
    Except KernelError Nat := do
  let plan ← prepareWith policy (maturityInput code height age)
  return plan.changes.length

/-- The seeded composition selects a transparent policy before invoking the
policy-parameterized preparation path. -/
private def spendAtMaturity (code : UInt8) (height : UInt32) (age : UInt32 := 100) : Except KernelError Nat := do
  let policy ← selectedMaturityPolicy code
  spendWithPolicy policy code height age

private def maturityRejected (code : UInt8) (height : UInt32) : Bool :=
  match spendAtMaturity code height with
  | .error .immatureCoinbase => true
  | _ => false

/-- Extend the selected rules at the next boundary, before entering the domain. -/
private def extension : Except KernelError MaturityPolicy := do
  let base ← selectedMaturityPolicy 0
  return { coinbaseMaturity := fun height => base.coinbaseMaturity height + if height ≥ 201 then 2 else 0 }

#guard (spendAtMaturity 1 199).toOption == some 3
#guard (spendAtMaturity 0 200).toOption == some 3
#guard maturityRejected 1 200
#guard maturityRejected 1 201
#guard (match spendAtMaturity 255 201 with | .error .unsupported => true | _ => false)
#guard (spendAtMaturity 1 200 101).toOption == some 3
#guard (extension >>= fun policy => spendWithPolicy policy 0 200).toOption == some 3
#guard (match extension >>= fun policy => spendWithPolicy policy 0 201 101 with
  | .error .immatureCoinbase => true
  | _ => false)
#guard (extension >>= fun policy => spendWithPolicy policy 0 201 102).toOption == some 3

end Tests.UpgradeSelection
