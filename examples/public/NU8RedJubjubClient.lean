module

import Zcash.Experimental.NU8.Acceptance.RedJubjub
meta import Zcash.Experimental.NU8.Acceptance.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8.Acceptance.RedJubjub
open Zcash.Experimental.NU8

/-! This client needs only `zcashLean`. Its executable exercises the public
signature-use boundary on the three distinct, genuine H604 authorization
operands. Chain admission and proof verification are separate requirements. -/

example {i j e w} {x : Inputs w} (checked : CheckedInputs i j e x) {site : Site} {u : Use}
    (inPlan : Step.signature site u ∈ x.steps) :
    Zcash.Primitives.RedJubjub.ProtocolValid site.crypto u.key.val u.message.val u.signature :=
  checked.protocolSignature inPlan

example {i j e w} {x : Inputs w} (checked : CheckedInputs i j e x) :
    e.receipts.length = 2*w.spends.length + w.outputs.length + 1 :=
  checked.receiptCount

example {m q child} (installed : Installed m q child) :
    Zcash.Experimental.NU8.Acceptance.Source (meaning m) q child := installed.source

example {j : Authorization.Shielded.Job} {p : Authorization.Shielded.SaplingPlan}
    (wire : j.bundle = .sapling p) (h : supported p = false) (i : Nat)
    (e : Acceptance.MixedShielded.Evidence) :
    (checkJob i (.modern j) e).result = .error (.unsupported "Sapling signature variant") := by
  rw [unsupported_capability wire h]
  rfl

private def operand (pk m lo hi : Hash32) : IO Use := do
  let some key := Jubjub.decode pk.toWireBytes | throw (IO.userError "noncanonical fixture key")
  return ⟨key,⟨m.toWireBytes,by simp⟩,lo.toWireBytes ++ hi.toWireBytes⟩

public def main : IO Unit := do
  -- H604-zero, transaction 1. Words are numerals in little-endian wire order.
  let first ← operand
    0xcf16961534f9dbef85d33eb9f92be8d0d21c9e1e4b3f9a446b818b2a6edad0e2
    0x5c11a25600e17ed62c595c438ec04f86bc449e606600498f846aac71500e8799
    0x193abb2352650b1532eabe2816f5c2716fe1b4d7a95094f52b1efcaba3ff25d2
    0x043b6dce4580b053a0af548bd2bb285fca25c01ca6009074796dafdc2ec8f19e
  let second ← operand
    0xbbff62ac5dc334b65f46973687e7dcacf112e5c490d919da2ede1a799b92de13
    0xb30a51bcdc70840394ac7852526723fe9102c74edf9e813e01745a7bdb0656d2
    0xbfabd16db4c52d47c9e4d183e83e52cceafcee53bdd3315850598bcac0406cc7
    0x01f616811de48f88e1c1e00ddbe90bb45fe715ce577ef975cd822a5053a5f307
  let binding ← operand
    0x532c1a351913f5133cf23a3759c11a65352dda08e227aa65f89576bee0ba33a0
    0xf59056d6c0e1e95beced65630e57a1017db8b3c4932a4d55d464b9e81e814a32
    0xb0b7a161d576f6c4878b04ad5156cdf29e8deb83d766712f1864badaa0ebd3f0
    0x038ced93a5879476f92288c84027d09b01c51935b86e69ddc5f57e228d7999eb
  unless first.verify (.spend 0) && second.verify (.spend 1) && binding.verify .binding do
    throw (IO.userError "genuine V7 signatures rejected")
  if ({first with message := second.message} : Use).verify (.spend 0) || binding.verify (.spend 0) then
    throw (IO.userError "foreign message or role accepted")
  IO.println "ok: genuine V7 SpendAuth slots and independent Binding slot; changed message and role rejected"
