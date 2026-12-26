module

import Zcash.Primitives.RedJubjub
meta import Zcash.Primitives.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives.RedJubjub

example (role : Role) (key msg sig : ByteArray) (accepted : verify role key msg sig = true) :
    ∃ p : Jubjub.Represented, Jubjub.encode p = key ∧ Valid role.base p.val msg sig :=
  (verify_iff role key msg sig).mp accepted

private def wire (n : Hash32) := n.toWireBytes

private def readPoint (n : Hash32) : IO Point := do
  let some p := Jubjub.decode (wire n) | throw (IO.userError "noncanonical point")
  unless Jubjub.encode p == wire n do throw (IO.userError "point did not round-trip")
  return p.val

public def main : IO Unit := do
  let g := Coordinates.group
  let mixed ← readPoint 11
  let torsion := g.scale (Int.ofNat jubjubR) mixed
  unless g.nonSmall mixed && g.nonSmall torsion == false && decide (torsion ≠ g.identity) &&
      decide (g.add (g.scale (-3) mixed) (g.scale 3 mixed) = g.identity) do
    throw (IO.userError "full-group scaling lost torsion or sign")
  -- Configured H429 V6, transaction 1. Numerals denote little-endian wire words.
  let input ← readPoint 0xa7969be410e02d61e08475a6169b54d00a056a1366976f2ca2f18969cfdb3ec5
  let first ← readPoint 0xc79bf5028fc73faa0ea42f02365474279c285a74126a8942d8a79142f51ff199
  let second ← readPoint 0xf33cc97c35db1509bc3b00bb2a3f60e846e2407150cc16915c81ab856c7f497e
  let bindingKey := (g.bindingKey [input] [first, second] 50000).representation.toWireBytes
  unless bindingKey == wire 0x92b5acfedcbac1b912139032037905915a0793a3aaf8fc254611722ff289c0fd do
    throw (IO.userError "binding key differs")
  let msg := wire 0x368823a409fa1391b8569600bb934ad74b6692215d5992976dec3e0a72380cea
  let rk := wire 0x71a6d3091a8978b1249b978a205ed42279ac4cc260a844d1dc1f9454ccbca04a
  let spend := wire 0x818bddbe1837a3b65fbb4f176dffd232516b5bf28a9fd141b32de052da4e516e ++
    wire 0x09691e0de7af8e56cfe2e7007fb4206d5e34ada61564af81c708d213ae78c564
  let binding := wire 0x33d20b31204f8196cc16416e959e89a1854f3a15188382c9efcc6e3bb137836c ++
    wire 0x0d61c728a522d5eb1532e8790f3ebc94e3eae23ef658157bb6ba3eff2fb423a8
  unless verify .spendAuth rk msg spend && verify .binding bindingKey msg binding do
    throw (IO.userError "original signature rejected")
  if verify .binding rk msg spend || verify .binding bindingKey (msg.push 0) binding then
    throw (IO.userError "changed role or message accepted")
  IO.println "ok: full-group arithmetic, H429 V6 SpendAuth and derived Binding, changed role and message"
