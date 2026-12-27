module

import Zcash.Primitives.Jubjub.GroupHash.Generators
import Zcash.Primitives.RedJubjub.Protocol
meta import Zcash.Primitives.Jubjub.GroupHash.Generators

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Jubjub.GroupHash

example (d : Domain) (m : ByteArray) (i : Counter) (p : Point)
    (ok : findGroupHashAudited d m = some (i, p)) :
    Selected d m i p ∧ Jubjub.group.InSubgroup p :=
  ⟨findGroupHashAudited_iff.mp ok, (findGroupHashAudited_iff.mp ok).1.subgroup⟩

example (j : Fin 6) :
    findGroupHash pedersenDomain (segmentMessage ⟨j.val, by have := j.isLt; omega⟩) = some (segmentBase j) :=
  segmentBase_derived j

example (role : Zcash.Primitives.RedJubjub.Role) (key : Point) (msg sig : ByteArray)
    (ok : Zcash.Primitives.RedJubjub.verifyPoint role.base key msg sig = true) :
    Zcash.Primitives.RedJubjub.ProtocolValid role key msg sig :=
  (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff role key msg sig).mp ok

public def main : IO Unit := do
  let d : Domain := ⟨⟨#[128, 255, 1, 2, 3, 4, 5, 0]⟩, rfl⟩
  let msg : ByteArray := ⟨#[255, 0, 127, 128, 3]⟩
  match evaluated : findGroupHashAudited d msg with
  | none => throw (IO.userError "non-registry input refused")
  | some (i, p) =>
    let checked : Generator d msg := ⟨i, p, evaluated⟩
    -- Independently calculated with Python BLAKE2s and affine Edwards arithmetic.
    let expected : Hash32 := 0x038d6867b6cbf74d5f31a451e2637217e11c14f64d8fc207e415fd4c0d705aa21
    unless i.val == 1 && checked.encoding == expected.toWireBytes &&
        (groupHash d (appendCounter msg 0)).isNone do
      throw (IO.userError "binary point or first-success counter mismatch")
  let spend : Hash32 := 0xd7a1019e6de9b67553bb37d0c21cfd056d65674dcedbddbc305632adaaf2b530
  let segment : Hash32 := 0x2f7ee40c4b56cad891070acbd8d947b75103afa1a11f6a8584714beca33570e9
  unless spendGenerator.encoding == spend.toWireBytes &&
      (segmentGenerator 3).encoding == segment.toWireBytes do
    throw (IO.userError "fixed SpendAuth/segment bytes changed")
  IO.println "ok: Sapling binary first success at 1; SpendAuth and segment 4 encodings"
