module

import Lean.Data.Json
import Std.Data.HashMap
import Zcash.Pools.Orchard.Statement.Balance
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Pools.Orchard.Statement.Balance
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.OrchardActionReplay

open Lean Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def required (value : Option α) (message : String) : Except String α :=
  match value with
  | some a => .ok a
  | none => .error message

private def word (json : Json) : Except String Hash32 := do
  required (Hash32.ofWireBytes (← decodeHex json)) "expected 32 canonical little-endian bytes"

private def field (json : Json) : Except String BaseField := do
  required (decodeBase (← word json)) "noncanonical base field"

private def scalarBits (json : Json) : Except String ScalarBits := do
  let n := (← word json).value
  if h : n < 2 ^ 255 then return ⟨n, h⟩ else throw "out of range scalar bits"

private def point (json : Json) : Except String Point := do
  let values ← json.getArr?
  let #[a, b] := values | throw "expected affine coordinate pair"
  let x ← field a
  let y ← field b
  if nx : x.val ≠ 0 then
    if ny : y.val ≠ 0 then
      if h : baseOfNat (y.val * y.val) = baseOfNat (x.val * x.val * x.val + 5) then
        return .affine x y h nx ny
      else throw "point not on Pallas"
    else throw "nonidentity point with zero y"
  else if y = 0 then return .identity else throw "nonidentity point with zero x"

private def nonidentity (json : Json) : Except String NonidentityPoint := do
  let p ← point json
  if h : p ≠ .identity then return ⟨p, h⟩ else throw "expected nonidentity point"

private def position (json : Json) : Except String UInt32 := do
  let n ← json.getNat?
  if n < 2 ^ 32 then return UInt32.ofNat n else throw "out of range path position"

private def value64 (json : Json) : Except String UInt64 := do
  let n ← json.getNat?
  if n < 2 ^ 64 then return UInt64.ofNat n else throw "out of range note value"

private def path (json : Json) : Except String MerklePath := do
  let siblings ← (← (← json.getObjVal? "siblings").getArr?).toList.mapM field
  if h : siblings.length = 32 then
    return ⟨siblings, h, ← position (← json.getObjVal? "position")⟩
  else throw "wrong path depth"

private def publicInputs (json : Json) : Except String PublicInputs := do
  return {
    anchor := ← field (← json.getObjVal? "anchor")
    cv := ← point (← json.getObjVal? "cv")
    nullifier := ← field (← json.getObjVal? "nullifier")
    rk := ← point (← json.getObjVal? "rk")
    cmx := ← field (← json.getObjVal? "cmx")
    enableSpends := ← json.getObjValAs? Bool "enableSpends"
    enableOutputs := ← json.getObjValAs? Bool "enableOutputs"
    disableCrossAddress := ← json.getObjValAs? (Option Bool) "disableCrossAddress" }

private def witness (json : Json) : Except String AuxiliaryInputs := do
  return {
    path := ← path json
    oldBase := ← nonidentity (← json.getObjVal? "oldBase")
    oldTransmission := ← nonidentity (← json.getObjVal? "oldTransmission")
    oldValue := ← value64 (← json.getObjVal? "oldValue")
    rhoOld := ← field (← json.getObjVal? "rhoOld")
    psiOld := ← field (← json.getObjVal? "psiOld")
    rcmOld := ← scalarBits (← json.getObjVal? "rcmOld")
    cmOld := ← point (← json.getObjVal? "cmOld")
    alpha := ← scalarBits (← json.getObjVal? "alpha")
    ak := ← nonidentity (← json.getObjVal? "ak")
    nk := ← field (← json.getObjVal? "nk")
    rivk := ← scalarBits (← json.getObjVal? "rivk")
    newBase := ← nonidentity (← json.getObjVal? "newBase")
    newTransmission := ← nonidentity (← json.getObjVal? "newTransmission")
    newValue := ← value64 (← json.getObjVal? "newValue")
    psiNew := ← field (← json.getObjVal? "psiNew")
    rcmNew := ← scalarBits (← json.getObjVal? "rcmNew")
    rcv := ← scalarBits (← json.getObjVal? "rcv") }

private structure Replay where
  id : String
  rows : Std.HashMap (List String) Json

private def replay (id : String) (rows : Array Json) : Except String Replay := do
  let mut table := Std.HashMap.emptyWithCapacity rows.size
  for row in rows do
    let key ← row.getObjValAs? (List String) "key"
    if key.isEmpty then throw "Action replay empty request key"
    if table.contains key then throw "Action replay duplicate request"
    table := table.insert key (← row.getObjVal? "result")
  return ⟨id, table⟩

-- These are partial finite interpretations, not a way to inhabit a missing
-- primitive value. `main` requires abort-on-panic before any lookup can run.
@[noinline] private def request (r : Replay) (key : List String) : Json :=
  dbg_trace s!"action-replay-request:{r.id}:{(toJson key).compress}"
  match r.rows[key]? with
  | some result => result
  | none => panic! "Action replay missing request"

private def answer [Inhabited α] (r : Replay) (decode : Json → Except String α)
    (key : List String) : α :=
  match decode (request r key) with
  | .ok value => value
  | .error message => panic! s!"Action replay invalid result: {message}"

private local instance : Inhabited Point := ⟨.identity⟩

private def optional (decode : Json → Except String α) : Json → Except String (Option α)
  | .null => .ok none
  | json => some <$> decode json

private def wire (word : Hash32) : String := encodeHex word.toWireBytes
private def fieldWire (field : BaseField) : String := wire (encodeBase field)
private def scalarWire (s : Scalar) : String := wire (BitVec.ofNat 256 s.val)
private def pointWire (p : Point) : String := wire p.representation

private def bitMessage (m : BitVec n) : String := Id.run do
  let mut bits := ""
  for i in [:n] do
    bits := bits.push (if m.getLsbD i then '1' else '0')
  return bits

private def primitives (r : Replay) : Primitives where
  groupHash d m := answer r point ["groupHash", d, m]
  sinsemillaCommit d s m := answer r (optional point) ["sinsemillaCommit", d, scalarWire s, bitMessage m]
  sinsemillaHashToPoint d m := answer r (optional nonidentity) ["sinsemillaHashToPoint", d, bitMessage m]
  poseidon nk rho := answer r field ["poseidon", fieldWire nk, fieldWire rho]

@[noinline] private def group (r : Replay) (p : Primitives) : GroupOps where
  add a b := answer r point ["add", pointWire a, pointWire b]
  neg a := answer r point ["neg", pointWire a]
  scale s a := answer r point ["scale", scalarWire s, pointWire a]
  valueBase := p.groupHash "z.cash:Orchard-cv" "v"
  randomnessBase := p.groupHash "z.cash:Orchard-cv" "r"
  spendBase := p.groupHash "z.cash:Orchard" "G"

private def claim (name : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error name

private def canonicalRep (x : BaseField) : ScalarBits :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide : pallasQ < 2 ^ 255)⟩

private theorem canonicalRep_field (x : BaseField) : baseOfNat (canonicalRep x).val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private structure PathCheck (p : Primitives) (position level : Nat)
    (leaf : BaseField) (siblings : List BaseField) (anchor : BaseField) where
  ordinary : Bool
  valid : MerkleWalk p true position level leaf siblings anchor

/-- Check the actual chosen canonical representations of the generated path.
A refusal here does not quantify over other representations of the same words. -/
private def checkPath (p : Primitives) (position level : Nat) (leaf anchor : BaseField) :
    (siblings : List BaseField) → Except String (PathCheck p position level leaf siblings anchor)
  | [] => do
    let h ← claim "merklePathValidity" (leaf = anchor)
    return ⟨true, h.down⟩
  | sibling :: rest => do
    let a := canonicalRep leaf
    let b := canonicalRep sibling
    let next := if position % 2 = 0 then p.merkleCRH level a b else p.merkleCRH level b a
    if zero : next = 0 then
      return ⟨false, ⟨a, b, canonicalRep_field leaf, canonicalRep_field sibling, Or.inl ⟨rfl, zero⟩⟩⟩
    let tail ← checkPath p (position / 2) (level + 1) next anchor rest
    return ⟨tail.ordinary, ⟨a, b, canonicalRep_field leaf, canonicalRep_field sibling, Or.inr tail.valid⟩⟩

private structure WithOrdinary (p : Prop) where
  ordinary : Bool
  holds : p

private def commitment [DecidableEq α] (name : String) (actual : Option α) (expected : α) :
    Except String (WithOrdinary (actual = some expected ∨ actual = none)) := do
  if h : actual = none then return ⟨false, Or.inr h⟩
  let h ← claim name (actual = some expected)
  return ⟨true, Or.inl h.down⟩

private structure ActionCheck (g : GroupOps) (p : Primitives) (i : PublicInputs) (w : AuxiliaryInputs) where
  valid : ActionRelation g p .postNu63 i w
  ordinary : Json

private def checkAction (g : GroupOps) (p : Primitives) (i : PublicInputs) (w : AuxiliaryInputs) :
    Except String (ActionCheck g p i w) := do
  let admission ← claim "domain" (i.Admitted .postNu63)
  let old ← commitment "oldNoteCommitmentIntegrity" (w.oldCommitment p) w.cmOld
  let membership : PLift (w.oldValue = 0 ∨ w.path.Valid p w.cmOld.extract i.anchor) × Option Bool ←
    if zero : w.oldValue = 0 then pure (⟨Or.inl zero⟩, none)
    else do
      let trail ← checkPath p w.path.position.toNat 0 w.cmOld.extract i.anchor w.path.siblings
      pure (⟨Or.inr trail.valid⟩, some trail.ordinary)
  let cv ← claim "valueCommitmentIntegrity" (i.cv = g.commit w.rcv.toScalar w.net)
  let nf ← claim "nullifierIntegrity" (i.nullifier = p.deriveNullifier g w.nk w.rhoOld w.psiOld w.cmOld)
  let rk ← claim "spendAuthority" (i.rk = g.add w.ak.val (g.scale w.alpha.toScalar g.spendBase))
  let receiver : WithOrdinary (w.incomingViewingKey p = none ∨
    ∃ ivk : BaseField, w.incomingViewingKey p = some ivk ∧
      w.oldTransmission.val = g.scale ivk.canonicalScalar w.oldBase.val) ←
    match key : w.incomingViewingKey p with
    | none => pure ⟨false, Or.inl key⟩
    | some ivk => do
      let h ← claim "diversifiedAddressIntegrity" (w.oldTransmission.val = g.scale ivk.canonicalScalar w.oldBase.val)
      pure ⟨true, Or.inr ⟨ivk, key, h.down⟩⟩
  let new ← commitment "newNoteCommitmentIntegrity" (w.newCommitment p i) i.cmx
  let spend ← claim "enableSpendCondition" (w.oldValue = 0 ∨ i.enableSpends = true)
  let output ← claim "enableOutputCondition" (w.newValue = 0 ∨ i.enableOutputs = true)
  let cross ← claim "crossAddressCondition" (i.disableCrossAddress = some false ∨
    (w.oldBase.val = w.newBase.val ∧ w.oldTransmission.val = w.newTransmission.val))
  return ⟨⟨admission.down.1, old.holds, membership.1.down, cv.down, nf.down, rk.down, receiver.holds,
      new.holds, spend.down, output.down, fun _ => cross.down⟩,
    Json.mkObj [("oldNote", toJson old.ordinary), ("newNote", toJson new.ordinary),
      ("receiver", toJson receiver.ordinary), ("path", toJson membership.2)]⟩

private structure BundleCheck (g : GroupOps) (p : Primitives)
    (actions : List (PublicInputs × AuxiliaryInputs)) where
  valid : OrderedActions (ActionRelation g p .postNu63) (actions.map Prod.fst) (actions.map Prod.snd)
  ordinary : List Json

private def checkBundle (g : GroupOps) (p : Primitives) :
    (actions : List (PublicInputs × AuxiliaryInputs)) → Except String (BundleCheck g p actions)
  | [] => pure ⟨.nil, []⟩
  | (i, w) :: rest => do
    let head ← checkAction g p i w
    let tail ← checkBundle g p rest
    return ⟨.cons head.valid tail.valid, head.ordinary :: tail.ordinary⟩

private def evaluate (packet : Json) : Except String Json := do
  let id ← packet.getObjValAs? String "id"
  let balance ← packet.getObjValAs? Int "balance"
  let r ← replay id (← (← packet.getObjVal? "replay").getArr?)
  let actions ← (← (← packet.getObjVal? "actions").getArr?).toList.mapM fun row => do
    pure (← publicInputs (← row.getObjVal? "inputs"), ← witness (← row.getObjVal? "witness"))
  if actions.isEmpty then throw "missing Action witnesses"
  let p := primitives r
  let g := group r p
  let result := match checkBundle g p actions with
    | .error clause => [("outcome", toJson "refused"), ("clause", toJson clause)]
    | .ok checked =>
      let witnesses := actions.map Prod.snd
      let inputs := actions.map Prod.fst
      [("outcome", toJson "accepted"),
       ("rows", toJson (inputs.map fun i => i.instanceValues.map fieldWire)),
       ("ordinary", toJson checked.ordinary),
       ("net", toJson (totalNet witnesses)), ("balance", toJson balance),
       ("residual", toJson (residual witnesses balance)),
       ("bindingKey", toJson (pointWire (g.bindingKey (inputs.map (·.cv)) balance)))]
  return Json.mkObj (("id", toJson id) :: result)

def run : IO Unit := do
  unless (← IO.getEnv "LEAN_ABORT_ON_PANIC") = some "1" do
    throw (IO.userError "configure LEAN_ABORT_ON_PANIC=1 for Action primitive replay")
  let data ← (← IO.getStdin).readToEnd
  let result ← IO.ofExcept (Json.parse data >>= Json.getArr? >>= (·.mapM evaluate))
  (← IO.getStdout).putStrLn (Json.arr result).compress

end Tests.OrchardActionReplay

public def main : IO Unit := Tests.OrchardActionReplay.run
