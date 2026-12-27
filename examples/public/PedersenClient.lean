module

import Zcash.Chain.Historical.PedersenRecovery
meta import Zcash.Pools.Sapling.Recovery.Pedersen

open Lean Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Pedersen
open Zcash.Primitives.Jubjub.GroupHash (pedersenDomain diversifyDomain)
open Zcash.Validation.Historical

private def encodeHex (bytes : ByteArray) : String :=
  let digit (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  bytes.data.foldl (fun out b => (out.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

example (r : ScalarBits) (gd pkd : Hash32) (value : UInt64) :
    let point := Protocol.noteCommit r gd pkd value
    Coordinates.group.InSubgroup point ∧ point.u ≠ NoteTree.uncommitted :=
  ⟨Protocol.noteCommit_subgroup r gd pkd value, Protocol.noteCommit_ne_uncommitted r gd pkd value⟩

example : Zcash.Validation.Historical.SaplingTreeStaged.Truthful Protocol.tree ConcretePedersen.exchange :=
  ConcretePedersen.truthful

open Zcash.Primitives.Historical (Receipt)
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)

/-- Use the installed funding list to recover the exact trace and note at
the original output index of an accepted transaction. -/
example {sha hash sinsemilla blocks before raw receivedAt result scope receipts v}
    {r : Receipt} {p : Recovery.Primitives} {i : Nat} {output : WireV5.Output.View}
    (prior : MixedExecutionHistory sha hash blocks before)
    (step : MixedStepObservation sha hash before raw receivedAt result)
    (accepted : ConcretePedersen.finish hash sinsemilla scope receipts = .ok result)
    (selected : SaplingRecovery.selected scope.commitments.projection = some v)
    (response : SaplingRecovery.responses receipts = [r])
    (nonempty : (SaplingAuthorization.componentOf v).outputs ≠ [])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.Residual p t.calls)
    (found : (SaplingAuthorization.componentOf v).outputs[i]? = some output) :
    (∃ t o n, r.saplingRecovery[i]? = some t ∧ result.completion.recovered[i]? = some o ∧
      SaplingRecovery.Entry (Recovery.pedersenPrimitives p) v result.prepared.block.rawSha256 i output t o n) ∧
    ∃ tx, result.prepared.block.transactions.head? = some tx ∧
      SourceFundingSatisfied result.prepared.before.profile.consensus
        (result.prepared.before.height + 1) result.prepared.totalSubsidy tx result.completion.recovered := by
  obtain ⟨rows, _, paid⟩ :=
    ConcretePedersen.funding prior step accepted selected response nonempty residual
  obtain ⟨t, o, n, trace, installed, entry, _⟩ := rows found
  exact ⟨⟨t, o, n, trace, installed, by simpa only [Nat.zero_add] using entry⟩, paid⟩

private def emit (kind name : String) (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj ([("kind", .str kind), ("name", .str name)] ++ fields)).compress

private def pointFields (p : Point) : List (String × Json) :=
  [("u", .str (encodeHex (NoteTree.nodeBytes p.u))), ("v", .str (encodeHex (NoteTree.nodeBytes p.v))),
    ("encoded", .str (encodeHex (Recovery.wire p.representation)))]

private def result : Except Error Point → Json
  | .error .empty => .str "empty"
  | .error .budget => .str "budget"
  | .error .segmentIndex => .str "segmentIndex"
  | .error (.missingBase index) => Json.mkObj [("missingBase", toJson index)]
  | .ok p => Json.mkObj (pointFields p)

private def generic (name : String) (width value budget : Nat) (domain : Domain := pedersenDomain) : IO Unit :=
  emit "hash" name [("width", toJson width), ("message", .str (encodeHex (Recovery.le ((width+7)/8) value))),
    ("budget", toJson budget), ("domain", .str (encodeHex domain.val)),
    ("result", result (run Protocol.derivedSegments ⟨domain,width,BitVec.ofNat width value,budget⟩))]

private def treeCase (name : String) (level : NoteTree.Level) (left right : NoteTree.Node) : IO Unit := do
  let p := Protocol.compressPoint level left right
  let message := NoteTree.packedMessage level left right
  let extract := fun n => Json.str (encodeHex (NoteTree.nodeBytes n))
  emit "tree" name ([("level", toJson level.val), ("left", extract left), ("right", extract right),
    ("message", .str (encodeHex message)), ("transport", (Protocol.compressPacked pedersenDomain message).map extract |>.getD .null),
    ("canonical", extract (Protocol.compress level left right)),
    ("circuit", extract (Protocol.merkleCRH (NoteTree.layer level).val (Protocol.canonicalBits left) (Protocol.canonicalBits right)))] ++
    pointFields p)

public def main : IO Unit := do
  generic "empty" 0 0 6
  for (n,v) in [(1,0),(1,1),(2,1),(3,1),(3,3),(3,4),(3,5),(3,6),(3,7)] do
    generic s!"bits-{n}-{v}" n v 6
  for n in [188,189,190,377,378,379,516,582] do
    generic s!"width-{n}" n (2^n-1 - 2^(n/2)) 6
  generic "budget" 190 (2^189+5) 1
  generic "domain" 12 0x321 6 diversifyDomain
  generic "missing-base" 1135 (2^1134+5) 7
  let maxNode : NoteTree.Node := ⟨jubjubQ-1, by decide⟩
  for i in [:32] do
    let level : NoteTree.Level := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
    treeCase s!"layer-{31-i}" level maxNode (baseOfNat (5+i))
  treeCase "valid" ⟨7,by decide⟩ maxNode (baseOfNat 5)
  treeCase "reversed" ⟨7,by decide⟩ (baseOfNat 5) maxNode
  let packed := NoteTree.packedMessage ⟨7,by decide⟩ maxNode (baseOfNat 5)
  let refusal := fun domain bytes => (Protocol.compressPacked domain bytes).isNone
  emit "transport" "rejected" [("wrongDomain", toJson (refusal diversifyDomain packed)),
    ("short", toJson (refusal pedersenDomain (packed.extract 0 64))),
    ("highBits", toJson (refusal pedersenDomain (packed.set! 64 0xf0))),
    ("long", toJson (refusal pedersenDomain (packed.push 0)))]
  let nc : MerkleBits := ⟨2^255-1, by decide⟩
  emit "circuit" "noncanonical" [("layer", toJson (31 : Nat)), ("left", toJson nc.val), ("right", toJson (9 : Nat)),
    ("u", .str (encodeHex (NoteTree.nodeBytes (Protocol.merkleCRH 31 nc ⟨9, by decide⟩))))]
  let gd : Hash32 := 0xd005
  let pkd : Hash32 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let value := UInt64.ofNat 0x1020304050607080
  let emitNote (name : String) (r : ScalarBits) := do
    let p := Protocol.noteCommit r gd pkd value
    let canonical := Recovery.commitCanonical (Recovery.le 32 r.val) (Recovery.wire gd)
      (Recovery.wire pkd) (Recovery.le 8 value.toNat)
    emit "note" name ([("rcm", toJson r.val), ("value", toJson value.toNat),
      ("gd", .str (encodeHex (Recovery.wire gd))), ("pkd", .str (encodeHex (Recovery.wire pkd))),
      ("canonical", canonical.map (.str ∘ encodeHex) |>.getD .null)] ++ pointFields p)
  emitNote "zero" 0
  emitNote "last-canonical" ⟨jubjubR-1, by decide⟩
  emitNote "modulus" ⟨jubjubR, by decide⟩
  emitNote "wide" ⟨2^252-1, by decide⟩
  emitNote "repeated" 0
  let g := Coordinates.group
  let c := Protocol.valueCommit (UInt64.ofNat 23) (7 : ScalarBits)
  emit "value" "negative-balance" (pointFields (g.bindingKey [] [c] (-23)))
  for i in [:33] do
    let index : Fin (NoteTree.depth+1) := ⟨i % 33, Nat.mod_lt _ (by decide)⟩
    let root := getElem Protocol.emptyRoots index.val index.isLt
    emit "empty" s!"{i}" [("u", .str (encodeHex (NoteTree.nodeBytes root)))]
