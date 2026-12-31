module

import Zcash.Pools.Sprout.Circuit.Projection
meta import Zcash.Pools.Sprout.Circuit.Projection

open Zcash.Types Zcash.Pools.Sprout Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sprout.Circuit Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Encoding.Fields (littleEndianValue)

private def require (condition : Bool) (name : String) : IO Unit :=
  unless condition do throw (IO.userError name)

/- Independent reader for the fixed-width inputs to the archived recorder,
   not a projection from an assignment or a source of consensus witnesses. -/
private def word (b : ByteArray) (i : Nat) : Hash32 :=
  BitVec.ofNat 256 (littleEndianValue b i 32)

private def secret (b : ByteArray) (i : Nat) : BitVec 252 :=
  let raw := littleEndianValue b i 32
  BitVec.ofNat 252 (raw % 16 + 16 * (raw / 256))

private def value (b : ByteArray) (i : Nat) : UInt64 :=
  (littleEndianValue b i 8).toUInt64

private def oldNote (b : ByteArray) (slot : Slot) : OldNote :=
  let start := 112 + slot.val * 1061
  let v := value b start
  let sk := secret b (start + 8)
  let offset := fun i => start + 104 + 33 * i
  let position := (List.range NoteTree.depth).foldl (fun pos i =>
    pos + b[offset i + 32]!.toNat * 2 ^ i) 0
  let path : AuthenticationPath := ⟨Vector.ofFn (fun level => word b (offset level.val)),
    ⟨position % 2 ^ NoteTree.depth, Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩
  ⟨⟨prfAddr sk 0, v, word b (start + 40), word b (start + 72)⟩, sk, path, v != 0⟩

private def input (b : ByteArray) : PublicInputs × Witness :=
  let hSig := word b 48
  let phi := secret b 80
  let old := oldNote b
  let new := fun (i : Slot) =>
    let base := 2234 + 72 * i.val
    Note.mk (word b (base + 8)) (value b base) (prfRho phi i hSig) (word b (base + 40))
  let nf := fun i => prfNf (old i).secret (old i).note.rho
  let mac := fun i => prfMac (old i).secret i hSig
  ( { anchor := word b 16, hSig, vpubOld := value b 0, vpubNew := value b 8,
      nullifier0 := nf 0, nullifier1 := nf 1, mac0 := mac 0, mac1 := mac 1,
      commitment0 := (new 0).commitment, commitment1 := (new 1).commitment },
    ⟨old, new, phi⟩ )

private def sameNote (x y : Note) : Bool :=
  x.addressKey == y.addressKey && x.value == y.value && x.rho == y.rho && x.trapdoor == y.trapdoor

private def sameWitness (w w' : Witness) : Bool :=
  w.phi == w'.phi && (List.finRange 2).all fun i =>
    let a := w.old i
    let b := w'.old i
    sameNote (w.new i) (w'.new i) && sameNote a.note b.note && a.secret == b.secret &&
      a.enforcePath == b.enforcePath && a.path.position == b.path.position &&
      a.path.siblings == b.path.siblings

private def exercise (artifact : Artifact.Validated) (dir fixtures name : String) (waiver : Bool) : IO Unit := do
  let bytes ← IO.FS.readBinFile (fixtures ++ "/" ++ name ++ ".witness")
  require (bytes.size == 2378) "source witness extent"
  for i in [0:2] do
    for level in [0:NoteTree.depth] do
      require (bytes[112 + i * 1061 + 104 + 33 * level + 32]!.toNat < 2) "non-Boolean path selector"
  let (p, w) := input bytes
  let old := w.old 0
  require (((old.path.root old.note.commitment != p.anchor) == waiver) &&
    ((old.note.value == 0) == waiver) && (w.old 1).path.root (w.old 1).note.commitment == p.anchor)
    "membership/waiver distinction"
  let a := JoinSplit.produce p w
  require (decide (a.publicInputs = primary p)) "exact leading one and nine public ports"
  require (decide (a.publicInputs ≠ primary {p with mac0 := p.mac1, mac1 := p.mac0})) "MAC slot order"
  require (sameWitness (JoinSplit.project a) w) "recovered semantic witness"
  let original ← IO.ofExcept ((artifact.readAssignment
    (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".assignment"))).mapError reprStr)
  require (a.primary == original.primary && a.aux == original.aux) "archived allocation order and values"
  require (artifact.check a) "constructor failed a recorded constraint"
  IO.println s!"{name}: old={w.oldValue}, new={w.newValue}, vpubOld={p.vpubOld}, vpubNew={p.vpubNew}, waiver={waiver}; exact assignment, ports, projection and all constraints"

/-- Supply the historical recorder outputs and the separately generated
input directory. This check is opt-in; it never runs during proof imports. -/
public def main (args : List String) : IO Unit := do
  let [dir, fixtures] := args | throw (IO.userError "usage: sprout_circuit_artifact <capture-dir> <fixture-dir>")
  let bytes ← IO.FS.readBinFile (dir ++ "/sprout.r1cs")
  let m ← IO.ofExcept ((Artifact.validate bytes).mapError reprStr)
  require (JoinSplit.check m) "captured matrix differs from the generated JoinSplit system"
  IO.println s!"{bytes.size} bytes: {m.system.primaryCount} primary, {m.system.auxCount} auxiliary, {m.system.rows.length} ordered rows including density tail"
  exercise m dir fixtures "sprout-nonzero" false
  exercise m dir fixtures "sprout-zero-waiver" true

#print axioms JoinSplit.check_eq_true
#print axioms Artifact.Validated.check_eq_true
