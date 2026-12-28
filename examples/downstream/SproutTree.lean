module

public import Zcash.Chain.Historical.SproutProofs
public import Zcash.Pools.Sprout.Groth16Wire.Exec
meta import Zcash.Pools.Sprout.Groth16Wire.Exec
meta import Zcash.Validation.Historical.SproutConstruction

public section

namespace Downstream.SproutTree

open Zcash.Types
open Zcash.Pools.Sprout Zcash.Validation.Historical
open MixedBlockValidation

/-- Use the maintained original-byte route with an interpreted parent. The
proof derives both outputs from the same raw preparation; it does not
authenticate an arbitrary supplied parent or verify JoinSplit proofs. -/
theorem installedExtension {sha blake sinsemilla pedersen before raw time receipts accepted earlier}
    (ok : validateExactSprout sha blake sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted)
    (parent : SproutParentInterprets before.sprout earlier) :
    SproutParentInterprets accepted.after.sprout (earlier ++ accepted.sproutLeaves) ∧
      ∃ (built : SproutConstruction.Result), SproutConstruction.PlanSource accepted.checked.scope built ∧
        accepted.after.sprout.current = built.current ∧ accepted.completion.trace = built.trace := by
  have source := validateExactSprout_source ok
  obtain ⟨built, semantic, current, trace, _⟩ := source.trace
  exact ⟨source.extension parent, built, semantic, current, trace⟩

private def rawDescription (anchor : Hash32) (c0 c1 : Hash32) : Groth16Wire.Value :=
  ⟨⟨0, 0, anchor, (0, 0), (c0, c1), 0, 0, (0, 0)⟩,
    ByteArray.mk (Array.replicate Groth16Wire.proofBytes 0),
    (ByteArray.mk (Array.replicate Groth16Wire.ciphertextBytes 0),
      ByteArray.mk (Array.replicate Groth16Wire.ciphertextBytes 0))⟩

/-- A structural exercise, not a proof-authorization fixture. Start the
interstitial chain at the empty historical anchor while the global append
starts at the actual nonempty parent. Decode both records from one buffer. -/
def structural : Except String (TreeState × List SproutConstruction.TraceRow) := do
  let empty := SproutConstruction.treeState NoteTree.empty
  let base ← (NoteTree.append NoteTree.empty [9]).mapError fun _ => "parent append"
  let first ← (NoteTree.append NoteTree.empty [1, 2]).mapError fun _ => "first interstitial append"
  let bytes := Groth16Wire.append (Groth16Wire.append ByteArray.empty (rawDescription empty.root 1 2))
    (rawDescription (NoteTree.root first) 3 4)
  let (row0, next) ← (Groth16Wire.read ⟨bytes, 0, bytes.size⟩).mapError fun _ => "first JoinSplit encoding"
  let row1 ← (Groth16Wire.readExact next).mapError fun _ => "second JoinSplit encoding"
  let current := SproutConstruction.treeState base
  let parent : SproutState := ⟨current, (∅ : Std.TreeMap Hash32 TreeState).insert empty.root empty, ∅, 0⟩
  let sources : List SproutSource.Occurrence := [⟨1, 0, .groth16 row0⟩, ⟨1, 1, .groth16 row1⟩]
  let global ← (SproutConstruction.appendCurrent current sources).mapError fun _ => "global append"
  let rows ← (SproutConstruction.traceGo parent none ∅ sources).mapError fun _ => "interstitial trace"
  pure (global, rows)

end Downstream.SproutTree

/-- Exit nonzero if the public calculations confuse the global and
interstitial trees, lose a row, or fail to chain through the first output. -/
def main : IO UInt32 := do
  let .ok (global, [first, last]) := Downstream.SproutTree.structural
    | throw (IO.userError "Sprout structural construction failed")
  let distinct := global.root != last.output.state.root
  unless global.leafCount == 5 && last.output.state.leafCount == 4 && distinct &&
      last.origin == .intermediate 0 && last.input.state == first.output.state do
    throw (IO.userError "Sprout structural result disagrees")
  IO.println s!"sprout structural: globalLeaves={global.leafCount} traceRows=2 interstitialLeaves={last.output.state.leafCount} distinct={distinct}"
  return 0
