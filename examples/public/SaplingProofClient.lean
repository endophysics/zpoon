module

import Zcash.Block.Supported.Exec
import Zcash.Primitives.Groth16.Verifier
import Zcash.Validation.Historical.RedJubjub.Route

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Primitives.Groth16
open Zcash.Validation.Historical

-- Consume the selected-key theorem on the actual verifier result, indexed
-- by the exact input and span of the original block, not a decoded proof copy.
private def verifyAt (kind : SaplingCircuitKind) (inputs : kind.Inputs) (raw : ByteArray) (span : Span) :
    Except CheckError (PLift (∃ key : SelectedKey kind,
      selectedKey kind = .ok key ∧ SaplingProofEquation key inputs (span.extract raw))) :=
  match checked : checkSelectedSaplingProof kind inputs (span.extract raw) with
  | .error error => .error error
  | .ok () => .ok ⟨checkSelectedSaplingProof_iff.mp checked⟩

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply the original V6 block containing the selected proofs")
  let raw ← IO.FS.readBinFile path
  let block ← IO.ofExcept ((Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩).mapError reprStr)
  let some (Zcash.Transaction.Supported.View.v6 tx) := block.transactions[1]?
    | throw (IO.userError "expected transaction 1 to be V6")
  let sapling := tx.sapling
  let some spend := sapling.spends[0]? | throw (IO.userError "missing Spend 0")
  let some output := sapling.outputs[0]? | throw (IO.userError "missing Output 0")
  let some spendProof := sapling.spendProofs[0]? | throw (IO.userError "missing Spend proof 0")
  let some outputProof := sapling.outputProofs[0]? | throw (IO.userError "missing Output proof 0")
  let spendInputs ← IO.ofExcept ((RedJubjub.spend (sapling.anchor.map Prod.fst) spend).mapError reprStr)
  let outputInputs ← IO.ofExcept ((RedJubjub.output output).mapError reprStr)
  let _ ← IO.ofExcept ((verifyAt .spend spendInputs.val raw spendProof).mapError reprStr)
  let _ ← IO.ofExcept ((verifyAt .output outputInputs.val raw outputProof).mapError reprStr)
  let changed := { outputInputs.val with cmu := baseOfNat (outputInputs.val.cmu.val + 1) }
  match verifyAt .output changed raw outputProof with
  | .error .equation =>
    IO.println "V6 transaction 1: selected Sapling Spend 0 and Output 0 verified; changed Output instance rejected"
  | _ => throw (IO.userError "changed Output input did not fail at the proof equation")
