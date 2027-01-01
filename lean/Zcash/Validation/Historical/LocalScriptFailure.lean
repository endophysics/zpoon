module

public import Zcash.Validation.Historical.LocalScriptSource

@[expose] public section

namespace Zcash.Validation.Historical.LocalScript

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Transaction.Transparent.Wire (InputView)
open Zcash.Primitives.Blake2b256 (hash)
open ScriptDigest (TxView)

/-- The selected original input fails under the concrete VM and signature
meanings. Only the earlier input pairs must be valid. -/
def FailsAt (scope : MixedBlockValidation.Prepared) (job : Job) (i : Nat) (cause : VM.Failure) : Prop :=
  ∃ (tx : TxView) (coins : List Output) (wire : InputView) (coin : Output) (events : List VM.Event),
    Site scope job tx coins ∧ tx.Wire ∧ job.txIndex ≠ 0 ∧
    ValidInputs tx job.previousOutputs 0 ((ScriptExecution.spends tx job.txIndex).take i) (coins.take i) ∧
    ScriptExecution.FailedInputSource hash primitives tx job.previousOutputs i wire coin events cause

private theorem failedInputs {tx : TxView} {job : Job} {i j wires coins wire coin events cause}
    (wireFormat : tx.Wire)
    (valid : ValidInputs tx job.previousOutputs i (wires.take j) (coins.take j))
    (atWire : wires[j]? = some wire) (atCoin : coins[j]? = some coin)
    (failed : VM.Runs (ScriptExecution.program tx (i + j) wire coin) events (.error cause))
    (truth : ∀ e ∈ events, VM.Meaning primitives e)
    (messages : ∀ trial digest result, VM.Event.verify trial digest result ∈ events →
      ScriptDigest.DigestSpec hash primitives tx job.previousOutputs (i + j) trial digest)
    (rows : List ScriptInput) (count : Nat) :
    ∃ signing, inputs tx job i wires coins rows count = .error (.script job.txIndex cause ⟨i + j, events, signing⟩) := by
  induction j generalizing i wires coins rows count with
  | zero =>
    cases wires with
    | nil => simp at atWire
    | cons w ws =>
      cases coins with
      | nil => simp at atCoin
      | cons c cs =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atWire atCoin
        subst w c
        simp only [Nat.add_zero] at failed messages ⊢
        obtain ⟨signing, ran⟩ := drive_complete wireFormat failed truth messages [] []
        simp only [ScriptExecution.program, List.reverse_nil, List.nil_append] at ran
        exact ⟨signing, by simp only [inputs, ran]⟩
  | succ j ih =>
    cases wires with
    | nil => simp at atWire
    | cons w ws =>
      cases coins with
      | nil => simp at atCoin
      | cons c cs =>
        simp only [List.take_succ_cons] at valid
        cases valid with
        | next evaluated truthful message tail =>
          obtain ⟨signing, ran⟩ := drive_complete wireFormat ((VM.execute_iff _ _ _ _ _).mpr evaluated)
            truthful message [] []
          simp only [List.reverse_nil, List.nil_append] at ran
          have index : i + (j + 1) = i + 1 + j := by omega
          rw [index] at failed messages ⊢
          obtain ⟨lastSigning, stopped⟩ := ih tail (by simpa using atWire) (by simpa using atCoin)
            failed messages (_ :: rows) (count + additionalFor (w.scriptSig.extract tx.bytes) c.scriptPubKey)
          exact ⟨lastSigning, by simpa [inputs, ran] using stopped⟩

theorem FailsAt.produce {scope job i cause} (failure : FailsAt scope job i cause) :
    ∃ row, row.index = i ∧ produce scope job = .error (.script job.txIndex cause row) := by
  obtain ⟨tx, coins, wire, coin, events, site, format, spend, valid, failed⟩ := failure
  have atWire : (ScriptExecution.spends tx job.txIndex)[i]? = some wire := by
    simpa [ScriptExecution.spends, spend] using failed.selected
  have atCoin : coins[i]? = some coin := by simpa only [site.previous] using failed.spent
  obtain ⟨signing, ran⟩ := failedInputs (i := 0) format valid atWire atCoin
    (by simpa only [ScriptExecution.program, Nat.zero_add] using
      (VM.execute_iff _ _ _ _ _).mpr failed.evaluated) failed.primitive
    (by simpa using failed.message) [] 0
  simp only [Nat.zero_add] at ran
  exact ⟨⟨i, events, signing⟩, rfl, by simp [LocalScript.produce, site.selected, site.admitted, site.coinsAt, ran,
    not_not_intro site.original, bind, Except.bind]⟩

/-- Only the concrete Script interpreter's rejection transfers to this
source predicate; bad associations, transport and signing requests do not. -/
theorem FailsAt.of_produce {sha hash parent raw time scope job tx cause row}
    (prepared : MixedBlockValidation.PreparedSource sha hash parent raw time scope)
    (ran : LocalScript.produce scope job = .error (.script tx cause row)) :
    tx = job.txIndex ∧ FailsAt scope job row.index cause := by
  obtain ⟨selected, coins, wire, coin, site, transaction, bad, _, _, earlier⟩ :=
    produce_script_error prepared ran
  have format := (site.wire prepared).1
  have spend : job.txIndex ≠ 0 := by
    intro cb
    have result : LocalScript.produce scope job =
        .error (.script tx cause row) := ran
    have empty : ScriptExecution.spends selected job.txIndex = [] := by simp [ScriptExecution.spends, cb]
    simp only [LocalScript.produce, site.selected, site.admitted, site.coinsAt, not_not_intro site.original,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, empty, bind, Except.bind] at result
    cases coins <;> simp [inputs, pure, Except.pure] at result
  exact ⟨transaction, selected, coins, wire, coin, row.events, site, format, spend, earlier.valid format, bad⟩

end Zcash.Validation.Historical.LocalScript
