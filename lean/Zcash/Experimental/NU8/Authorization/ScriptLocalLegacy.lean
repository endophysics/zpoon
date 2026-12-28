module

public import Zcash.Experimental.NU8.Authorization.ScriptLocalPrimitives
public import Zcash.Experimental.NU8.Authorization.LegacyRejectionProofs
public import Zcash.Validation.Historical.ScriptHashDomain

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.ScriptLocal

open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical

/-- The selected record is attached to one ordered original/resolved input.
This works unchanged for empty event lists and for a terminal VM failure. -/
structure V7Input (prim : VM.Primitives) (j i : Nat) (x : Coins.Occurrence)
    (row : Coins.Resolved) (s : Zcash.Transaction.Digest.V7.Computed)
    (v : Zcash.Transaction.Digest.V7.Joined) (bundle : Zcash.Transaction.V7.Transparent.Owned)
    (input : Zcash.Transaction.V7.Transparent.InputView) (record : Legacy.Record)
    (result : Except VM.Failure Unit) : Prop where
  original : Legacy.OriginalJob j i x row s v bundle input record.input
  execution : Legacy.Execution record result
  events : ∀ event ∈ record.events, VM.Meaning prim event

/-- The exact spent coin supplies the outer lock, even when execution enters
a redeem script. `original` retains the variant-0 signing context over the
complete legacy and PQ vector. -/
theorem V7Input.spent {prim j i x row s v bundle input record result}
    (h : V7Input prim j i x row s v bundle input record result) :
    ∃ coin : Zcash.Transaction.Digest.V7.LegacySpentCoin,
      (Coins.signingCoins row).legacy[i]? = some coin ∧
      coin.outpoint = input.data.previousOutput ∧ record.input.lock = coin.output.scriptPubKey := by
  obtain ⟨_, coin, _, _, _, _, _, spent, point, _, job⟩ := h.original
  exact ⟨coin, spent, point, congrArg Legacy.Job.lock job⟩

/-- Covers executed yet untried operands too; skipped code and the dummy
are not signature obligations. -/
theorem V7Input.operands {prim j i x row s v bundle input record result}
    (h : V7Input prim j i x row s v bundle input record result) {site ops stack layout}
    (visit : VM.EvaluationSigning record.input.context record.input.unlock record.input.lock
      record.events site ops stack) (decoded : VM.Layout site ops stack (.ok layout)) :
    ∀ sig ∈ layout.signatures, sig.size = 0 ∨ sig[sig.size - 1]?.getD 0 = 1 :=
  h.original.operands visit decoded

private theorem event_split {α : Type} {xs : List α} {n : Nat} {e : α}
    (atEvent : xs[n]? = some e) : xs = xs.take n ++ e :: xs.drop (n + 1) := by
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp atEvent
  rw [← read, ← List.drop_eq_getElem_cons bound, List.take_append_drop]

/-- The occurrence of a false trial is just as source-bound as a true one.
The continuation is selected by this very result at this very event index. -/
theorem V7Input.verification {mode : Mode} {other j i x row s v bundle input record result}
    (h : V7Input (mode.primitives other) j i x row s v bundle input record result)
    (owned : mode ≠ .hashes) {n : Nat} {trial : VM.Trial} {digest : ByteArray} {b : Bool}
    (atEvent : record.events[n]? = some (.verify trial digest b)) :
    digest = record.input.message.val ∧ VM.VerifyOrigin (.verify trial digest b) ∧
    (b = true ↔ ScriptEcdsa.Valid trial.candidate.key trial.der record.input.message.val) ∧
    (b = false ↔ ¬ ScriptEcdsa.Valid trial.candidate.key trial.der record.input.message.val) ∧
    ∃ k, Legacy.Consumed (Legacy.program record.input) (record.events.take n) (.verify trial k) ∧
      VM.Runs (k b) (record.events.drop (n + 1)) result := by
  obtain ⟨same, source, _, next⟩ := h.original.verification h.execution h.events (event_split atEvent)
  have meaning := mode.verification owned (h.events _ (List.mem_of_getElem? atEvent))
  rw [same] at meaning
  exact ⟨same, source, meaning.1, meaning.2, next⟩

theorem V7Input.hash {mode : Mode} {other j i x row s v bundle input record result}
    (h : V7Input (mode.primitives other) j i x row s v bundle input record result)
    (owned : mode ≠ .ecdsa) {n : Nat} {site : VM.Site} {a : VM.Algorithm} {bytes output : ByteArray}
    (atEvent : record.events[n]? = some (.hash site a bytes output)) :
    output = ScriptHashes.model a bytes ∧ bytes.size ≤ 520 ∧
      Zcash.Primitives.ScriptHash.Sha1.StandardLength bytes.size :=
  ⟨mode.hash_bytes owned (h.events _ (List.mem_of_getElem? atEvent)),
    ScriptHashDomain.evaluation h.execution.1 atEvent⟩

end Zcash.Experimental.NU8.Authorization.ScriptLocal
