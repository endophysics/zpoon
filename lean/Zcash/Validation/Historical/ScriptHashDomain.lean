module

public import Zcash.Chain.Historical.ScriptExecutionProofs
public import Zcash.Pools.Transparent.Script.VM.Exec
public import Zcash.Primitives.ScriptHash.Sha1
import Zcash.Pools.Transparent.Script.VM.ElementBounds
import Zcash.Pools.Transparent.Script.VM.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptHashDomain

open Zcash.Pools.Transparent.Script Zcash.Primitives.ScriptHash

variable {ctx : VM.Context} {unlock lock : ByteArray} {events : List VM.Event}
  {result : Except VM.Failure Unit} {event : Nat} {site : VM.Site}
  {algorithm : VM.Algorithm} {input output : ByteArray}

/-- The actual indexed VM hash operand satisfies both domains, regardless of
opcode and even if the script later fails. This does not bound transaction
signing preimages: those are not VM `.hash` events. -/
theorem evaluation (run : VM.Evaluation ctx unlock lock events result)
    (atEvent : events[event]? = some (.hash site algorithm input output)) :
    input.size ≤ 520 ∧ Sha1.StandardLength input.size := by
  have size := run.hash_operand_size (List.mem_of_getElem? atEvent)
  exact ⟨size, by unfold Sha1.StandardLength; omega⟩

/-- The same domain follows directly from the original-byte suspension
execution, without interpreting the answers of the hash or verify providers. -/
theorem execute (run : VM.Runs (VM.execute ctx unlock lock) events result)
    (atEvent : events[event]? = some (.hash site algorithm input output)) :
    input.size ≤ 520 ∧ Sha1.StandardLength input.size :=
  evaluation ((VM.execute_iff _ _ _ _ _).mp run) atEvent

end Zcash.Validation.Historical.ScriptHashDomain

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.ScriptHash
open Zcash.Pools.Transparent.Script
open Zcash.Transaction.Transparent.Wire (InputView)
open MixedBlockValidation (Accepted)
open ScriptDigest (TxView)

/-- The occurrence comes from the same accepted input and actual previous
output. This holds for any VM primitive table, including local hash and
signature interpretations installed together. -/
theorem AcceptedInput.hash_operand_domain
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {p : VM.Primitives}
    {state : State} {raw : ByteArray} {receivedAt : Nat} {accepted : Accepted}
    {ordinal i event : Nat} {dto : Transaction} {tx : TxView} {wire : InputView}
    {previous : List Output} {coin : Output} {events : List VM.Event}
    {site : VM.Site} {algorithm : VM.Algorithm} {input output : ByteArray}
    (source : AcceptedInput sha hash p state raw receivedAt accepted ordinal dto tx i wire previous coin events)
    (atEvent : events[event]? = some (.hash site algorithm input output)) :
    input.size ≤ 520 ∧ Sha1.StandardLength input.size :=
  ScriptHashDomain.evaluation source.success.evaluated atEvent

end Zcash.Validation.Historical.ScriptExecution
