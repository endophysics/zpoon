module

public import Zcash.Pools.Orchard.Recovery.Spec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.IronwoodRecovery

open Zcash.Primitives.Historical Zcash.Pools.Orchard Zcash.Types Zcash.Upgrades.Historical

/-- Only the cryptographic results on this block's observed recovery calls.
Neither the SDK summary nor any success predicate is a primitive premise. -/
def Truthful (p : Recovery.Primitives) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, r.job.kind = .ironwoodCoinbaseRecovery →
    ∀ t ∈ r.ironwoodRecovery, Recovery.Truthful p t.calls

/-- Same Action occurrence, complete authenticated note, and the two
independently returned SDK objects. The raw plaintext includes the full memo. -/
structure Entry (p : Recovery.Primitives) (raw : ByteArray) (digest : Hash32) (branch ordinal : Nat)
    (action : WireV5.Action.View) (trace : Recovery.Trace) (output : RecoveredOutput)
    (note : Recovery.Note) : Prop where
  block : trace.rawSha256 = digest
  epoch : trace.branchId = branch
  index : trace.actionIndex = ordinal
  original : trace.action = action.span.extract raw
  recovered : Recovery.Related p (action.materialize raw) note
  sdk : trace.sdkPlaintext = note.plaintext
  projected : output = note.project ordinal

/-- Equal lengths in addition to indexed lookup exclude a dropped suffix in
any of the three inventories. Duplicated values do not identify positions. -/
structure Inventory (p : Recovery.Primitives) (view : Zcash.Transaction.V6.View) (digest : Hash32)
    (traces : List Recovery.Trace) (outputs : List RecoveredOutput) : Prop where
  traceCount : traces.length = view.ironwood.actions.length
  outputCount : outputs.length = view.ironwood.actions.length
  atAction : ∀ {i : Nat} {a}, view.ironwood.actions[i]? = some a →
    ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧
      Entry p view.bytes digest view.branchId.toNat i a t o n

end Zcash.Validation.Historical.IronwoodRecovery
