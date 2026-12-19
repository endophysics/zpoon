module

public import Zcash.Pools.Sapling.Recovery.Spec
public import Zcash.Validation.Historical.SaplingPlanSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingRecovery

open Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Types
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf format)

/-- The receipt's enclosing job binds the complete candidate and retained parent.
Only primitive results on this occurrence are assumed; neither the SDK result
nor a verdict on this output is a primitive interpretation. -/
def Truthful (p : Recovery.Primitives) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, r.job.kind = .coinbaseRecovery →
    ∀ t ∈ r.saplingRecovery, Recovery.Truthful p t.calls

/-- The same transaction supplies the branch, format, backing buffer and all
five wire fields. `sdkPlaintext` includes the memo; the DTO deliberately does not. -/
structure Entry (p : Recovery.Primitives) (v : TxView) (digest : Hash32) (index : Nat)
    (a : WireV5.Output.View) (t : Recovery.Trace) (o : RecoveredOutput) (n : Recovery.Note) : Prop where
  block : t.rawSha256 = digest
  branch : t.branchId = v.branch
  version : t.format = format v
  ordinal : t.outputIndex = index
  start : t.start = a.span.start
  original : t.output = a.span.extract v.bytes
  recovered : Recovery.Related p (a.materialize v.bytes) n
  plaintext : t.sdkPlaintext = n.plaintext
  projected : o = n.project index

structure Inventory (p : Recovery.Primitives) (v : TxView) (digest : Hash32)
    (traces : List Recovery.Trace) (outputs : List RecoveredOutput) : Prop where
  traceCount : traces.length = (componentOf v).outputs.length
  outputCount : outputs.length = (componentOf v).outputs.length
  atOutput : ∀ {i : Nat} {a}, (componentOf v).outputs[i]? = some a →
    ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧ Entry p v digest i a t o n

end Zcash.Validation.Historical.SaplingRecovery
