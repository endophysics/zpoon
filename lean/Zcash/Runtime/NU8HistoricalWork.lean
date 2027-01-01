module

public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Experimental.NU8.Resources.RouteCapacity
public import Zcash.Validation.Historical.MixedBlockCommitmentsStaged
public import Zcash.Validation.Historical.ConcreteBlakeProofs

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.HistoricalWork

open Zcash.Experimental.NU8 Resources.RouteCapacity Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Chain.Historical Zcash.Primitives
open Zcash.Primitives.Historical (Receipt Job)
open Zcash.Pools.Transparent.Script.VM (Event)

/-- Logical payloads, not an estimate of resident heap bytes. The two
preparation producers retain the current inputs and one 32-byte digest per
occurrence. Duplicate messages count again. No provider wire is constructed. -/
structure Digests where
  calls : Nat := 0
  bytes : Nat := 0
  blocks : Nat := 0
  peak : Nat := 0

def Digests.batch (d : Digests) (sizes : List Nat) (blocks : Nat → Nat) : Digests :=
  ⟨d.calls + sizes.length, d.bytes + sizes.sum, d.blocks + (sizes.map blocks).sum,
    max d.peak (sizes.sum + 32 * sizes.length)⟩

/-- Interpret the worker's actual staged decoder. The next batch depends on
these exact ideal replies, including the two SHA passes and both padded
commitment trees. SHA padding takes nine bytes; BLAKE uses a final block
even for the empty message. -/
@[no_expose] def preparation (sha : Sha256.Interpretation) (job : Nat) (bytes : ByteArray) : Digests :=
  let collect := MixedBlockCommitments.Staged.decodeExactM (m := StateM Digests)
    (fun qs => do
      modify fun d => d.batch (qs.map (·.input.size)) (fun n => (n + 72) / 64)
      return Sha256.Batch.ideal sha qs)
    (fun qs => do
      modify fun d => d.batch (qs.map (·.input.size)) (fun n => max 1 ((n + 127) / 128))
      return Blake2b256.Batch.ideal Blake2b256.Model.hash qs)
    job ⟨bytes, 0, bytes.size⟩
  (collect.run {}).2

def eventBytes : Event → Nat
  | .attempt c => c.site.program.size + c.operand.size + c.key.size
  | .hash site _ input output => site.program.size + input.size + output.size
  | .verify trial digest _ => trial.candidate.site.program.size + trial.candidate.operand.size +
      trial.candidate.key.size + trial.der.size + digest.size

def scriptEvents (r : Receipt) : List Event :=
  r.scriptExecution.toList.flatMap fun script => script.inputs.flatMap fun input => input.events ++ input.signing

def witnessBytes (r : Receipt) : Nat :=
  let j := r.job
  (j.previousOutputs.map (·.scriptPubKey.size)).sum + j.sproutFrontier.size + j.saplingFrontier.size +
    j.orchardFrontier.size + j.ironwoodFrontier.size + (j.sproutAnchorTrees.map (·.frontier.size)).sum +
    ((scriptEvents r).map eventBytes).sum + (r.orchardPlaintexts.map (·.size)).sum +
    (r.anchorTrace.map fun trace => trace.inputFrontier.size + trace.outputFrontier.size).sum

/-- Count the original proof and signature statements, not just the
*filtered* receipts. A hybrid PHGR observation is not a local pairing. -/
def proofCalls (config : ExecutionConfig) (e : Branch.Edge) : Nat :=
  let sprout := e.result.prepared.jobs.countP fun j =>
    j.kind == .sproutGroth16 || (j.kind == .phgr && config.authorization.sproutPhgr == .standalone)
  sprout + (e.result.commitments.projection.block.transactions.map fun tx =>
    tx.saplingSpends.length + tx.saplingCommitments.length +
    tx.orchard.toList.length + tx.ironwood.toList.length).sum

def signatureCalls (tx : Transaction) : Nat :=
  (if tx.joinSplits.isEmpty then 0 else 1) + tx.saplingSpends.length +
    (if tx.saplingSpends.isEmpty && tx.saplingCommitments.isEmpty then 0 else 1) +
    (tx.orchard.toList.map fun b => b.actions.length + 1).sum +
    (tx.ironwood.toList.map fun b => b.actions.length + 1).sum

/-- A retained edge keeps the original source and the typed local result.
In addition to the concrete buffers, reserve logical cells for each
statement, recovery, VM event, and each live parent state. Workspace and
retained inputs are separate from physical spool and reporting extents. -/
@[no_expose] def edge (sha : Sha256.Interpretation) (config : ExecutionConfig) (job : Nat)
    (e : Branch.Edge) : Vector :=
  let rows := e.result.receipts
  let txs := e.result.commitments.projection.block.transactions
  let d := preparation sha job e.source.raw
  let proofs := proofCalls config e
  let signatures := (txs.map signatureCalls).sum
  let recovery := (rows.map (·.recoveredOutputs.length)).sum
  let events := rows.flatMap scriptEvents
  let retained := (rows.map witnessBytes).sum
  let raw := e.source.raw.size
  fun axis => match axis with
  | .scratchBytes => raw + retained + d.peak
  | .retainedPlanBytes => raw + retained
  | .stateCells => Resources.Attempt.stateSize (Acceptance.embed e.before) + rows.length +
      proofs + signatures + recovery + events.length
  | .work .rootCallsReserved => d.calls
  | .work .rootBytesReserved => d.bytes
  | .work .rootBlocksReserved => d.blocks
  | .work .shieldedProofs => proofs
  | .work .shieldedSignatures => signatures
  | .work .oldEvents => events.length
  | .work .retainedEvents => events.length
  | .work .oldSigningCalls => events.countP fun event => match event with | .verify .. => true | _ => false
  | .work .outputReserved => recovery
  | .work .poolOperations => recovery + rows.length
  | .work .materializationReserved => raw + retained
  | _ => 0

/-- Serial startup reserves every prefix occurrence, including repeated
payloads; only workspace peaks are shared. Source tags are logical ordinals,
not transport coordinates. A run need not be supplied to state the budget. -/
@[no_expose] def startup (sha : Sha256.Interpretation) (config : ExecutionConfig) (tag : Branch.Edge → Nat)
    (path : Branch.Path) : Vector :=
  schedule (path.records.reverse.map fun e => edge sha config (tag e) e)

theorem startup_edge {sha config tag path host e}
    (covered : Covers host (startup sha config tag path)) (occurred : e ∈ path.records) :
    Covers host (edge sha config (tag e) e) :=
  covered.trans (schedule_member (List.mem_map_of_mem (List.mem_reverse.mpr occurred)))

/-- Only logical local work. No request or reply reservation is implied by
this vector; the physical command, spool and residuals have separate owners. -/
theorem no_wire (sha config job e) :
    edge sha config job e .requestBytes = 0 ∧ edge sha config job e .replyBytes = 0 := ⟨rfl,rfl⟩

theorem selected_proofs {sha config job e host}
    (room : Covers host (edge sha config job e)) :
    proofCalls config e ≤ host (.work .shieldedProofs) :=
  room (.work .shieldedProofs)

end Zcash.Runtime.NU8Capacity.HistoricalWork
