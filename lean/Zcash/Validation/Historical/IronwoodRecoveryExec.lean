module

public import Zcash.Validation.Historical.IronwoodRecoverySpec
public import Zcash.Validation.Historical.Exec
public import Zcash.Pools.Orchard.Recovery.Replay

@[expose] public section

namespace Zcash.Validation.Historical.IronwoodRecovery

open Zcash.Primitives.Historical Zcash.Pools.Orchard Zcash.Types Zcash.Upgrades.Historical

/-- A contradiction in an asserted success is a provider failure, never an
independent finding that this block is permanently invalid. -/
inductive Error where
  | association | cardinality | summary | plaintext | primitive (cause : Recovery.Error)
  deriving Repr, DecidableEq

def checkRows (raw : ByteArray) (digest : Hash32) (branch : Nat) : Nat → List WireV5.Action.View →
    List Recovery.Trace → List RecoveredOutput → Except Error Unit
  | _, [], [], [] => .ok ()
  | index, a :: actions, t :: traces, o :: outputs =>
    if t.rawSha256 = digest ∧ t.branchId = branch ∧ t.actionIndex = index ∧
        t.action = a.span.extract raw then
      match Recovery.check (a.materialize raw) t.calls with
      | .error e => .error (.primitive e)
      | .ok n =>
        if t.sdkPlaintext ≠ n.plaintext then .error .plaintext
        else if o ≠ n.project index then .error .summary
        else checkRows raw digest branch (index + 1) actions traces outputs
    else .error .association
  | _, _, _, _ => .error .cardinality

/-- Select the original head transaction, not the first transaction with
an Ironwood bundle. Empty and non-V6 components entail absence, regardless
of the other transactions and of the old Orchard component. -/
def selected (projection : MixedBlockProjection.Projection) : Option Zcash.Transaction.V6.View :=
  match projection.view.transactions.head? with
  | some (.v6 v) => if v.ironwood.actions = [] then none else some v
  | _ => none

def jobs (prepared : Prepared) := prepared.jobs.filter fun j => j.kind == .ironwoodCoinbaseRecovery

def responses (receipts : List Receipt) := receipts.filter fun r => r.job.kind == .ironwoodCoinbaseRecovery

def expected (prepared : Prepared) : Job :=
  baseJob prepared.before prepared.block .ironwoodCoinbaseRecovery 0 0 [] .empty .empty [] none

/-- Preflight is shared by the pure and staged finalizers after canonical
receipt association. The joined completion list is not read back from a
new invocation of the native provider. -/
def check (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (receipts : List Receipt) (outputs : List RecoveredOutput) : Except Error Unit :=
  if receipts.any (fun r => r.job.kind != .ironwoodCoinbaseRecovery && !r.ironwoodRecovery.isEmpty) then
    .error .association
  else match selected projection with
    | none => if jobs prepared = [] ∧ responses receipts = [] ∧ outputs = [] then .ok () else .error .association
    | some v =>
      match responses receipts with
      | [r] =>
        if prepared.era.hasIronwood = true ∧ v.branchId.toNat = branchId prepared.era ∧
            jobs prepared = [r.job] ∧ r.job = expected prepared ∧ r.ok = true ∧ r.recoveredOutputs = outputs then
          checkRows v.bytes prepared.block.rawSha256 v.branchId.toNat 0 v.ironwood.actions r.ironwoodRecovery outputs
        else .error .association
      | _ => .error .cardinality

end Zcash.Validation.Historical.IronwoodRecovery
