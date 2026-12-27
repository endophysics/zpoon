module

public import Zcash.Validation.Historical.ConcreteRecovery
public import Zcash.Pools.Sapling.Recovery.Pedersen

@[expose] public section

namespace Zcash.Validation.Historical.ConcretePedersen

open Zcash.Primitives.Pedersen.Protocol (compress tree emptyRoots)
open Zcash.Pools.Sapling Zcash.Primitives.Historical Zcash.Types
open Zcash.Upgrades.Historical (branchId)
open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)

/-- The caller's job, source, phase, level and operands are echoed unchanged.
    No interpretation, reply table or provider is involved. -/
def exchange (r : SaplingTreeStaged.Request) : Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply) :=
  .ok [⟨r, compress r.call.level r.call.left r.call.right⟩]

theorem exchange_eq : exchange = SaplingTreeStaged.idealExchange tree := by
  funext request
  unfold exchange SaplingTreeStaged.idealExchange
  rw [Zcash.Primitives.Pedersen.Protocol.combine_eq]

theorem truthful : SaplingTreeStaged.Truthful tree exchange := by
  rw [exchange_eq]
  intro request replies accepted reply member same
  cases accepted
  simp only [List.mem_singleton] at member
  cases member
  rfl

/-- An empty root or noncanonical genesis frontier supplied in a profile is
    still rejected, even though operations no longer depend on a provider. -/
def checkProfile (profile : Zcash.Network.Historical.Profile) : Bool :=
  let genesis := profile.consensus.genesis
  decide (genesis.emptySaplingRoot = Statement.encodeBase emptyRoots[NoteTree.depth] ∧
    genesis.emptySaplingFrontier = NoteTree.Codec.encode none)

def checkRowsM [Monad m] (observe : Recovery.Trace → Recovery.Operation → ByteArray → Option ByteArray → m Unit)
    (v : ActionAuthorization.TxView) (digest : Hash32) : Nat → List WireV5.Output.View →
    List Recovery.Trace → List RecoveredOutput → m (Except SaplingRecovery.Error Unit)
  | _, [], [], [] => pure (.ok ())
  | i, a :: as, t :: ts, o :: os => do
    if SaplingRecovery.RowAssociated v digest i a t then
      match ← Recovery.checkPedersenM (observe t) (a.materialize v.bytes) t.calls with
      | .error e => return .error (.primitive e)
      | .ok n =>
        if t.sdkPlaintext = n.plaintext then
          if o = n.project i then checkRowsM observe v digest (i+1) as ts os
          else pure (.error .summary)
        else pure (.error .plaintext)
    else pure (.error .association)
  | _, _, _, _ => pure (.error .cardinality)

/-- Run only on a successful, associated V5/V6 coinbase receipt. The ordinary
    finisher still checks presence, failure receipts, all other jobs, and the
    final installed output and ledger. -/
def checkRecoveryM [Monad m] (observe : Recovery.Trace → Recovery.Operation → ByteArray → Option ByteArray → m Unit)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    m (Except MixedBlockValidation.Error Unit) := do
  if !checkProfile scope.prepared.before.profile then return .error (.saplingTree .emptyRoot)
  let some v := SaplingRecovery.selected scope.commitments.projection | return .ok ()
  let [r] := SaplingRecovery.responses receipts | return .ok ()
  unless r.ok do return .ok ()
  unless scope.prepared.effective.sapling.coinbaseNotes = true ∧
      scope.prepared.effective.sapling.plaintextVersion = 2 ∧ v.branch = branchId scope.prepared.era ∧
      SaplingRecovery.jobs scope.prepared = [r.job] ∧ r.job = SaplingRecovery.expected scope.prepared do
    return .error (.saplingRecovery .association)
  let outputs := (SaplingAuthorization.componentOf v).outputs
  let result ← checkRowsM observe v scope.prepared.block.rawSha256 0 outputs r.saplingRecovery r.recoveredOutputs
  return result.mapError .saplingRecovery

def checkRecovery (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except MixedBlockValidation.Error Unit :=
  checkRecoveryM (m := Id) (fun _ _ _ _ => ()) scope receipts

def finish (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except MixedBlockValidation.Error MixedBlockValidation.Accepted := do
  checkRecovery scope receipts
  MixedBlockValidation.finish blake sinsemilla tree scope receipts

def finishM [Monad m] (blake : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    m (Except MixedBlockValidation.Error MixedBlockValidation.Accepted) := do
  match ← checkRecoveryM (fun _ _ _ _ => pure ()) scope receipts with
  | .error e => return .error e
  | .ok () => MixedBlockValidation.finishM blake history note (fun r => pure (exchange r)) job noteJob scope receipts

end Zcash.Validation.Historical.ConcretePedersen
