module

public import Zcash.Chain.Historical.SinsemillaConsumer
public import Zcash.Primitives.Sinsemilla.Protocol
public import Zcash.Validation.Historical.NoteTreeCompleteness

public section

namespace Zcash.Chain.Historical.Sinsemilla

open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives.Sinsemilla
open Zcash.Primitives.Pallas
open Zcash.Pools.Orchard.NoteTree (domain packedBits)
open Zcash.Pools.Orchard.Statement.Point (extract)

/-- The locally produced singleton (including its original request) is the
result of the specified Q and S derivations, not a native observation. -/
theorem protocolExchange :
    NoteTreeStaged.Truthful tree ConcreteSinsemilla.exchange ∧
    ∀ request : NoteTreeStaged.Request,
      let c := request.call
      ∃ output, (derivedPoint GroupHash.hash domain (packedBits c.level c.left c.right) (by decide)).map
        (Option.map extract) = some output ∧
        ConcreteSinsemilla.exchange request = .ok [⟨request, output⟩] := by
  refine ⟨ConcreteSinsemilla.truthful, fun req => ?_⟩
  exact ⟨_, protocol.compression req.call.level req.call.left req.call.right,
    ConcreteSinsemilla.exchange_eq req⟩

/-- For admitted inputs the existing round and position limits suffice
for the actual local exchange. The inner result can still reject the parent
or the independently supplied redundant comparison. -/
theorem preparedRun (context : NoteTreeStaged.Context) (job : context.job < 2 ^ 64)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (inputs : NoteTreeValidation.Inputs) (native : Completion)
    (ok : NoteTreeValidation.prepare prepared projection = .ok inputs) :
    NoteTreeStaged.run (m := Id) ConcreteSinsemilla.exchange context (NoteTreeValidation.plan inputs native) =
      .ok (Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Orchard.NoteTree.combine tree)
        (NoteTreeValidation.plan inputs native)) := by
  have exchange : ConcreteSinsemilla.exchange = NoteTreeStaged.idealExchange tree :=
    funext ConcreteSinsemilla.exchange_eq
  rw [exchange]
  exact NoteTreeValidation.prepare_run_ideal tree context job prepared projection inputs native ok

/-- The interpretation selected for every local step in the same history
is also the one obtained from protocol GroupHash bytes. -/
theorem History.protocolCut {sha blake pedersen path} (history : History sha blake pedersen path) :
    TreeMeaning GroupHash.hash tree ∧ NoteTreeValidation.InitialRootAgreement tree ∧
    CheckedHistory.HistoryOf blake (Branch.occurrences path) path.state ∧
    FixedNoteHistory sha blake tree (Branch.occurrences path) path.state ∧
    ∀ pool, ShieldedHistory.Inventory pool (Branch.occurrences path) path.state ∧
      CheckedTree tree pool (Branch.occurrences path) path.state :=
  ⟨protocol.compression, initialRoot, history.acceptedCut⟩

end Zcash.Chain.Historical.Sinsemilla
