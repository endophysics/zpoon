module

public import Zcash.Validation.Historical.ConcretePedersen
public import Zcash.Validation.Historical.SaplingTreeCompleteness
public import Zcash.Chain.Historical.SelectionProofs
public import Zcash.Pools.Sapling.Recovery.PedersenProofs

@[expose] public section

namespace Zcash.Validation.Historical.ConcretePedersen

open Zcash.Primitives.Pedersen.Protocol (tree emptyRoots emptyRoots_reference)
open Zcash.Pools.Sapling Zcash.Primitives.Historical Zcash.Types
open Zcash.Pools.Orchard.NoteTree (Plan Sinsemilla)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open SaplingTreeValidation (InitialRootAgreement)

/-- The selected profile's root and serialized frontier are compared exactly.
    Other profiles require the same check, not an inferred provenance. -/
theorem profile_iff (profile : Zcash.Network.Historical.Profile) :
    checkProfile profile = true ↔ InitialRootAgreement tree profile := by
  simp only [checkProfile, decide_eq_true_eq, InitialRootAgreement, emptyRoots_reference]
  constructor
  · intro ⟨root, frontier⟩
    exact ⟨root, frontier.symm ▸ NoteTree.Codec.encode_format none⟩
  · intro ⟨root, frontier⟩
    exact ⟨root, (NoteTree.Codec.encode_of_format frontier).symm⟩

theorem stagedPlan (context : SaplingTreeStaged.Context) (job : context.job < 2 ^ 64)
    {prepared projection input} (ok : SaplingTreeValidation.prepare prepared projection = .ok input) :
    SaplingTreeStaged.run (m := Id) exchange context (SaplingTreeValidation.plan prepared projection) =
      .ok (Plan.eval (NoteTree.combine tree) (SaplingTreeValidation.plan prepared projection)) :=
  exchange_eq.symm ▸ SaplingTreeValidation.prepare_run_ideal tree context job prepared projection input ok

theorem finish_checked {blake sinsemilla scope receipts result}
    (ok : finish blake sinsemilla scope receipts = .ok result) :
    checkRecovery scope receipts = .ok () ∧
      MixedBlockValidation.finish blake sinsemilla tree scope receipts = .ok result := by
  cases checked : checkRecovery scope receipts with
  | error e => simp [finish, checked, bind, Except.bind] at ok
  | ok u =>
    cases u
    exact ⟨rfl, by simpa [finish, checked, bind, Except.bind] using ok⟩

theorem staged_checked (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (hash : List Request → List Reply) (truth : ∀ req, Truthful blake req (hash req))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call req replies, history call req = .ok replies → Truthful blake [req] replies)
    {sinsemilla : Sinsemilla}
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    {result : MixedBlockValidation.Accepted}
    (accepted : finishM (m := Id) hash history note job noteJob scope receipts = .ok result) :
    finish blake sinsemilla scope receipts = .ok result := by
  change (match checkRecovery scope receipts with
    | .error e => Except.error e
    | .ok () => MixedBlockValidation.finishM (m := Id) hash history note exchange job noteJob scope receipts) =
      Except.ok result at accepted
  cases checked : checkRecovery scope receipts with
  | error e => rw [checked] at accepted; cases accepted
  | ok u =>
    cases u
    rw [checked] at accepted
    have pureFinished := MixedBlockValidation.finishM_success_truthful blake hash truth history historyTruth
      note noteTruth exchange truthful job noteJob scope receipts result accepted
    simpa [finish, checked, bind, Except.bind] using pureFinished

theorem installed {sha blake sinsemilla before cursor receivedAt scope receipts result}
    (prepared : MixedBlockValidation.PreparedSource sha blake before cursor receivedAt scope)
    (accepted : finish blake sinsemilla scope receipts = .ok result) :
    MixedBlockValidation.SaplingInstallation sha blake tree before cursor receivedAt result :=
  MixedBlockValidation.finish_saplingInstallation prepared (finish_checked accepted).2

end Zcash.Validation.Historical.ConcretePedersen

namespace Zcash.Chain.Historical.SaplingHistory

open Zcash.Validation.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Primitives.Historical (Receipt)
open UtxoProvenance (FixedSaplingStep FixedSaplingHistory SaplingTreeAt)

theorem localStep {sha hash sinsemilla before time scope result} {raw : ByteArray} {receipts : List Receipt}
    (ready : MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ time = .ok scope)
    (accepted : ConcretePedersen.finish hash sinsemilla scope receipts = .ok result) :
    FixedSaplingStep sha hash tree before raw time result :=
  .pure ready (ConcretePedersen.finish_checked accepted).2

theorem localAcceptedCut {sha hash blocks state}
    (history : FixedSaplingHistory sha hash tree blocks state)
    (profile : ConcretePedersen.checkProfile state.profile = true) :
    UtxoProvenance.MixedExecutionHistory sha hash blocks state ∧ CheckedHistory.Chronological blocks ∧
      Inventory blocks state ∧ SaplingTreeAt tree blocks state :=
  history.acceptedCut ((ConcretePedersen.profile_iff state.profile).mp profile)

theorem localRecordedTree {sha hash blocks state n root}
    (history : FixedSaplingHistory sha hash tree blocks state)
    (profile : ConcretePedersen.checkProfile state.profile = true)
    (registered : (anchorValues state.profile blocks)[n]? = some root) :
    ∃ cut, FixedSaplingHistory sha hash tree (blocks.take n) cut ∧ cut.profile = state.profile ∧
      cut.height = n ∧ cut.sapling.current.root = root ∧ Inventory (blocks.take n) cut ∧
      SaplingTreeAt tree (blocks.take n) cut :=
  history.recordedTree ((ConcretePedersen.profile_iff state.profile).mp profile) registered

end Zcash.Chain.Historical.SaplingHistory

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)

/-- A checked selected path still requires its checked ancestry. An imported
    frontier is not a constructor of `BranchHistory`. -/
theorem BranchHistory.localSapling {sha hash sinsemilla path}
    (history : BranchHistory sha hash sinsemilla tree path)
    (profile : ConcretePedersen.checkProfile path.state.profile = true) :
    UtxoProvenance.SaplingTreeAt tree (occurrences path) path.state :=
  history.sapling.tree ((ConcretePedersen.profile_iff path.state.profile).mp profile)

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Selection

open Zcash.Validation.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open Branch

/-- Selection publication retains the checked path (including any rewind and
    replayed suffix). This does not certify ancestry for supplied caches. -/
theorem localSapling {p root s check} (managed : Managed p root s) (sound : Refines p check)
    (concrete : p.pedersen = tree) (ticket : Ticket)
    (profile : ConcretePedersen.checkProfile (publish check s ticket).book.current.active.state.profile = true) :
    let path := (publish check s ticket).book.current.active
    UtxoProvenance.SaplingTreeAt tree (occurrences path) path.state := by
  have observed := (managed.afterPublish sound ticket).history
  change BranchHistory p.sha p.blake p.sinsemilla p.pedersen _ at observed
  rw [concrete] at observed
  exact observed.localSapling profile

end Zcash.Chain.Historical.Selection
