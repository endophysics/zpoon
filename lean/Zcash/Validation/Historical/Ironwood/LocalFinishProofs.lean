module

public import Zcash.Validation.Historical.Ironwood.LocalAuthorizationProofs
public import Zcash.Validation.Historical.Ironwood.LocalFinish
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.StateInvariant
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree (Sinsemilla combine Plan)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

/-- The independent checks made by the selected completion on its returned
scope and receipt vector. The two tree interpreters are those of the run. -/
structure InstalledChecks (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) (result : Accepted) : Prop where
  modern : ∃ inputs computed,
    NoteTreeValidation.prepare result.prepared result.commitments.projection = .ok inputs ∧
    Plan.eval (combine sinsemilla) (NoteTreeValidation.plan inputs computed) = .ok computed ∧
    computed.orchard = result.completion.orchard ∧ computed.ironwood = result.completion.ironwood
  sapling : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
    (SaplingTreeValidation.plan result.prepared result.commitments.projection) = .ok result.after.sapling.current
  sigops : Sigops.agrees result.commitments.projection result.prepared result.receipts = true
  ironwoodRecovery : IronwoodRecovery.check result.commitments.projection result.prepared result.receipts
    result.completion.ironwoodRecovered = .ok ()
  saplingRecovery : SaplingRecovery.check result.commitments.projection result.prepared result.receipts
    result.completion.recovered = .ok ()
  scripts : ScriptExecution.check blake result.commitments.projection result.prepared result.receipts = .ok ()
  joinSplit : ∃ inventory, JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake result.prepared
    result.commitments.projection result.receipts = .ok inventory

theorem finishFor_installedChecks {mode blake sinsemilla pedersen scope receipts result}
    {sprout : Option (SproutReady scope)}
    (accepted : finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok result) :
    InstalledChecks blake sinsemilla pedersen result := by
  obtain ⟨notes, _, _, computed, _, bound, returned, planned, built, choice, _, _, _, sapling, _, scripts, _, js⟩ :=
    finishFor_success_checks mode blake scope receipts result accepted
  obtain ⟨_, inputs, _, sigops, ironwoodRecovery, saplingRecovery⟩ := planNotesFor_success planned
  have same := (NoteTreeValidation.plan_success built).1
  have kept := selectSprout_preserves_receipt_data choice
  obtain ⟨_, _, _, _, _, _, _, installed⟩ := finishFor_success_steps mode blake scope receipts result accepted
  have saplingInstalled := (acceptPrepared_success_completion_rules _ _ _ installed)
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := saplingInstalled
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, installedTree, _⟩ := effects
  refine ⟨⟨notes.inputs, computed, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Accepted.prepared, Accepted.commitments, bound] using inputs
  · simpa only [← same] using built
  · exact (congrArg Completion.orchard kept).symm
  · exact (congrArg Completion.ironwood kept).symm
  · simpa only [Accepted.prepared, Accepted.commitments, bound, installedTree,
      congrArg Completion.sapling kept] using sapling
  · simpa only [Accepted.prepared, Accepted.commitments, bound, returned] using sigops
  · simpa only [Accepted.prepared, Accepted.commitments, bound, returned,
      congrArg Completion.ironwoodRecovered kept, ← same] using ironwoodRecovery
  · simpa only [Accepted.prepared, Accepted.commitments, bound, returned,
      congrArg Completion.recovered kept, ← same] using saplingRecovery
  · simpa only [Accepted.prepared, Accepted.commitments, bound, returned] using scripts
  · simpa only [Accepted.prepared, Accepted.commitments, bound, returned] using js

end Zcash.Validation.Historical.MixedBlockValidation

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Commitments.History (HashCall)
open Blake2b256.Batch (Reply Request Truthful)
open MixedBlockValidation (Accepted PreparedSource SproutReady ReceiptMode)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

/-- The selected inventory is part of the actual returned value. Native mode
has no local Action certificate, and a requested local check cannot disappear
from a success, even when its ordered inventory is empty. -/
def Finished.ActionChecked {check} (mode : ProofMode) (out : Finished check) : Prop :=
  match mode with
  | .native => out.action = none
  | _ => ∃ inventory, out.action = some inventory ∧
      LocalAuthorization.runFor (mode == .fullLocal) check out.result.checked.scope = .ok inventory

def SaplingInventory.Checked {scope : MixedBlockValidation.Prepared} (keys : Option SaplingGroth16.Keys)
    (evidence : Option (SaplingInventory scope)) : Prop :=
  match keys with
  | none => evidence = none
  | some keys => ∃ inventory, evidence = some ⟨keys, inventory⟩ ∧
      SaplingGroth16.checkLocal keys scope = .ok inventory

def Finished.SaplingChecked {check} (keys : Option SaplingGroth16.Keys) (out : Finished check) : Prop :=
  SaplingInventory.Checked keys out.sapling

private theorem checkSapling_success {keys scope evidence}
    (done : checkSapling keys scope = .ok evidence) :
    SaplingInventory.Checked keys evidence := by
  cases keys with
  | none => exact (Except.ok.inj done).symm
  | some keys =>
    cases h : SaplingGroth16.checkLocal keys scope with
    | error e => simp [checkSapling, h, Except.mapError, Except.map] at done
    | ok inv =>
      have same : some ⟨keys, inv⟩ = evidence := by simpa [checkSapling, h, Except.map] using done
      exact ⟨inv, same.symm, h⟩

private theorem complete_success {check mode keys scope sapling action finished} {out : Finished check}
    (s : checkSapling keys scope = .ok sapling) (a : checkAction check mode scope = .ok action)
    (done : complete (scope := scope) mode sapling action finished = .ok out) :
    finished.map Subtype.val = .ok out.result ∧ out.result.checked.scope = scope ∧
      out.SaplingChecked keys ∧ out.ActionChecked mode := by
  cases finished with
  | error e => simp [complete, Except.mapError, bind, Except.bind] at done
  | ok bound =>
    obtain ⟨result, rfl⟩ := bound
    have checkOne := checkSapling_success s
    cases mode with
    | native =>
      have noneAction : action = none := (Except.ok.inj a).symm
      subst action
      have eq : ⟨result, sapling, none⟩ = out := by
        simpa [complete, Except.mapError, bind, Except.bind, pure, Except.pure] using done
      cases eq
      exact ⟨rfl, rfl, checkOne, rfl⟩
    | localOnly =>
      cases ran : LocalAuthorization.run check result.checked.scope with
      | error error => simp [checkAction, ran, Except.mapError, Functor.map, Except.map] at a
      | ok inv =>
        have same : some inv = action := by simpa [checkAction, ran] using a
        subst action
        have eq : ⟨result, sapling, some inv⟩ = out := by
          simpa [complete, Except.mapError, bind, Except.bind, pure, Except.pure] using done
        cases eq
        exact ⟨rfl, rfl, checkOne, inv, rfl, ran⟩
    | fullLocal =>
      cases ran : LocalAuthorization.runFor true check result.checked.scope with
      | error error => simp [checkAction, ran, Except.mapError, Functor.map, Except.map] at a
      | ok inv =>
        have same : some inv = action := by simpa [checkAction, ran] using a
        subst action
        have eq : ⟨result, sapling, some inv⟩ = out := by
          simpa [complete, Except.mapError, bind, Except.bind, pure, Except.pure] using done
        cases eq
        exact ⟨rfl, rfl, checkOne, inv, rfl, ran⟩
    | compare =>
      cases ran : LocalAuthorization.run check result.checked.scope with
      | error error => simp [complete, ran, Except.mapError, Functor.map, Except.map, bind, Except.bind] at done
      | ok inv =>
        have eq : ⟨result, sapling, some inv⟩ = out := by
          simpa [complete, ran, Except.mapError, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] using done
        cases eq
        exact ⟨rfl, rfl, checkOne, inv, rfl, ran⟩

/-- Read the same pure mixed completion, together with the original inventory
checks on precisely the returned scope. -/
theorem finishLocalProofs_success {check mode keys blake sinsemilla pedersen scope receipts out}
    {sprout : Option (SproutReady scope)}
    (done : finishLocalProofs check mode keys blake sinsemilla pedersen scope receipts sprout = .ok out) :
    MixedBlockValidation.finishFor (mode.receiptMode keys.isSome) blake sinsemilla pedersen scope receipts sprout =
      .ok out.result ∧ out.result.checked.scope = scope ∧ out.SaplingChecked keys ∧ out.ActionChecked mode := by
  cases s : checkSapling keys scope with
  | error error => simp [finishLocalProofs, s, bind, Except.bind] at done
  | ok sapling =>
    cases a : checkAction check mode scope with
    | error error => simp [finishLocalProofs, s, a, bind, Except.bind] at done
    | ok action =>
      cases guard : sproutGuard (mode.receiptMode keys.isSome) scope receipts sprout with
      | error error => simp [finishLocalProofs, s, a, guard, bind, Except.bind] at done
      | ok u =>
        cases u
        have completed : complete mode sapling action (MixedBlockValidation.finishBound
            (mode.receiptMode keys.isSome) blake sinsemilla pedersen scope receipts sprout) = .ok out := by
          simpa [finishLocalProofs, s, a, guard, bind, Except.bind] using done
        exact complete_success s a completed

/-- Primitive truth for staging is separate from association. It does not
supply the checked proof verdict or any signature-only provider meaning. -/
theorem finishLocalProofsM_success_truthful {check mode keys blake sinsemilla pedersen}
    (exchange : List Request → List Reply) (truth : ∀ reqs, Truthful blake reqs (exchange reqs))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, history call request = .ok replies → Truthful blake [request] replies)
    (notes : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla notes)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    {job noteJob scope receipts out} {sprout : Option (SproutReady scope)}
    (done : finishLocalProofsM (m := Id) check mode keys exchange history notes sapling job noteJob scope receipts sprout = .ok out) :
    finishLocalProofs check mode keys blake sinsemilla pedersen scope receipts sprout = .ok out := by
  cases s : checkSapling keys scope with
  | error error => simp [finishLocalProofsM, finishWithActionM, s, pure] at done
  | ok localSapling =>
    cases a : checkAction check mode scope with
    | error error => simp [finishLocalProofsM, finishWithActionM, s, a, pure] at done
    | ok action =>
      cases guard : sproutGuard (mode.receiptMode keys.isSome) scope receipts sprout with
      | error error => simp [finishLocalProofsM, finishWithActionM, s, a, guard, pure] at done
      | ok u =>
        cases u
        let mode' := mode.receiptMode keys.isSome
        let staged := MixedBlockValidation.finishBoundM (m := Id) mode' exchange history notes sapling
          job noteJob scope receipts sprout
        have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
        have attach : complete mode localSapling action staged = .ok out := by
          simpa only [finishLocalProofsM, finishWithActionM, s, a, guard, mapId] using done
        cases ran : staged with
        | error error => simp [ran, complete, bind, Except.bind, Except.mapError] at attach
        | ok bound =>
          have finished : MixedBlockValidation.finishForM (m := Id) mode' exchange history notes sapling
              job noteJob scope receipts sprout = .ok bound.val := by
            change staged.map Subtype.val = .ok bound.val
            rw [ran]
            rfl
          have pureFinished := MixedBlockValidation.finishForM_success_truthful mode' blake exchange truth
            history historyTruth notes noteTruth sapling saplingTruth job noteJob scope receipts bound.val finished
          have exactBound : MixedBlockValidation.finishBound mode' blake sinsemilla pedersen scope receipts sprout = .ok bound := by
            unfold MixedBlockValidation.finishFor at pureFinished
            cases h : MixedBlockValidation.finishBound mode' blake sinsemilla pedersen scope receipts sprout with
            | error error => simp [h, Except.map] at pureFinished
            | ok v =>
              have valEq : v.val = bound.val := by simpa [h, Except.map] using pureFinished
              exact congrArg Except.ok (Subtype.ext valEq)
          simpa only [finishLocalProofs, s, a, guard, bind, Except.bind, mode', exactBound, ran] using attach

/-- Accepted local authorization, exact receipt completion and history
installation for the same original cursor and retained parent. -/
structure Finished.Source {check} (mode : ProofMode) (keys : Option SaplingGroth16.Keys)
    (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (cursor : Cursor) (receivedAt : Nat) (out : Finished check) : Prop where
  selected : MixedBlockValidation.SourceWith (mode.receiptMode keys.isSome) sha hash before cursor receivedAt out.result
  prepareBlock : Zcash.Validation.Historical.prepareBlock before out.result.commitments.projection.block
    receivedAt = .ok out.result.prepared
  installation : acceptPrepared out.result.prepared out.result.completion = .ok out.result.after
  residual : ExactNativeReceiptShapes out.result.prepared ((mode.receiptMode keys.isSome).jobs out.result.checked.scope)
    out.result.receipts
  action : out.ActionChecked mode
  sapling : out.SaplingChecked keys
  extendHistory : ∀ {earlier}, CheckedHistory.HistoryOf hash earlier before → CheckedHistory.HistoryOf hash
    (earlier ++ [⟨cursor.bytes.extract cursor.position cursor.limit, out.result.commitments.projection.block,
      before.height + 1, CheckedHistory.PoolRoots.ofState out.result.after⟩]) out.result.after

/-- A source observation plus the complete selected finisher equation on the
actual returned scope, receipts and inventories. The executable checks
(including the selected Sprout route) are not inferred from receipt shapes. -/
structure Finished.Completed {check} (mode : ProofMode) (keys : Option SaplingGroth16.Keys)
    (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (before : State) (cursor : Cursor) (receivedAt : Nat)
    (out : Finished check) : Prop where
  source : out.Source mode keys sha hash before cursor receivedAt
  checked : ∃ sprout, finishLocalProofs check mode keys hash sinsemilla pedersen
    out.result.checked.scope out.result.receipts sprout = .ok out

theorem Finished.Completed.finishFor {check mode keys sha hash sinsemilla pedersen before cursor receivedAt}
    {out : Finished check} (done : out.Completed mode keys sha hash sinsemilla pedersen before cursor receivedAt) :
    ∃ sprout, MixedBlockValidation.finishFor (mode.receiptMode keys.isSome) hash sinsemilla pedersen
      out.result.checked.scope out.result.receipts sprout = .ok out.result := by
  obtain ⟨sprout, checked⟩ := done.checked
  exact ⟨sprout, (finishLocalProofs_success checked).1⟩

theorem Finished.Completed.checks {check mode keys sha hash sinsemilla pedersen before cursor receivedAt}
    {out : Finished check} (done : out.Completed mode keys sha hash sinsemilla pedersen before cursor receivedAt) :
    MixedBlockValidation.InstalledChecks hash sinsemilla pedersen out.result :=
  let ⟨_, checked⟩ := done.finishFor
  MixedBlockValidation.finishFor_installedChecks checked

namespace Finished.Source

variable {check mode keys sha hash before cursor receivedAt} {out : Finished check}

theorem preparation (source : Finished.Source mode keys sha hash before cursor receivedAt out) :
    PreparedSource sha hash before cursor receivedAt out.result.checked.scope :=
  source.selected.1

theorem transition (source : Finished.Source mode keys sha hash before cursor receivedAt out) :
    SourceCompletionRules out.result.prepared out.result.completion out.result.after :=
  source.selected.2.2.2.2

theorem fold (source : Finished.Source mode keys sha hash before cursor receivedAt out)
    (invariant : StateInvariant before) :
    SourcePreparedFold before out.result.commitments.projection.block out.result.prepared :=
  (prepareBlock_success_foldInvariant _ _ _ _ invariant source.prepareBlock).1

theorem invariant (source : Finished.Source mode keys sha hash before cursor receivedAt out)
    (parent : StateInvariant before) : StateInvariant out.result.after :=
  acceptPrepared_preserves_stateInvariant _ _ _ _ _ _ parent source.prepareBlock source.installation

theorem actionPresent (source : Finished.Source mode keys sha hash before cursor receivedAt out)
    (localProofs : mode ≠ .native) :
    ∃ inventory, out.action = some inventory ∧
      LocalAuthorization.runFor (mode == .fullLocal) check out.result.checked.scope = .ok inventory := by
  cases mode with
  | native => exact False.elim (localProofs rfl)
  | localOnly | compare | fullLocal => exact source.action

/-- Full-local completion retains proof and signature verification for every
original covered occurrence in its returned, source-indexed inventory. -/
theorem fullAction (source : Finished.Source .fullLocal keys sha hash before cursor receivedAt out) :
    ∃ inventory, out.action = some inventory ∧ ∀ site ∈ inventory.val, site.Full := by
  obtain ⟨inventory, returned, checked⟩ := source.action
  exact ⟨inventory, returned, LocalAuthorization.runFor_full checked⟩

/-- At the covered-job ordinal in the returned full-local inventory, recover
the exact original transaction and plan, together with the local signature
check. The retained parent invariant is only used to read the ordered
resolved prevouts, not to justify either authorization role. -/
theorem fullActionAt {raw : ByteArray}
    (source : Finished.Source .fullLocal keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt out)
    (parent : StateInvariant before) {i : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[i]? = some job) :
    ∃ inventory site, out.action = some inventory ∧ inventory.val[i]? = some site ∧ site.source.job = job ∧
      site.Full ∧ site.source.Original out.result.prepared out.result.commitments.projection raw ∧
      ActionAuthorization.SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site.source site.plan ∧
      job ∉ (ReceiptMode.actionFull keys.isSome).jobs out.result.checked.scope ∧
      MixedBlockValidation.actionSignatureJob job ∉
        (ReceiptMode.actionFull keys.isSome).jobs out.result.checked.scope := by
  obtain ⟨inventory, returned, checked⟩ := source.action
  obtain ⟨coverage, full⟩ := LocalAuthorization.runFor_policy (full := true) checked
  have indexed : (LocalAuthorization.jobs out.result.checked.scope inventory.fullCoverage)[i]? = some job := by
    simpa only [coverage] using atJob
  obtain ⟨site, atSite, rfl, signed⟩ := inventory.fullAtJob (full rfl) indexed
  have preparation := source.preparation
  obtain ⟨proofOmitted, signaturesOmitted⟩ :=
    site.noNativeAuthorization keys.isSome preparation.binding.2.2.2
  exact ⟨inventory, site, returned, atSite, rfl, signed,
    site.original preparation source.prepareBlock (source.fold parent),
    site.inputs preparation, proofOmitted, signaturesOmitted⟩

end Finished.Source

theorem finishLocalProofs_source {check mode keys sha hash before cursor receivedAt sinsemilla pedersen scope receipts out}
    {sprout : Option (SproutReady scope)}
    (source : PreparedSource sha hash before cursor receivedAt scope)
    (prepared : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (done : finishLocalProofs check mode keys hash sinsemilla pedersen scope receipts sprout = .ok out) :
    Finished.Source mode keys sha hash before cursor receivedAt out := by
  obtain ⟨pureDone, bound, sapling, action⟩ := finishLocalProofs_success done
  let selected := mode.receiptMode keys.isSome
  have shared := MixedBlockValidation.finishFor_success_source selected sha hash before cursor receivedAt
    scope receipts out.result source pureDone
  obtain ⟨_, _, _, _, _, _, _, installed⟩ := MixedBlockValidation.finishFor_success_steps selected hash
    scope receipts out.result pureDone
  exact ⟨shared, by simpa only [Accepted.commitments, Accepted.prepared, bound] using prepared,
    by simpa only [Accepted.prepared, bound] using installed,
    MixedBlockValidation.finishFor_success_exact_shapes pureDone, action, sapling,
    fun prior => MixedBlockValidation.finishFor_success_history selected sha hash before cursor receivedAt
      scope receipts out.result _ source prior pureDone⟩

theorem finishLocalProofs_completed {check mode keys sha hash before cursor receivedAt sinsemilla pedersen scope receipts out}
    {sprout : Option (SproutReady scope)}
    (source : PreparedSource sha hash before cursor receivedAt scope)
    (prepared : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (done : finishLocalProofs check mode keys hash sinsemilla pedersen scope receipts sprout = .ok out) :
    out.Completed mode keys sha hash sinsemilla pedersen before cursor receivedAt := by
  obtain ⟨selected, bound, _, _⟩ := finishLocalProofs_success done
  obtain ⟨_, _, _, returned, _, _, _, _⟩ := MixedBlockValidation.finishFor_success_steps _ _ _ _ _ selected
  refine ⟨finishLocalProofs_source source prepared done, ?_⟩
  subst receipts
  subst scope
  exact ⟨sprout, done⟩

end Zcash.Validation.Historical.Ironwood
