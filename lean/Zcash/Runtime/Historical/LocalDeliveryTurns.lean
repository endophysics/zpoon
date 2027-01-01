module

public import Zcash.Runtime.Historical.WorkerAttemptOwned
public import Zcash.Runtime.Historical.WorkerHashLaws
import all Zcash.Runtime.Historical.WorkerCompletionTurns
import all Zcash.Runtime.Historical.WorkerCompletion
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.JoinSplitPlan.Staged
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStaged
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery

open WorkerPreparation WorkerCompletion WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Blake2b256.Batch (Request Reply)

/-- The selected BLAKE, history and tree exchanges compute their ideal
replies without touching references or changing the world. -/
structure InProcess (p : Interpreters) (calls : Exchanges Transport) : Prop where
  blake : ∀ req s, (calls.blake req).run s = .ok (.ok (Blake2b256.Batch.ideal p.blake req)) s
  history : ∀ call req s, (calls.history call req).run s =
    .ok (.ok (BranchStagedIO.historyExchange p.blake call req)) s
  note : ∀ req s, (calls.note req).run s = .ok (.ok (NoteTreeStaged.idealExchange p.sinsemilla req)) s
  sapling : ∀ req s, (calls.sapling req).run s = .ok (.ok (SaplingTreeStaged.idealExchange p.pedersen req)) s

/-- The Sprout owner changes authorization only; the low signing lane has
exactly the BLAKE implementation issued for this attempt. -/
private theorem baseBlake {providers : Providers} {b base : Backend Transport}
    (route : b = withSproutGroth16 providers base) : b.blake = base.blake := by
  rw [route]
  unfold withSproutGroth16
  split <;> rfl

theorem InProcess.ofIssuedLocal {p providers b base capture rounds noteJob rows finished}
    (issued : Returned (backend providers) b) (route : b = withSproutGroth16 providers base)
    (hash : providers.localHash = true) (sha : p.sha = Sha256.hash) (blake : p.blake = Blake2b256.hash)
    (sinsemilla : p.sinsemilla = Sinsemilla.tree) (pedersen : p.pedersen = Pedersen.Protocol.tree)
    (trees : providers.state.trees = true) (verdicts : providers.state.verdicts = true) :
    InProcess p (completedCalls providers.state (callsFor providers base.blake capture rounds noteJob rows) finished) := by
  have digests := issuedLocalDigests hash sha blake issued
  have enabled : providers.state.enabled = true := by simp [LocalState.Mode.enabled, trees]
  simp only [completedCalls, enabled, stateExchanges, trees, verdicts, ↓reduceIte, callsFor_blake]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro requests s
    change (localScriptBlake (capture.exchange base.blake) requests).run s = _
    unfold localScriptBlake
    split
    · rw [blake]
      rfl
    · rename_i low
      have low := Nat.lt_of_not_ge low
      simpa only [ScriptTrace.Capture.exchange, low, ↓reduceIte, ← baseBlake route] using digests.blake requests s
  · intro call req s
    rw [blake]
    rfl
  · intro req s
    rw [sinsemilla]
    change EST.Out.ok (Except.ok (ConcreteSinsemilla.exchange req)) s =
      .ok (.ok (NoteTreeStaged.idealExchange Sinsemilla.tree req)) s
    rw [ConcreteSinsemilla.exchange_eq]
    rfl
  · intro req s
    rw [pedersen]
    change EST.Out.ok (Except.ok (ConcretePedersen.exchange req)) s =
      .ok (.ok (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree req)) s
    rw [ConcretePedersen.exchange_eq]

/-- No capacity or coordinate premise is needed to serve a pure turn. The
scheduler still performs the same intrinsic checks on the returned data. -/
private def Pure (schedule : Schedule α) : Prop :=
  ∀ t ∈ schedule.turns, ∀ s, t.run s s

private theorem Pure.value (a : α) : Pure (pure a) := by
  intro t entered
  cases entered

private theorem Pure.bind {a : Schedule α} {next : α → Schedule β}
    (first : Pure a) (later : ∀ x, Pure (next x)) : Pure (a >>= next) := by
  intro t entered
  change t ∈ a.turns ++ (next a.value).turns at entered
  exact (List.mem_append.mp entered).elim (first t) (later a.value t)

private theorem Pure.turn {act : Transport α} {expected : α} {traffic coordinates}
    (same : ∀ s, act.run s = .ok (.ok expected) s) : Pure (turn act expected traffic coordinates) := by
  intro t entered s
  change t ∈ [_] at entered
  rcases List.mem_singleton.mp entered with rfl
  exact same s

private theorem Pure.serve {schedule : Schedule α} (pureTurns : Pure schedule) (live : World → Prop) :
    Serve live schedule := by
  intro s alive
  change deliver Turn.run schedule.turns s live
  change ∀ t ∈ schedule.turns, ∀ s, t.run s s at pureTurns
  generalize schedule.turns = turns at pureTurns ⊢
  induction turns with
  | nil => exact alive
  | cons step rest ih =>
    exact ⟨s, pureTurns step List.mem_cons_self s, ih (fun t later => pureTurns t (List.mem_cons_of_mem _ later))⟩

attribute [local irreducible] Pure

variable {p : Interpreters} {calls : Exchanges Transport}

open Primitive (noteTurn saplingTurn)

private theorem InProcess.blakeTurn (concrete : InProcess p calls) (r : List Request) :
    Pure (Primitive.blake p.blake calls.blake r) := Pure.turn (concrete.blake r)

private theorem InProcess.header (concrete : InProcess p calls) (job scope) :
    Pure (MixedBlockValidation.checkHeaderM (Primitive.blake p.blake calls.blake) job scope) := by
  unfold MixedBlockValidation.checkHeaderM Zcash.Commitments.HistoryAuthorization.combineM
  repeat' first | exact Pure.value _ | exact concrete.blakeTurn _ | apply Pure.bind | intro a | split

open JoinSplitPlan Zcash.Transaction.SignatureDigest in
private theorem InProcess.joinZip (concrete : InProcess p calls) (job tx ctx plan) :
    Pure (Staged.runPlanM (contextError := Unit) (Primitive.blake p.blake calls.blake) job tx ctx plan) := by
  unfold Staged.runPlanM Staged.exchangeNonemptyM
  dsimp only
  repeat' first | exact Pure.value _ | exact concrete.blakeTurn _ | apply Pure.bind | intro a | split

open JoinSplitPlan in
private theorem InProcess.joinMessage (concrete : InProcess p calls) (job era target) :
    Pure (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
      (Primitive.blake p.blake calls.blake) job era target) := by
  unfold signingMessageM signingShaM Zcash.Primitives.Sha256.Batch.runSingleDigestM
  repeat' first | exact Pure.value _ | exact concrete.joinZip _ _ _ _ | apply Pure.bind | intro a | split

open JoinSplitPlan in
private theorem InProcess.joinSig (concrete : InProcess p calls) (job tx ordinal input) :
    Pure (hSigM (Primitive.blake p.blake calls.blake) job tx ordinal input) := by
  unfold hSigM
  dsimp only
  repeat' first | exact Pure.value _ | exact concrete.blakeTurn _ | apply Pure.bind | intro a | split

open JoinSplitPlan in
private theorem pureCollect {f : α → Schedule (Except JoinSplitPlan.Error β)} (rows : List α)
    (each : ∀ x, Pure (f x)) : Pure (collectM f rows) := by
  induction rows with
  | nil => exact Pure.value _
  | cons r rs ih =>
    simp only [collectM]
    apply Pure.bind (each r)
    rintro (_|_)
    · exact Pure.value _
    · exact Pure.bind ih (fun _ => Pure.value _)

open JoinSplitPlan in
private theorem InProcess.joinTx (concrete : InProcess p calls) (job prep target) :
    Pure (buildTransactionM prep (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
      (Primitive.blake p.blake calls.blake) job prep.era) (hSigM (Primitive.blake p.blake calls.blake) job) target) := by
  unfold buildTransactionM
  apply Pure.bind (concrete.joinMessage _ _ _)
  rintro (_|_)
  · exact Pure.value _
  · refine Pure.bind ?_ (fun _ => Pure.value _)
    apply pureCollect
    rintro ⟨_,_⟩
    exact Pure.bind (concrete.joinSig _ _ _ _) (fun _ => Pure.value _)

open JoinSplitPlan in
private theorem InProcess.joinSplit (concrete : InProcess p calls) (job prep proj rows) :
    Pure (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
      (Primitive.blake p.blake calls.blake) job prep proj rows) := by
  unfold JoinSplitPlan.checkM JoinSplitPlan.planM JoinSplitPlan.buildM
  refine Pure.bind ?_ (fun _ => Pure.value _)
  split
  · exact Pure.value _
  · exact pureCollect _ (concrete.joinTx _ _)

open Zcash.Pools.Orchard.NoteTree (Plan Call)

private theorem pureTree {resolve : Nat → Call α ρ d → Schedule (Except ε α)}
    (each : ∀ round call, Pure (resolve round call))
    (limit : ε) (fuel round : Nat) (program : Plan α ρ d β) :
    Pure (TreeRounds.run limit resolve fuel round program) := by
  induction fuel generalizing round program with
  | zero => cases program <;> exact Pure.value _
  | succ fuel ih =>
    cases program with
    | done => exact Pure.value _
    | call call resume =>
      simp only [TreeRounds.run]
      apply Pure.bind (each round call)
      rintro (_|_)
      · exact Pure.value _
      · exact ih _ _

/-- Build every finisher turn from its concrete leaf operations. In the
full-local mode with Sapling keys, the native signature phases are pure
empty schedules; original local proof inventories are checked separately. -/
theorem InProcess.primitiveTurns (concrete : InProcess p calls) (before after : World → Prop) (job scope) :
    PrimitiveTurns before after p calls (.actionFull true) job scope := by
  refine ⟨(concrete.header job scope).serve before, ?_, ?_, ?_,
    (concrete.joinSplit job scope.prepared scope.commitments.projection calls.receipts).serve after, ?_, ?_⟩
  · apply Pure.serve _ before
    unfold SaplingTreeStaged.run
    apply pureTree
    intro round call
    unfold SaplingTreeStaged.resolve
    split
    · exact Pure.value _
    · exact Pure.bind (Pure.turn (concrete.sapling _)) (fun _ => Pure.value _)
  · exact (Pure.value _).serve before
  · exact (Pure.value _).serve after
  · intro notes _
    apply Pure.serve _ after
    unfold NoteTreeStaged.run
    apply pureTree
    intro round call
    unfold NoteTreeStaged.resolve
    split
    · exact Pure.value _
    · exact Pure.bind (Pure.turn (concrete.note _)) (fun _ => Pure.value _)
  · intro _ call req _ _ s ready
    exact ⟨s, concrete.history call req s, ready⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
