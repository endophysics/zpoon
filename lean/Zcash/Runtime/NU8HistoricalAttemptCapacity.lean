module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinish
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Runtime.NU8HistoricalAttemptFinish
import all Zcash.Runtime.NU8ProtocolSinsemilla
import all Zcash.Runtime.NU8ProtocolPedersen
public import Zcash.Runtime.NU8HistoricalAttemptFinish
public import Zcash.Runtime.NU8HistoricalFinishInputs
public import Zcash.Runtime.NU8HistoricalPrepare
public import Zcash.Runtime.NU8HistoricalAttemptAuthorize
public import Zcash.Runtime.NU8HistoricalLocalActionSource
public import Zcash.Runtime.NU8HistoricalLocalSaplingSource
public import Zcash.Chain.Historical.BranchProofs

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Runtime.Historical
open Zcash.Chain.Historical NU8HistoricalCapture

abbrev historicalProofMode (action : Option BranchProbe.ActionPolicy) : Ironwood.ProofMode :=
  (action.map BranchProbe.ActionPolicy.mode).getD .native

def historicalReceiptMode (p : BranchProbe.Providers) (action : Option BranchProbe.ActionPolicy) :
    MixedBlockValidation.ReceiptMode :=
  match action with
  | some a => a.mode.receiptMode p.localSapling.isSome
  | none => if p.localSapling.isSome then .localOnly else .native

/-- Full-local mode has independent source evidence before the authorizer
releases its residual jobs. Other modes defer their separate checks. -/
def HistoricalPreauthorization (action : Option BranchProbe.ActionPolicy)
    (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ a, action = some a → a.mode = .fullLocal → Ironwood.LocalAuthorization.Source a.check true scope

private theorem HistoricalPreauthorization.checked
    (source : HistoricalPreauthorization action scope) (same : action = some a) :
    ∃ token, Ironwood.preauthorize a.check a.mode scope = .ok token := by
  cases mode : a.mode with
  | native | localOnly | compare => exact ⟨_, rfl⟩
  | fullLocal =>
    obtain ⟨inventory, checked⟩ := (source a same mode).complete
    unfold Ironwood.preauthorize
    split
    · rename_i e failed; rw [checked] at failed; cases failed
    · exact ⟨_, rfl⟩

/-- Pure selected Sapling and Action obligations; the compare route retains
its independent local comparison after ordinary completion. -/
@[no_expose] def HistoricalLocalAuthorization (p : BranchProbe.Providers)
    (action : Option BranchProbe.ActionPolicy) (scope : MixedBlockValidation.Prepared) : Prop :=
  (∀ keys, p.localSapling = some keys → SaplingGroth16.Source keys scope) ∧
    ∀ a, action = some a → a.mode = .localOnly ∨ a.mode = .compare →
      Ironwood.LocalAuthorization.Source a.check false scope

private theorem localSaplingChecked
    (source : ∀ keys, keyChoice = some keys → SaplingGroth16.Source keys scope) :
    ∃ i, Ironwood.checkSapling keyChoice scope = .ok i := by
  cases keyChoice with
  | none => exact ⟨none, rfl⟩
  | some keys =>
    obtain ⟨inventory, checked⟩ := (source keys rfl).complete
    exact ⟨some ⟨keys,inventory⟩, by simp [Ironwood.checkSapling, checked, Except.mapError, Except.map]⟩

private theorem localActionChecked {a : BranchProbe.ActionPolicy} {scope : MixedBlockValidation.Prepared}
    (prior : HistoricalPreauthorization (some a) scope)
    (deferred : a.mode = .localOnly ∨ a.mode = .compare → Ironwood.LocalAuthorization.Source a.check false scope) :
    ∃ i, Ironwood.checkAction a.check a.mode scope = .ok i := by
  cases mode : a.mode with
  | native | compare => exact ⟨none, rfl⟩
  | localOnly =>
    obtain ⟨inventory, checked⟩ := (deferred (.inl mode)).complete
    exact ⟨some inventory, by simp [Ironwood.checkAction, ← Ironwood.LocalAuthorization.runFor_proofOnly,
      checked, Except.mapError, Functor.map, Except.map]⟩
  | fullLocal =>
    obtain ⟨inventory, checked⟩ := (prior a rfl mode).complete
    exact ⟨some inventory, by simp [Ironwood.checkAction, checked, Except.mapError, Functor.map, Except.map]⟩

@[no_expose] def historicalReport := @BranchProbe.reportLocal

def historicalSelectedChecker (p : BranchProbe.Providers) (action : Option BranchProbe.ActionPolicy)
    (b : Branch.Backend BranchProbe.Transport) : Branch.Checker BranchProbe.Transport :=
  match action with
  | some a => Branch.validateLocalProofsM a.check a.mode p.localSapling b p.script false
  | none => match p.localSapling with
    | some keys => Branch.validateLocalM keys b p.script false
    | none => if p.script.enabled then Branch.validateScriptsM b p.script else Branch.validateM b

/-- Source checks and operational preflights justify the ideal finish.
Physical delivery only covers reached external stages and frames the private
replay cells. Captured Script and concrete JoinSplit checks are independent
of these deliveries. -/
structure HistoricalFinishService (m : Meaning) (p : BranchProbe.Providers)
    (action : Option BranchProbe.ActionPolicy) (c : Branch.Controller) (x : Branch.Candidate)
    (live : World → Prop) (after : Branch.Path → Prop)
    (b : Branch.Backend BranchProbe.Transport) (calls : Branch.Exchanges BranchProbe.Transport)
    (capture : ScriptTrace.Capture) (cells : HistoricalCaptureCells live)
    (scope : MixedBlockValidation.Prepared) (s : World)
    (result : MixedBlockValidation.Accepted) : Prop where
  localChecks : HistoricalLocalAuthorization p action scope
  inputs : HistoricalFinish.Inputs m (historicalReceiptMode p action) b.job calls.noteJob scope calls.receipts result
  turns : HistoricalFinish.Turns cells capture p m calls (historicalReceiptMode p action) b.job scope s
  after : after ⟨result.after, ⟨c.generation + 1, x.source, c.active.state, result⟩ :: c.active.records⟩

/-- NU8's historical realization may replace the individual tree
compressors. It does not replace the authorized receipts, live job, Script
capture/replay, history exchange, or final inspection. -/
structure HistoricalTreeAdapt where
  note : Branch.Exchanges BranchProbe.Transport → NoteTreeStaged.Request →
    BranchProbe.Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
  sapling : Branch.Exchanges BranchProbe.Transport → SaplingTreeStaged.Request →
    BranchProbe.Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))

def HistoricalTreeAdapt.apply (a : HistoricalTreeAdapt) (base : Branch.Exchanges BranchProbe.Transport) :
    Branch.Exchanges BranchProbe.Transport :=
  {base with note := a.note base, sapling := a.sapling base}

/-- The selected prefix and replacement tree modes are specializations of
the same receipt-preserving adapter. A trace callback cannot choose the
next compression or the receipt plan. -/
def HistoricalTreeAdapt.selected
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (pedersen : Bool) (action sapling : Option (IO.Ref (Array Lean.Json))) : HistoricalTreeAdapt :=
  ⟨fun base => match memo with
    | none => base.note
    | some memo => historicalLocalAction memo action,
  fun base => if pedersen then historicalLocalSapling sapling else base.sapling⟩

theorem HistoricalTreeAdapt.selected_authorize
    (b : Branch.Backend BranchProbe.Transport) (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (pedersen : Bool) (action sapling : Option (IO.Ref (Array Lean.Json))) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) :
    (let notes := (memo.map fun ref => NU8ProtocolSinsemilla.historical ref action).getD id
     let realized := if pedersen then NU8ProtocolPedersen.historical sapling (notes b) else notes b
     realized.authorize scope rows) =
      (HistoricalTreeAdapt.selected memo pedersen action sapling).apply <$> b.authorize scope rows := by
  change ExceptT.run _ = ExceptT.run _
  funext w
  cases memo <;> cases pedersen
  all_goals
    simp only [HistoricalTreeAdapt.selected,HistoricalTreeAdapt.apply,historicalLocalAction,historicalLocalSapling,
      Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,id_eq,
      NU8ProtocolSinsemilla.historical,Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.withHistoricalExchange,
      NU8ProtocolPedersen.historical,Bool.false_eq_true,↓reduceIte]
    simp only [Functor.map,bind,pure,ExceptT.map,ExceptT.mk,ExceptT.run,ExceptT.bind,ExceptT.bindCont,
      ExceptT.pure,instMonadEIO._aux_13,instMonadEIO._aux_5,EST.bind,EST.pure,HistoricalTreeAdapt.apply]
    generalize (b.authorize scope rows : IO _) w = result
    cases result with
    | error => rfl
    | ok value => cases value <;> rfl

theorem HistoricalTreeAdapt.selected_job
    (b : Branch.Backend BranchProbe.Transport) (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (pedersen : Bool) (action sapling : Option (IO.Ref (Array Lean.Json))) :
    (let notes := (memo.map fun ref => NU8ProtocolSinsemilla.historical ref action).getD id
     let realized := if pedersen then NU8ProtocolPedersen.historical sapling (notes b) else notes b
     realized.job) = b.job := by
  cases memo <;> cases pedersen <;> rfl

/-- Delivery for one historical edge. Each subsequent premise refers to the
same backend instance, original candidate, and actual predecessor world.
Historical prepare remains independently source-checked, and authorization
has no right to supply any checked block or poststate. -/
structure HistoricalAttemptService (m : Meaning) (p : BranchProbe.Providers)
    (use : Branch.Backend BranchProbe.Transport → Branch.Backend BranchProbe.Transport)
    (action : Option BranchProbe.ActionPolicy) (c : Branch.Controller) (x : Branch.Candidate)
    (s : World) (live : World → Prop) (after : Branch.Path → Prop) : Prop where
  concrete : p.localHash = true
  ordinary : p.scriptChallenge = none
  backend : live s → HistoricalBackendTurns p live s
  prepare : ∀ original w, BranchProbe.backend p (historicalProofMode action) s = .ok original w → live w →
    ∃ scope, HistoricalPrepareService m (use original) c x w live scope ∧ HistoricalPreauthorization action scope
  authorize : ∀ original w scope t, BranchProbe.backend p (historicalProofMode action) s = .ok original w →
    (Branch.prepareM (use original) c x.source).run w = .ok (.ok (.ok scope)) t → live t →
    HistoricalPreauthorization action scope →
    ∃ adapt : HistoricalTreeAdapt,
      (use original).job = original.job ∧
      (use original).authorize scope x.receipts = adapt.apply <$> original.authorize scope x.receipts ∧
      HistoricalAuthorizeTurns m p (historicalProofMode action) original x.source.raw scope x.receipts live t
        (fun base capture cells u => ∃ result,
          HistoricalFinishService m p action c x live after (use original) (adapt.apply base) capture cells scope u result ∧
          ∀ (ok : Branch.Checked c x) v, ok.result = result →
            (∃ i, (base.inspect (.ok result)).run i = .ok (.ok ()) v) →
            live v → At (historicalReport p (historicalProofMode action) ok) v (fun _ endWorld => live endWorld))

private theorem actionTruth (m : Meaning) : NoteTreeStaged.Truthful m.sinsemilla (NoteTreeStaged.idealExchange m.sinsemilla) := by
  intro request replies same row mem echo
  cases Except.ok.inj same
  simp only [List.mem_singleton] at mem
  cases mem
  rfl

private theorem saplingTruth (m : Meaning) : SaplingTreeStaged.Truthful m.pedersen (SaplingTreeStaged.idealExchange m.pedersen) := by
  intro request replies same row mem echo
  cases Except.ok.inj same
  simp only [List.mem_singleton] at mem
  cases mem
  rfl

/-- The selected authorizer fixes the replay job, the receipt vector and the
non-Script fallback. Tree realization cannot change those coordinates. -/
private def FinishReplay (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (b : Branch.Backend BranchProbe.Transport) (calls : Branch.Exchanges BranchProbe.Transport)
    (scope : MixedBlockValidation.Prepared) (s : World) : Prop :=
  cells.Indexed capture 0 s ∧ CapturedReplay cells capture b.job scope ∧ calls.receipts = capture.receipts ∧
    ∃ other, calls.blake = capture.exchange other ∧ HistoricalDigest.ConcreteActor other

private theorem FinishReplay.script {live} {cells : HistoricalCaptureCells live}
    (replay : FinishReplay cells capture b calls scope s) :
    ScriptExecution.checkM (m := Id) ConcreteBlake.exchange b.job scope.commitments.projection
      scope.prepared calls.receipts = .ok () := replay.2.2.1.symm ▸ replay.2.1.1

private theorem HistoricalFinishService.pureFinish {m p action c x live after b calls capture scope s result}
    {cells : HistoricalCaptureCells live}
    (service : HistoricalFinishService m p action c x live after b calls capture cells scope s result)
    (replay : FinishReplay cells capture b calls scope s)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    MixedBlockValidation.finishFor (historicalReceiptMode p action) Blake2b256.Model.hash m.sinsemilla m.pedersen
      scope calls.receipts none = .ok result :=
  MixedBlockValidation.finishForM_success_truthful (historicalReceiptMode p action)
    Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
    ConcreteBlake.historyExchange ConcreteBlake.history_truth _ (actionTruth m) _ (saplingTruth m)
    b.job calls.noteJob scope calls.receipts result (service.inputs.selected blockSize replay.script)

private theorem HistoricalFinishService.source {m p action c x live after b calls capture scope s result}
    {cells : HistoricalCaptureCells live}
    (service : HistoricalFinishService m p action c x live after b calls capture cells scope s result)
    (replay : FinishReplay cells capture b calls scope s)
    (prepared : MixedBlockValidation.prepare m.sha Blake2b256.Model.hash c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok scope) :
    MixedBlockValidation.SourceWith (historicalReceiptMode p action) m.sha Blake2b256.Model.hash c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt result := by
  have source := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ prepared
  exact MixedBlockValidation.finishFor_success_source (historicalReceiptMode p action) m.sha Blake2b256.Model.hash
    c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope calls.receipts result source
    (service.pureFinish replay source.admission.shape.1)

private theorem HistoricalFinishService.computed {m p action c x live after b calls capture scope s result}
    {cells : HistoricalCaptureCells live}
    (service : HistoricalFinishService m p action c x live after b calls capture cells scope s result)
    (replay : FinishReplay cells capture b calls scope s)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    HistoricalFinish.model m (historicalReceiptMode p action) b.job calls.noteJob result.checked.scope result.receipts =
      .ok result := by
  rw [service.inputs.scope_eq, service.inputs.receipts_eq]
  exact service.inputs.selected blockSize replay.script

private theorem HistoricalFinishService.bound {m p action c x live after b calls capture scope s result}
    {cells : HistoricalCaptureCells live}
    (service : HistoricalFinishService m p action c x live after b calls capture cells scope s result)
    (replay : FinishReplay cells capture b calls scope s)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    ∃ bound : MixedBlockValidation.BoundAccepted scope, bound.val = result ∧
      HistoricalAt (cells.Indexed capture capture.replies.size) s
        (MixedBlockValidation.finishBoundM (historicalReceiptMode p action)
          calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope calls.receipts none) (.ok bound) := by
  have selected := service.inputs.selected blockSize replay.script
  obtain ⟨entry, replayed, rows, other, exchange, actor⟩ := replay
  unfold HistoricalFinish.model MixedBlockValidation.finishForM at selected
  change Except.map Subtype.val _ = .ok result at selected
  generalize eq : MixedBlockValidation.finishBoundM (m := Id) (historicalReceiptMode p action)
    ConcreteBlake.exchange ConcreteBlake.historyExchange (NoteTreeStaged.idealExchange m.sinsemilla)
    (SaplingTreeStaged.idealExchange m.pedersen) b.job calls.noteJob scope calls.receipts none = r at selected
  cases r with
  | error => cases selected
  | ok bound =>
    exact ⟨bound, Except.ok.inj selected,
      HistoricalFinish.finishBound service.turns entry replayed exchange rows actor eq⟩

private theorem localSaplingTurn {m p c x live after b calls capture scope s result keys}
    {cells : HistoricalCaptureCells live}
    (service : HistoricalFinishService m p none c x live after b calls capture cells scope s result)
    (hk : p.localSapling = some keys) (replay : FinishReplay cells capture b calls scope s)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    ∃ out : SaplingGroth16.LocalAccepted keys, out.result = result ∧
      HistoricalAt (cells.Indexed capture capture.replies.size) s
        (SaplingGroth16.finishLocalM keys calls.blake calls.history calls.note calls.sapling
          b.job calls.noteJob scope calls.receipts none) (.ok out) := by
  obtain ⟨bound,same,ran⟩ := service.bound replay blockSize
  obtain ⟨inventory,authorized⟩ := (service.localChecks.1 keys hk).complete
  simp only [historicalReceiptMode,hk,Option.isSome_some,↓reduceIte] at ran
  refine ⟨⟨bound.val,bound.property.symm ▸ inventory⟩,same,?_⟩
  unfold SaplingGroth16.finishLocalM SaplingGroth16.sproutGuard
  simp only [authorized,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  exact HistoricalAt.map (SaplingGroth16.attach inventory) ran

private theorem localActionTurn {m p a c x live after b calls capture scope s result}
    {cells : HistoricalCaptureCells live}
    (service : HistoricalFinishService m p (some a) c x live after b calls capture cells scope s result)
    (preauth : HistoricalPreauthorization (some a) scope)
    (replay : FinishReplay cells capture b calls scope s)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    ∃ out : Ironwood.Finished a.check, out.result = result ∧
      HistoricalAt (cells.Indexed capture capture.replies.size) s
        (Ironwood.finishLocalProofsM a.check a.mode p.localSapling calls.blake calls.history
          calls.note calls.sapling b.job calls.noteJob scope calls.receipts none) (.ok out) := by
  obtain ⟨bound,same,ran⟩ := service.bound replay blockSize
  obtain ⟨sapling,hsapling⟩ := localSaplingChecked service.localChecks.1
  have deferred := service.localChecks.2 a rfl
  obtain ⟨proof,hproof⟩ := localActionChecked preauth deferred
  have completed : ∃ out : Ironwood.Finished a.check,
      Ironwood.complete a.mode sapling proof (.ok bound) = .ok out ∧ out.result = result := by
    by_cases hc : a.mode = .compare
    · obtain ⟨e,he⟩ := (deferred (.inr hc)).complete
      exact ⟨⟨bound.val,bound.property.symm ▸ sapling,bound.property.symm ▸ some e⟩,
        by simp [Ironwood.complete,hc,← Ironwood.LocalAuthorization.runFor_proofOnly,he,
          Except.bind,Except.mapError,bind,pure,Except.pure],same⟩
    · exact ⟨⟨bound.val,bound.property.symm ▸ sapling,bound.property.symm ▸ proof⟩,
        by simp [Ironwood.complete,hc,Except.bind,Except.mapError,bind,pure,Except.pure],same⟩
  obtain ⟨out,hout,exactResult⟩ := completed
  refine ⟨out,exactResult,?_⟩
  unfold Ironwood.finishLocalProofsM Ironwood.finishWithActionM
  simp only [hsapling,hproof,Ironwood.sproutGuard,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have arrived := HistoricalAt.map (Ironwood.complete a.mode sapling proof) ran
  rw [hout] at arrived
  exact arrived

private theorem transportRun {α β : Type} {op : BranchProbe.Transport α} {a : α} {s t : World}
    {next : α → BranchProbe.Transport β} {out : EST.Out IO.Error IO.RealWorld (Except Branch.Failure β)}
    (start : op.run s = .ok (.ok a) t) (rest : (next a).run t = out) :
    (op >>= next).run s = out := bind_run start rest

private theorem inspectActual {live p capture result t} {cells : HistoricalCaptureCells live}
    {calls : Branch.Exchanges BranchProbe.Transport}
    (inspection : calls.inspect = historicalInspect p capture)
    (cursor : cells.Indexed capture capture.replies.size t) :
    HistoricalAt live t (calls.inspect (.ok result)) () := by
  rw [inspection]
  exact historicalInspect_run cells cursor

set_option backward.isDefEq.respectTransparency false in
private theorem runSelected {m p action c x live after b w scope t u calls capture result}
    {cells : HistoricalCaptureCells live}
    (prepare : (Branch.prepareM b c x.source).run w = .ok (.ok (.ok scope)) t)
    (preauth : HistoricalPreauthorization action scope)
    (authorize : (b.authorize scope x.receipts).run t = .ok (.ok calls) u)
    (finish : HistoricalFinishService m p action c x live after b calls capture cells scope u result)
    (gate : p.script.check calls.receipts = true)
    (inspection : calls.inspect = historicalInspect p capture)
    (replay : FinishReplay cells capture b calls scope u)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes) :
    ∃ (ok : Branch.Checked c x), ∃ v,
      (historicalSelectedChecker p action b c x).run w = .ok (.ok (.ok ok)) v ∧
      ok.result = result ∧ live v ∧ ∃ i, (calls.inspect (.ok result)).run i = .ok (.ok ()) v := by
  unfold historicalSelectedChecker
  cases action with
  | none =>
    cases hk : p.localSapling with
    | none =>
      obtain ⟨bound, same, ran⟩ := finish.bound replay blockSize
      have arrived := ran.map (fun r => r.map Subtype.val)
      rw [show (Except.ok bound : Except MixedBlockValidation.Error _).map Subtype.val = .ok result from congrArg Except.ok same] at arrived
      simp only [historicalReceiptMode,hk,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at arrived
      obtain ⟨_,i,finished,rfl,hi⟩ := arrived
      obtain ⟨_,v,inspected,rfl,hv⟩ := inspectActual (result := result) inspection hi
      refine ⟨Branch.Checked.mk result none none,v,?_,rfl,hv,i,inspected⟩
      cases enabled : p.script.enabled
      · simp only [Bool.false_eq_true,↓reduceIte,Branch.validateM]
        exact transportRun prepare (transportRun authorize (transportRun finished (transportRun inspected rfl)))
      · simp only [↓reduceIte]
        unfold Branch.validateScriptsM
        refine transportRun prepare (transportRun authorize ?_)
        simp only [gate,↓reduceIte]
        exact transportRun finished (transportRun inspected rfl)
    | some keys =>
      obtain ⟨out,same,_,i,finished,rfl,hi⟩ := localSaplingTurn finish hk replay blockSize
      obtain ⟨_,v,inspected,rfl,hv⟩ := inspectActual (result := result) inspection hi
      refine ⟨Branch.Checked.ofLocal out,v,?_,same,hv,i,inspected⟩
      unfold Branch.validateLocalM
      apply transportRun prepare
      dsimp only
      apply transportRun authorize
      simp only [gate,↓reduceIte]
      rw [← same] at inspected
      exact transportRun finished (transportRun inspected rfl)
  | some a =>
    obtain ⟨token,authorized⟩ := preauth.checked rfl
    obtain ⟨out,same,_,i,finished,rfl,hi⟩ := localActionTurn finish preauth replay blockSize
    obtain ⟨_,v,inspected,rfl,hv⟩ := inspectActual (result := result) inspection hi
    refine ⟨Branch.Checked.ofLocalProofs out,v,?_,same,hv,i,inspected⟩
    unfold Branch.validateLocalProofsM
    apply transportRun prepare
    simp only [Bool.false_eq_true,↓reduceIte,authorized]
    apply transportRun authorize
    simp only [gate,↓reduceIte,Ironwood.finishPreauthorizedM_eq token]
    rw [← same] at inspected
    exact transportRun finished (transportRun inspected rfl)

private theorem historicalTryOk {act : IO α} {recover : IO.Error → IO α} {s v : World} {a : α}
    (ran : act s = .ok a v) : EST.tryCatch act recover s = .ok a v := by
  simp only [EST.tryCatch,ran]

set_option backward.isDefEq.respectTransparency false in
private theorem attemptRun {p limit use action c x s w v f} {original : Branch.Backend BranchProbe.Transport}
    {ok : Branch.Checked c x}
    (budget : c.generation < limit) (host : BranchProbe.backend p (historicalProofMode action) s = .ok original w)
    (checked : (historicalSelectedChecker p action (use original) c x).run w = .ok (.ok (.ok ok)) v)
    (report : historicalReport p (historicalProofMode action) ok v = .ok () f) :
    BranchProbe.attemptWith p limit use false action c x s = .ok (.ok ok) f := by
  unfold BranchProbe.attemptWith
  simp only [Nat.not_le_of_lt budget, ↓reduceIte]
  unfold historicalSelectedChecker at checked
  refine bind_run (a := .error (.ok ok)) (t := f) ?_ rfl
  apply historicalTryOk
  apply bind_run host
  apply bind_run checked
  exact bind_run report rfl

/-- At the actual attempt world, execute the original historical checker
and preserve its exact selected finish together with source provenance. -/
theorem historical_attempt_prepared_complete {m p use action c x s live after limit}
    (service : HistoricalAttemptService m p use action c x s live after)
    (budget : c.generation < limit) (atStart : live s) :
    At (BranchProbe.attemptWith p limit use false action c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ after (Branch.install ok).active ∧
        MixedBlockValidation.SourceWith (historicalReceiptMode p action) m.sha Blake2b256.Model.hash c.active.state
          ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ok.result ∧
        MixedBlockValidation.prepare m.sha Blake2b256.Model.hash c.active.state
          ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok ok.result.checked.scope ∧
        ∃ job noteJob, HistoricalFinish.model m (historicalReceiptMode p action) job noteJob ok.result.checked.scope
          ok.result.receipts = .ok ok.result) := by
  obtain ⟨original,w,host,hw⟩ := (service.backend atStart).run (historicalProofMode action)
  obtain ⟨scope,prepared,preauth⟩ := service.prepare original w host hw
  obtain ⟨_,t,hprep,rfl,ht⟩ := prepared.run hw
  obtain ⟨adapt,jobEq,realized,turns⟩ := service.authorize original w scope t host hprep ht preauth
  obtain ⟨_,u,hauth,_,base,capture,rfl,inspection,exchange,rows,gate,_order,cells,entry,replay,result,finish,report⟩ :=
    historical_backend_authorize host service.concrete service.ordinary turns
  have reached : ((use original).authorize scope x.receipts).run t = .ok (.ok (adapt.apply base)) u := by
    rw [realized]
    exact bind_run hauth rfl
  have actor : HistoricalDigest.ConcreteActor original.blake := by
    unfold BranchProbe.backend at host
    obtain ⟨_,_,_,rest⟩ := BranchProbe.returned_bind host
    obtain ⟨trace,_,_,rest⟩ := BranchProbe.returned_bind rest
    obtain ⟨rfl,_⟩ := EST.Out.ok.inj rest
    exact HistoricalDigest.ConcreteActor.selected service.concrete trace
  have replay : FinishReplay cells capture (use original) (adapt.apply base) scope u :=
    ⟨entry, jobEq.symm ▸ replay, rows, original.blake, exchange, actor⟩
  have source := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ prepared.source
  have size := source.admission.shape.1
  obtain ⟨ok,v,checked,same,hv,inspected⟩ := runSelected hprep preauth reached finish gate inspection replay size
  obtain ⟨⟨⟩,f,reported,hf⟩ := report ok v same inspected hv
  refine ⟨.ok ok,f,attemptRun budget host checked reported,hf,ok,rfl,?_,?_,?_,?_⟩
  · change after ⟨ok.result.after,⟨c.generation+1,x.source,c.active.state,ok.result⟩ :: c.active.records⟩
    rw [same]
    exact finish.after
  · rw [same]
    exact finish.source replay prepared.source
  · rw [same, finish.inputs.scope_eq]
    exact prepared.source
  · rw [same]
    exact ⟨(use original).job,base.noteJob,finish.computed replay size⟩

/-- The selected worker returns the same occurrence as its concrete model. -/
theorem historical_attempt_model_complete {m p use action c x s live after limit}
    (service : HistoricalAttemptService m p use action c x s live after)
    (budget : c.generation < limit) (atStart : live s) :
    At (BranchProbe.attemptWith p limit use false action c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ after (Branch.install ok).active ∧
        MixedBlockValidation.SourceWith (historicalReceiptMode p action) m.sha Blake2b256.Model.hash c.active.state
          ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ok.result ∧
        ∃ job noteJob, HistoricalFinish.model m (historicalReceiptMode p action) job noteJob ok.result.checked.scope
          ok.result.receipts = .ok ok.result) :=
  (historical_attempt_prepared_complete service budget atStart).weaken
    (fun _ _ ⟨ht, ok, eq, installed, source, _, model⟩ => ⟨ht, ok, eq, installed, source, model⟩)

theorem historical_attempt_complete {m p use action c x s live after limit}
    (service : HistoricalAttemptService m p use action c x s live after)
    (budget : c.generation < limit) (atStart : live s) :
    At (BranchProbe.attemptWith p limit use false action c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ after (Branch.install ok).active ∧
        MixedBlockValidation.SourceWith (historicalReceiptMode p action) m.sha Blake2b256.Model.hash c.active.state
          ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ok.result) :=
  (historical_attempt_model_complete service budget atStart).weaken
    (fun _ _ ⟨ht,ok,eq,installed,source,_⟩ => ⟨ht,ok,eq,installed,source⟩)

/-- Startup need not supply an itinerary-specific invariant on the
successor. The new child still comes with original-source evidence. -/
theorem historical_attempt_startup_complete {m p use action c x s live limit}
    (service : HistoricalAttemptService m p use action c x s live (fun _ => True))
    (budget : c.generation < limit) (atStart : live s) :
    At (BranchProbe.attemptWith p limit use false action c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧
        MixedBlockValidation.SourceWith (historicalReceiptMode p action) m.sha Blake2b256.Model.hash c.active.state
          ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ok.result) :=
  (historical_attempt_complete service budget atStart).weaken
    (fun _ _ ⟨ht,ok,eq,_,source⟩ => ⟨ht,ok,eq,source⟩)

end Zcash.Runtime.NU8Capacity
