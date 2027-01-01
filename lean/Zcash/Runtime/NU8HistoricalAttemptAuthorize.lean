module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.NU8HistoricalAttemptTrees
public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Runtime.NU8HistoricalCaptureReplay
public import Zcash.Experimental.NU8.Acceptance.Source

@[expose] public section

namespace Zcash.Runtime.NU8Capacity

open Lean Zcash.Chain.Historical Zcash.Runtime.Historical Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Experimental.NU8.Acceptance (Meaning)
open NU8HistoricalCapture
open JoinSplitPlan

abbrev historicalJobs (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (scope : MixedBlockValidation.Prepared) : List Job :=
  BranchProbe.externalJobs p.state ((mode.receiptMode p.localSapling.isSome).jobs scope)

/-- Backend creation consists only of its reached job counter and trace
allocation; native services are opened by the later primitive calls. -/
def HistoricalBackendTurns (p : BranchProbe.Providers) (live : World → Prop) (s : World) : Prop :=
  At (liftM (m := BaseIO) (p.sequence.modifyGet fun n => (n + 1, n + 1)) : IO Nat) s fun _ t =>
    live t ∧ At (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) t (fun _ u => live u)

theorem HistoricalBackendTurns.run {p live s} (service : HistoricalBackendTurns p live s)
    (mode : Ironwood.ProofMode) : At (BranchProbe.backend p mode) s (fun _ t => live t) := by
  unfold BranchProbe.backend
  refine service.bind (fun _ _ ⟨_,trace⟩ => trace.bind (fun _ _ h => At.pure h))

/-- The non-Script receipt normalization has the same selected residual
inventory as the real authorizer, including optional local Sprout roles. -/
@[no_expose] def historicalNormalized (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Except Branch.Failure (List Receipt) := do
  let jobs := historicalJobs p mode scope
  let normalized ← (p.sproutGroth16.normalize scope (JoinSplitSignatures.wireJobs p.joinSplitSignatures jobs) rows).mapError
    (Branch.Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs)
  match p.joinSplitSignatures with
  | none => pure normalized
  | some check => (MixedBlockValidation.localSignatureReceipts check scope normalized jobs).mapError .finish

/-- Source inputs to the signature stage, indexed by the exact vector
returned by the preceding proof stage. Native means identity, not local
verification of the signature attachments. -/
inductive HistoricalSignatureSource (scope : MixedBlockValidation.Prepared) (jobs : List Job) :
    Option LocalSignatureMode → List Receipt → List Receipt → Prop where
  | native (rows) : HistoricalSignatureSource scope jobs none rows rows
  | selected {mode inventory rows}
      (planned : plan Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash
        scope.prepared scope.commitments.projection = .ok inventory)
      (source : MixedBlockValidation.LocalSignatureSource mode scope jobs inventory rows) :
      HistoricalSignatureSource scope jobs (some mode) (mode.wireReceipts rows) rows

private theorem HistoricalSignatureSource.complete {scope jobs mode intermediate normalized}
    (source : HistoricalSignatureSource scope jobs mode intermediate normalized) :
    mode.elim (.ok intermediate : Except Branch.Failure (List Receipt))
      (fun check => (MixedBlockValidation.localSignatureReceipts check scope intermediate jobs).mapError
        Branch.Failure.finish) = .ok normalized := by
  cases source with
  | native => rfl
  | selected planned source => simp [Option.elim, source.complete planned, Except.mapError]

private theorem HistoricalSignatureSource.wire {scope jobs mode intermediate normalized}
    (source : HistoricalSignatureSource scope jobs mode intermediate normalized) :
    intermediate = mode.elim normalized (fun check => check.wireReceipts normalized) := by
  cases source <;> rfl

/-- An exact attempt's normalization inputs. Comparison rows are actual
external receipts; canonical local rows are introduced only by standalone
slots. PHGR and all other native rows pass both stages without replacement. -/
def HistoricalNormalizationSource (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (scope : MixedBlockValidation.Prepared) (rows normalized : List Receipt) : Prop :=
  ∃ intermediate, Groth16Route.Source scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (historicalJobs p mode scope))
      p.sproutGroth16 rows intermediate ∧
    HistoricalSignatureSource scope (historicalJobs p mode scope) p.joinSplitSignatures intermediate normalized

theorem HistoricalNormalizationSource.complete {p mode scope rows normalized}
    (source : HistoricalNormalizationSource p mode scope rows normalized) :
    historicalNormalized p mode scope rows = .ok normalized := by
  obtain ⟨intermediate,proofs,signatures⟩ := source
  dsimp only [historicalNormalized]
  rw [proofs.complete]
  cases h : p.joinSplitSignatures <;>
    simpa [h, Option.elim, bind, Except.bind, Except.mapError, pure, Except.pure] using signatures.complete

/-- Compute the concrete plan from the original projection. Only the
semantic row obligations for that inventory are requested; evaluating
either normalizer is not a premise. The native/native route can instead
use `HistoricalAuthorizeTurns.native` without a Sprout plan. -/
theorem HistoricalNormalizationSource.ofProjection {sha blake cursor p mode scope rows normalized}
    (projected : MixedBlockProjection.Source sha blake cursor scope.commitments.projection)
    (inputs : ∀ inventory, plan Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash
        scope.prepared scope.commitments.projection = .ok inventory →
      let jobs := historicalJobs p mode scope
      let intermediate := match p.joinSplitSignatures with
        | none => normalized
        | some check => check.wireReceipts normalized
      rows = p.sproutGroth16.mode.wireReceipts intermediate ∧
      (p.sproutGroth16.mode ≠ .native →
        Groth16Rows scope.prepared (JoinSplitSignatures.wireJobs p.joinSplitSignatures jobs)
          inventory.groth16Calls intermediate) ∧
      (∀ check, p.joinSplitSignatures = some check →
        MixedBlockValidation.LocalSignatureSource check scope jobs inventory normalized)) :
    HistoricalNormalizationSource p mode scope rows normalized := by
  obtain ⟨inventory,planned⟩ := plan_completeWith Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash scope.prepared projected
  obtain ⟨wire,proofs,signatures⟩ := inputs inventory planned
  let intermediate := match p.joinSplitSignatures with
    | none => normalized
    | some check => check.wireReceipts normalized
  refine ⟨intermediate,?_,?_⟩
  · rw [wire]
    cases route : p.sproutGroth16
    · exact .native _
    · exact .standalone planned (proofs (by simp [route, Groth16Route.mode]))
    · exact .compare planned (proofs (by simp [route, Groth16Route.mode]))
  · cases h : p.joinSplitSignatures with
    | none => simpa [intermediate, h] using
        (HistoricalSignatureSource.native (scope := scope) (jobs := historicalJobs p mode scope) normalized)
    | some check => simpa [intermediate, h] using
        (HistoricalSignatureSource.selected planned (signatures check h))

/-- The selected mode projects only its covered standalone rows. In
particular, applying any native truth predicate to a supplied comparison
or PHGR row refers to that same row in the normalized inventory. -/
theorem HistoricalNormalizationSource.wire {p mode scope rows normalized}
    (source : HistoricalNormalizationSource p mode scope rows normalized) :
    rows = p.sproutGroth16.mode.wireReceipts
      (p.joinSplitSignatures.elim normalized (fun check => check.wireReceipts normalized)) := by
  obtain ⟨intermediate,proofs,signatures⟩ := source
  exact proofs.wire.trans (congrArg _ signatures.wire)

/-- The original wire and internal positions agree with the worker's two
ownership projections, applied to the pre-Script normalized schedule. -/
theorem HistoricalNormalizationSource.wireJobs {p mode scope rows normalized}
    (source : HistoricalNormalizationSource p mode scope rows normalized)
    (internal : normalized.map Receipt.job = historicalJobs p mode scope) :
    rows.map Receipt.job = p.sproutGroth16.mode.wireJobs
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (historicalJobs p mode scope)) := by
  rw [source.wire, ← internal]
  have groth (rs : List Receipt) :
      (p.sproutGroth16.mode.wireReceipts rs).map Receipt.job =
        p.sproutGroth16.mode.wireJobs (rs.map Receipt.job) := by
    cases p.sproutGroth16.mode <;>
      simp [Groth16Mode.wireReceipts, List.filter_map, Function.comp_def]
  rw [groth, JoinSplitSignatures.wireJobs_map]

private theorem filter_keep {take keep : Receipt → Bool} (rows : List Receipt)
    (retained : ∀ row, take row = true → keep row = true) :
    (rows.filter keep).filter take = rows.filter take := by
  induction rows with
  | nil => rfl
  | cons row rest tail =>
    cases seen : take row
    · cases k : keep row <;> simp [seen, k, tail]
    · simp [seen, retained row seen, tail]

/-- At every kind still owned by the native provider, the exact ordered
subsequence is unchanged. This includes PHGR in every mode and both
compared kinds when their respective comparison is selected. -/
theorem HistoricalNormalizationSource.nativeRows {p mode scope rows normalized kind}
    (source : HistoricalNormalizationSource p mode scope rows normalized)
    (proofs : p.sproutGroth16.mode = .standalone → kind ≠ .sproutGroth16)
    (signatures : ∀ deployment, p.joinSplitSignatures = some (.standalone deployment) →
      kind ≠ .joinSplitSignature) :
    rows.filter (fun row => decide (row.job.kind = kind)) =
      normalized.filter (fun row => decide (row.job.kind = kind)) := by
  rw [source.wire]
  have keepGroth : ∀ row : Receipt, decide (row.job.kind = kind) = true →
      p.sproutGroth16.mode = .standalone → (row.job.kind != .sproutGroth16) = true := by
    intro row selected route
    rw [of_decide_eq_true selected]
    have distinct := proofs route
    cases kind <;> first | rfl | exact False.elim (distinct rfl)
  have keepSignature : ∀ row : Receipt, decide (row.job.kind = kind) = true →
      ∀ d, p.joinSplitSignatures = some (.standalone d) → (row.job.kind != .joinSplitSignature) = true := by
    intro row selected d route
    rw [of_decide_eq_true selected]
    have distinct := signatures d route
    cases kind <;> first | rfl | exact False.elim (distinct rfl)
  have proofRows (rs : List Receipt) :
      (p.sproutGroth16.mode.wireReceipts rs).filter (fun row => decide (row.job.kind = kind)) =
        rs.filter (fun row => decide (row.job.kind = kind)) := by
    cases hg : p.sproutGroth16.mode with
    | native | compare => rfl
    | standalone => exact filter_keep _ (fun r h => keepGroth r h hg)
  rw [proofRows]
  cases hs : p.joinSplitSignatures with
  | none => rfl
  | some option =>
    cases option with
    | compare => rfl
    | standalone d => exact filter_keep _ (fun r h => keepSignature r h d hs)

/-- Transfer the existing native contract on a reached row, not a local
verification equation interpreted as a native observation. -/
theorem HistoricalNormalizationSource.nativeMeaning {p mode scope rows normalized native context row}
    (source : HistoricalNormalizationSource p mode scope rows normalized)
    (delivered : row ∈ rows → SourceNativeJob native context row.job row)
    (member : row ∈ normalized)
    (proofs : p.sproutGroth16.mode = .standalone → row.job.kind ≠ .sproutGroth16)
    (signatures : ∀ deployment, p.joinSplitSignatures = some (.standalone deployment) →
      row.job.kind ≠ .joinSplitSignature) :
    SourceNativeJob native context row.job row := by
  have observed : row ∈ normalized.filter (fun r => decide (r.job.kind = row.job.kind)) :=
    List.mem_filter.mpr ⟨member, by simp⟩
  rw [← source.nativeRows proofs signatures] at observed
  exact delivered (List.mem_filter.mp observed).1

/-- A diagnostic challenge, when selected, is an actual effect on the capture,
not an arbitrary receipt vector replacing Script enrichment. -/
def historicalChallenge (p : BranchProbe.Providers) (job : Nat) (script : ScriptTrace.Capture) : IO (List Receipt) := do
  match p.scriptChallenge with
  | none => pure script.receipts
  | some challenge =>
    let changed ← ScriptTrace.challenge challenge script.receipts
    let detail := Json.mkObj [("job",toJson job),("scriptMode",toJson p.script.name),
      ("scriptChallenge",toJson challenge),("scriptCaptured",ScriptTrace.traceJson script.receipts),
      ("scriptTrace",ScriptTrace.traceJson changed),("finished",toJson false)]
    IO.eprintln detail.compress
    pure changed

/-- On success these are precisely the capture's mismatch and exhaustion
checks, in order. The negative history-retirement arm remains unchanged. -/
def historicalInspect (p : BranchProbe.Providers) (script : ScriptTrace.Capture)
    (result : Except MixedBlockValidation.Error MixedBlockValidation.Accepted) : BranchProbe.Transport Unit := do
  if ← liftM script.replayMismatch then throw .provider
  match result with
  | .ok _ | .error (.scriptExecution (.script ..)) =>
    unless ← liftM script.exhausted do throw .provider
  | .error (.historyTransport e) => liftM (p.history.retireRejectedStream e)
  | _ => pure ()

theorem historicalInspect_run {live p script s result} (cells : HistoricalCaptureCells live)
    (retained : cells.Indexed script script.replies.size s) :
    HistoricalAt live s (historicalInspect p script (.ok result)) () := by
  obtain ⟨_,t,hbad,rfl,_,reads⟩ := cells.inspect retained
  obtain ⟨_,u,hdone,rfl,hu⟩ := reads
  refine ⟨.ok (),u,?_,rfl,hu⟩
  unfold historicalInspect
  exact bind_run (bind_run hbad rfl) (bind_run (bind_run hdone rfl) rfl)

/-- The same capture feeds both the receipt vector and the later Script BLAKE
replay, while tree and history exchanges retain their own service boundary. -/
@[no_expose] def historicalExchanges (p : BranchProbe.Providers) (blake : List Request → BranchProbe.Transport (List Reply))
    (job : Nat) (script : ScriptTrace.Capture) (checked : List Receipt) (rounds : IO.Ref (Array Json)) :
    Branch.Exchanges BranchProbe.Transport :=
  ⟨script.exchange blake,
    fun call req => liftM ((if p.localHash then History.concreteExchange else p.history.exchange) rounds call req),
    fun req => liftM (p.note.exchange none req), fun req => liftM (SaplingTree.exchange p.sapling none req),
    job, checked, historicalInspect p script⟩

/-- Build the authorizer from its pure normalization and exact reached
allocation, capture, challenge, and reference callbacks. The postcondition
relates the returned bundle to the very capture used to populate it. -/
private def HistoricalAuthorizeEvaluation (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (b : Branch.Backend BranchProbe.Transport) (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (live : World → Prop) (s : World) (post : Branch.Exchanges BranchProbe.Transport → ScriptTrace.Capture → World → Prop) : Prop :=
  ∃ normalized, HistoricalNormalizationSource p mode scope rows normalized ∧
    At p.note.allocateJob s fun note t => live t ∧ ∃ job, note = .ok job ∧
      At p.sapling.allocateJob t fun sapling u => sapling = .ok job ∧ live u ∧
        At (ScriptTrace.capture p.note.path b.job scope.commitments.projection scope.prepared normalized
          p.localHash false p.script (historicalJobs p mode scope)) u fun script v => live v ∧
          At (historicalChallenge p job script) v fun checked w => live w ∧
            (p.script.enabled && !script.shaBound checked) = false ∧
            At (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) w fun rounds z =>
              live z ∧ post (historicalExchanges p b.blake job script checked rounds) script z

private theorem transportTurn {α β : Type} {op : BranchProbe.Transport α} {next : α → BranchProbe.Transport β}
    {a : α} {s t : World} {out : EST.Out IO.Error IO.RealWorld (Except Branch.Failure β)}
    (first : op.run s = .ok (.ok a) t) (tail : (next a).run t = out) : (op >>= next).run s = out :=
  bind_run first tail

private theorem liftTurn {act : IO α} {a : α} {s t : World} (ran : act s = .ok a t) :
    (liftM act : BranchProbe.Transport α).run s = .ok (.ok a) t :=
  bind_run ran rfl

set_option maxHeartbeats 400000 in
/-- Discharge the authorizer of the actual backend allocation. No world or
provider can be replaced between original allocation and the parent-specific
receipt plan. -/
private theorem historical_backend_authorize_eval {p mode b start allocated scope rows live s post}
    (host : BranchProbe.backend p mode start = .ok b allocated)
    (turns : HistoricalAuthorizeEvaluation p mode b scope rows live s post) :
    At (b.authorize scope rows).run s (fun r t =>
      live t ∧ ∃ calls script, r = .ok calls ∧ post calls script t) := by
  obtain ⟨normalized,source,ne,t,note,ht,job,rfl,se,u,sapling,rfl,hu,
    script,v,captured,hv,checked,w,challenged,hw,sha,rounds,z,allocatedRounds,hz,done⟩ := turns
  have normal := source.complete
  unfold BranchProbe.backend at host
  obtain ⟨issued,k,_,rest⟩ := BranchProbe.returned_bind host
  obtain ⟨trace,l,_,rest⟩ := BranchProbe.returned_bind rest
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj rest
  unfold historicalNormalized at normal
  cases norm : (p.sproutGroth16.normalize scope
    (JoinSplitSignatures.wireJobs p.joinSplitSignatures (historicalJobs p mode scope)) rows).mapError
      (Branch.Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs) with
  | error e => simp [norm,Except.bind,bind] at normal
  | ok native =>
    simp only [norm,Except.bind,bind] at normal
    have sig : (match p.joinSplitSignatures with
      | none => pure native
      | some check => (MixedBlockValidation.localSignatureReceipts check scope native (historicalJobs p mode scope)).mapError
          Branch.Failure.finish) = .ok normalized := normal
    refine ⟨_,z,?_,hz,_,script,rfl,done⟩
    let blake := BranchProbe.blakeExchange p trace
    change ((do
      let n ← ExceptT.mk (pure ((p.sproutGroth16.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (historicalJobs p mode scope)) rows).mapError
          (Branch.Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs)))
      let r ← match p.joinSplitSignatures with
        | none => pure n
        | some check => ExceptT.mk (pure ((MixedBlockValidation.localSignatureReceipts check scope n
            (historicalJobs p mode scope)).mapError .finish))
      let .ok noteJob ← liftM p.note.allocateJob | throw Branch.Failure.resource
      let .ok saplingJob ← liftM p.sapling.allocateJob | throw Branch.Failure.resource
      unless noteJob == saplingJob do throw Branch.Failure.provider
      let script ← ExceptT.mk do
        try return .ok (← ScriptTrace.capture p.note.path issued scope.commitments.projection scope.prepared
          r p.localHash false p.script (historicalJobs p mode scope))
        catch e =>
          if p.script.enabled && e.toString.contains "script-backend resource:" then return .error Branch.Failure.resource
          throw e
      let checked ← match p.scriptChallenge with
        | none => pure script.receipts
        | some challenge => do
          let changed ← liftM (ScriptTrace.challenge challenge script.receipts)
          let detail := Json.mkObj [("job", toJson noteJob), ("scriptMode", toJson p.script.name),
            ("scriptChallenge", toJson challenge), ("scriptCaptured", ScriptTrace.traceJson script.receipts),
            ("scriptTrace", ScriptTrace.traceJson changed), ("finished",toJson false)]
          liftM (IO.eprintln detail.compress)
          pure changed
      if p.script.enabled && !script.shaBound checked then throw Branch.scriptAssociation
      let rounds ← liftM (IO.mkRef (#[] : Array Json))
      pure (historicalExchanges p blake noteJob script checked rounds) : BranchProbe.Transport _).run s) =
        .ok (.ok (historicalExchanges p blake job script checked rounds)) z
    rw [norm]
    refine transportTurn (op := ExceptT.mk (pure (.ok native))) (a := native) (s := s) (t := s) rfl ?_
    cases signatures : p.joinSplitSignatures
    case' none =>
      simp only [signatures] at sig ⊢
      have eq := Except.ok.inj sig
      refine transportTurn (op := pure native) (a := normalized) (s := s) (t := s) (by cases eq; rfl) ?_
    case' some check =>
      simp only [signatures] at sig ⊢
      refine transportTurn (op := ExceptT.mk (pure ((MixedBlockValidation.localSignatureReceipts check scope native
        (historicalJobs p mode scope)).mapError .finish))) (s := s) (t := s) (a := normalized)
        (congrArg (fun r => EST.Out.ok r s) sig) ?_
    all_goals
      refine transportTurn (liftTurn note) ?_
      refine transportTurn (liftTurn sapling) ?_
      simp only [beq_self_eq_true, ↓reduceIte]
      refine transportTurn (op := ExceptT.mk _) (s := u) (t := v) (a := script) ?_ ?_
      · refine bind_run (a := Except.error (.ok script)) (t := v) ?_ rfl
        change EST.tryCatch _ _ u = _
        unfold EST.tryCatch
        dsimp only at captured
        simp only [bind,instMonadEIO._aux_13,EST.bind,captured]
        rfl
    all_goals
      cases h : p.scriptChallenge
      case' none =>
        simp only [historicalChallenge,h] at challenged
        obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj challenged
        refine transportTurn (op := pure script.receipts) (s := v) (t := v) (a := script.receipts) rfl ?_
      case' some challenge =>
        simp only [historicalChallenge,h] at challenged
        obtain ⟨changed,i,hchange,rest⟩ := BranchProbe.returned_bind challenged
        obtain ⟨⟨⟩,j,hlog,tail⟩ := BranchProbe.returned_bind rest
        obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj tail
        refine transportTurn (liftTurn hchange) (transportTurn (liftTurn hlog) ?_)
        refine transportTurn (op := pure changed) (s := j) (t := j) (a := changed) rfl ?_
    all_goals
      simp only [sha,Bool.false_eq_true,↓reduceIte]
      exact transportTurn (liftTurn allocatedRounds) rfl

/-- This witness is obtained from the concrete producer, not from finalizer
delivery. It records exactly the representation used by the local replay. -/
def CapturedReplay {live : World → Prop} (cells : HistoricalCaptureCells live) (script : ScriptTrace.Capture)
    (job : Nat) (scope : MixedBlockValidation.Prepared) : Prop :=
  ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job scope.commitments.projection scope.prepared script.receipts = .ok () ∧
  ∀ (other : List Request → BranchProbe.Transport (List Reply)) s,
    cells.Indexed script 0 s → HistoricalAt (cells.Indexed script script.replies.size) s
      (ScriptExecution.checkM (script.exchange other) job scope.commitments.projection scope.prepared script.receipts) (.ok ())

/-- The selected Script producer is described by original-source events, its
ordered receipt inventory, and delivery of the reached physical primitives.
Neither the Script driver nor capture is supplied as a completed action. -/
def HistoricalCaptureTurns (m : Meaning) (p : BranchProbe.Providers) (job : Nat) (raw : ByteArray)
    (scope : MixedBlockValidation.Prepared) (original : List Receipt) (jobs : List Job)
    (live : World → Prop) (s : World)
    (post : ScriptTrace.Capture → HistoricalCaptureCells live → World → Prop) : Prop :=
  ∃ (cells : HistoricalCaptureCells live) (owns : ScriptBackend.Backend → Prop),
    ∃ receipts replies hash160,
      At (ScriptBackend.Backend.create p.note.path) s (fun backend t => owns backend ∧ live t) ∧
      (∀ backend, owns backend → ∀ w, live w →
        At backend.stop w (fun _ t => live t ∧ Preserves cells.Holds w t)) ∧
      ExactSuccessfulReceipts jobs original ∧ (∀ r ∈ original, r.scriptExecution = none) ∧
      ScriptSites scope.commitments.projection original ∧
      ProfileAgreement p.script m.transparent.script ∧
      SuccessfulDrives (VMFact m.sha raw scope.commitments.projection scope.prepared m.transparent.script job p.script)
        original ∧
      ReceiptInventory (VMFact m.sha raw scope.commitments.projection scope.prepared m.transparent.script job p.script)
        scope.commitments.projection scope.prepared false original receipts replies hash160 ∧
      (∀ backend, owns backend → HistoricalPrimitiveDelivery cells backend m.sha raw
        scope.commitments.projection scope.prepared m.transparent.script job p.script) ∧
      (∀ script w, script.receipts = receipts → script.replies = replies → script.concrete = true →
        script.localSha = p.script.enabled → script.hash160 = hash160 →
        cells.Indexed script 0 w → post script cells w)

theorem HistoricalCaptureTurns.run {m p job raw scope original jobs live s post}
    (turns : HistoricalCaptureTurns m p job raw scope original jobs live s post) :
    At (ScriptTrace.capture p.note.path job scope.commitments.projection scope.prepared original true false p.script jobs) s
      (fun script t => live t ∧ (p.script.enabled && !script.shaBound script.receipts) = false ∧
        p.script.check script.receipts = true ∧ script.receipts.map Receipt.job = jobs ∧
        ∃ cells : HistoricalCaptureCells live, cells.Indexed script 0 t ∧
          CapturedReplay cells script job scope ∧ post script cells t) := by
  obtain ⟨cells,owns,receipts,replies,hash160,start,retire,native,clean,sites,profile,legal,inventory,delivery,tail⟩ := turns
  let service := HistoricalCaptureService.ofVM (path := p.note.path) cells owns retire native inventory delivery
  refine (service.capture s start).weaken ?_
  intro script w ⟨hr,hb,concrete,sha,hh,hpos,hmismatch,hw⟩
  exact ⟨hw, inventory.capture_shaBound clean script hr sha hh, hr ▸ inventory.profileChecked clean profile,
    hr ▸ inventory.jobs.trans (ordered_successful native).2, cells, ⟨hpos, hmismatch, hw⟩,
    inventory.replay clean sites legal cells script hr hb concrete,
    tail script w hr hb concrete sha hh ⟨hpos, hmismatch, hw⟩⟩

/-- The effects reached after source normalization. The original source,
selected schedule, and resulting capture are fixed by these parameters. -/
@[no_expose] def HistoricalAuthorizeDelivery (m : Meaning) (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (b : Branch.Backend BranchProbe.Transport) (raw : ByteArray) (scope : MixedBlockValidation.Prepared)
    (normalized : List Receipt) (live : World → Prop) (s : World)
    (post : Branch.Exchanges BranchProbe.Transport → ScriptTrace.Capture →
      HistoricalCaptureCells live → World → Prop) : Prop :=
  At p.note.allocateJob s fun note t => live t ∧ ∃ job, note = .ok job ∧
    At p.sapling.allocateJob t fun sapling u => sapling = .ok job ∧ live u ∧
      HistoricalCaptureTurns m p b.job raw scope normalized (historicalJobs p mode scope) live u
        (fun script cells v => At (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) v (fun rounds z =>
          live z ∧ Preserves cells.Holds v z ∧
            post (historicalExchanges p b.blake job script script.receipts rounds) script cells z))

/-- Availability at the source-normalized receipt plan, reached tree job
allocations, actual Script VM, and newly allocated history trace. -/
@[no_expose] def HistoricalAuthorizeTurns (m : Meaning) (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (b : Branch.Backend BranchProbe.Transport) (raw : ByteArray) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (live : World → Prop) (s : World)
    (post : Branch.Exchanges BranchProbe.Transport → ScriptTrace.Capture →
      HistoricalCaptureCells live → World → Prop) : Prop :=
  ∃ normalized, HistoricalNormalizationSource p mode scope rows normalized ∧
    HistoricalAuthorizeDelivery m p mode b raw scope normalized live s post

theorem HistoricalAuthorizeTurns.ofSource {m p mode b raw scope rows normalized live s post}
    (source : HistoricalNormalizationSource p mode scope rows normalized)
    (delivery : HistoricalAuthorizeDelivery m p mode b raw scope normalized live s post) :
    HistoricalAuthorizeTurns m p mode b raw scope rows live s post :=
  ⟨normalized,source,delivery⟩

/-- The public NU8 routes select concrete historical digest capture and no
diagnostic receipt mutation. Authorization consumes that exact capture. -/
theorem historical_backend_authorize {m p mode b start allocated raw scope rows live s post}
    (host : BranchProbe.backend p mode start = .ok b allocated)
    (concrete : p.localHash = true) (ordinary : p.scriptChallenge = none)
    (turns : HistoricalAuthorizeTurns m p mode b raw scope rows live s post) :
    At (b.authorize scope rows).run s (fun r t =>
      live t ∧ ∃ calls script, r = .ok calls ∧ calls.inspect = historicalInspect p script ∧
        calls.blake = script.exchange b.blake ∧ calls.receipts = script.receipts ∧
        p.script.check calls.receipts = true ∧ calls.receipts.map Receipt.job = historicalJobs p mode scope ∧
        ∃ cells : HistoricalCaptureCells live, cells.Indexed script 0 t ∧
          CapturedReplay cells script b.job scope ∧ post calls script cells t) := by
  apply historical_backend_authorize_eval host
  obtain ⟨normalized,ready,note⟩ := turns
  unfold HistoricalAuthorizeDelivery at note
  refine ⟨normalized,ready,note.weaken ?_⟩
  intro value t ⟨ht,job,noteJob,sapling⟩
  refine ⟨ht,job,noteJob,sapling.weaken ?_⟩
  intro value u ⟨saplingJob,hu,capture⟩
  refine ⟨saplingJob,hu,?_⟩
  rw [concrete]
  refine capture.run.weaken ?_
  intro script v ⟨hv, associated, checked, order, cells, ⟨pos, flag, _⟩, replay, rounds⟩
  refine ⟨hv,?_⟩
  simp only [historicalChallenge,ordinary]
  exact At.pure ⟨hv, associated, rounds.weaken (fun _ _ ⟨hz, frame, next⟩ =>
    ⟨hz, rfl, rfl, rfl, checked, order, cells, ⟨frame _ _ _ pos, frame _ _ _ flag, hz⟩, replay, next⟩)⟩

end Zcash.Runtime.NU8Capacity
