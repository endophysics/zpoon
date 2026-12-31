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
  ∃ normalized, historicalNormalized p mode scope rows = .ok normalized ∧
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
  obtain ⟨normalized,normal,ne,t,note,ht,job,rfl,se,u,sapling,rfl,hu,
    script,v,captured,hv,checked,w,challenged,hw,sha,rounds,z,allocatedRounds,hz,done⟩ := turns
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
    let blake := fun (requests : List Request) => ExceptT.mk do
      if p.localHash then
        if requests.isEmpty then return .ok []
        if requests.any (fun r => r.input.size > Zcash.Primitives.Blake2b256.Batch.maxInputBytes) then
          return .error Branch.Failure.resource
        if let .error _ ← (SignatureDigest.envelope requests).run then return .error Branch.Failure.resource
        return .ok (ConcreteBlake.exchange requests)
      match ← (SignatureDigest.exchange p.blake trace requests).run with
      | .error .transportLimit | .error .requestLimit => return .error Branch.Failure.resource
      | .error _ => return .error .provider
      | .ok replies => return .ok replies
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

/-- Availability at the source-normalized receipt plan, reached tree job
allocations, actual Script VM, and newly allocated history trace. -/
@[no_expose] def HistoricalAuthorizeTurns (m : Meaning) (p : BranchProbe.Providers) (mode : Ironwood.ProofMode)
    (b : Branch.Backend BranchProbe.Transport) (raw : ByteArray) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (live : World → Prop) (s : World)
    (post : Branch.Exchanges BranchProbe.Transport → ScriptTrace.Capture →
      HistoricalCaptureCells live → World → Prop) : Prop :=
  ∃ normalized, historicalNormalized p mode scope rows = .ok normalized ∧
    At p.note.allocateJob s fun note t => live t ∧ ∃ job, note = .ok job ∧
      At p.sapling.allocateJob t fun sapling u => sapling = .ok job ∧ live u ∧
        HistoricalCaptureTurns m p b.job raw scope normalized (historicalJobs p mode scope) live u
          (fun script cells v => At (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) v (fun rounds z =>
            live z ∧ Preserves cells.Holds v z ∧
              post (historicalExchanges p b.blake job script script.receipts rounds) script cells z))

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
