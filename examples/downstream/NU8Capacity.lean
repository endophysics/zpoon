import Zcash.Runtime.NU8ReturnedSelection

namespace NU8CapacityConsumer
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8ResourceTransport

open Zcash.Runtime.NU8Capacity.Selection

open Zcash.Validation.Historical Zcash.Runtime.Historical Zcash.Pools.Transparent.Script in
open Zcash.Runtime.NU8HistoricalScriptContexts in
/-- On the historical prefix, a native response resumes the reached hash
at its exact original site. Neither frame fit nor a successful `Backend.call`
is a premise. The selected primitive service still owns delivery and bytes. -/
theorem prefix_hash_turn {sha raw projection prepared j tx input wire events verdict} {coin : Output}
    (source : MixedBlockProjection.Source sha Zcash.Primitives.Blake2b256.Model.hash
      ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (selectedInput : tx.supported.inputs[input]? = some wire)
    (run : VM.Evaluation (ScriptExecution.context tx input wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict) {ordinal site algorithm bytes output}
    (reached : events[ordinal]? = some (.hash site algorithm bytes output))
    (job : Nat) (bounded : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (owner : j.profileSha256 = Protocol.hexOfBytes profile.val)
    (backend : ScriptBackend.Backend) :
    let ctx := eventContext (origin j) job j.txIndex (ScriptExecution.version tx) tx.branch input ordinal
    let pending := VM.Event.hash site algorithm bytes .empty
    ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] ∧
      ∀ result w t, ScriptBackend.nativeEventExchange backend ctx pending w = .ok #[result] t →
        ScriptBackend.decodeResult algorithm.width result = .ok output →
        backend.call ctx pending w = .ok (.hash site algorithm bytes output) t := by
  have fit := Zcash.Runtime.NU8HistoricalScriptCapacity.prefix_ordinary_site source selected
    selectedInput run reached job bounded height profile owner
  exact ⟨ScriptBackend.event_fits_frames fit.1,
    fun _ _ _ delivered decoded => ScriptBackend.call_hash_complete fit.1 delivered decoded⟩

/-- The selected individual constructors cover the source inventory at
these exact occurrences. Even a locally checked job needs no assumed
successful collector or result from a previously issued attempt. -/
theorem exact_edge {m s generation raw source build keys action} (session : Nat)
    (domain : SupportedSource m s generation raw source)
    (allowed : SourceAllowed m s generation raw source build)
    (localProofs : ∀ trees mmr jobs original,
      Admitted m (scope s generation raw) (source.fill trees mmr) jobs build original →
        Zcash.Runtime.NU8SelectedEvidence.Realization m keys action jobs) :
    ∃ trees mmr jobs original selected, SourceHistory.Canonical m s generation raw source trees mmr ∧
      Admitted m (scope s generation raw) (source.fill trees mmr) jobs build original ∧
      Zcash.Runtime.NU8SelectedEvidence.Selected m keys action session (scope s generation raw)
        (source.fill trees mmr) jobs build original selected := by
  obtain ⟨trees,mmr,jobs,original,canonical,sourceOK⟩ := domain.admitted allowed
  obtain ⟨selected,ready⟩ := (localProofs _ _ _ _ sourceOK).admitted session sourceOK
  exact ⟨trees,mmr,jobs,original,selected,canonical,sourceOK,ready⟩

/-- The actual selected V7 worker, including its owned trace references,
reached supervisor confirmation, selected native payloads and mandatory
spool. The script, bundle and recovery hypotheses are on producer inputs. -/
theorem exact_recorded_modern {m s g raw i live action session old attempts memo budget atWorld}
    {p : Zcash.Runtime.NU8Acceptance.Providers}
    (domain : SupportedSource m s g raw i)
    (allowed : SourceAllowed m s g raw i p.scripts.pq.identity)
    (sessionWidth : session < 2 ^ 64)
    (attemptRoom : g < budget) (ready : ModernReady p)
    (compatible : (p.localRedJubjub && p.localSapling.isSome) = false) (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode p action)
    (profile : Zcash.Runtime.NU8AttemptCapacity.Profile p (scope s g raw))
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects p live)
    (localProofs : ∀ trees mmr plan original,
      Admitted m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity original →
        Zcash.Runtime.NU8SelectedEvidence.Realization m p.localSapling action plan)
    (confirm : ∀ sup, p.sapling.supervision = some sup →
      ModernConfirmation live p action session (scope s g raw) atWorld sup)
    (start : live atWorld) :
    ∃ trees mmr jobs records, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) jobs p.scripts.pq.identity records ∧
      ∀ job (host : Resources.RouteCapacity.Vector) cut width,
      ModernRun p live atWorld job →
      Covers host (serial (workerNeed m s g raw i p action session job jobs records)
        (spoolRowNeed cut width)) →
      SpoolSupply live attempts (modernPreparation old p action memo budget session (scope s g raw))
        atWorld cut width (host .attemptSpoolBytes) →
      (CoveredIndividual host p action m (scope s g raw) i.block session job jobs records →
        ∀ u, ModernStart atWorld u →
          WorkerPrimitives live p action m (scope s g raw) (i.fill trees mmr) session job u ∧
          WorkerInputs m effects.refs p action (scope s g raw) (i.fill trees mmr) session job jobs records u) →
      At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session (scope s g raw))
        atWorld (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧
          Source m (scope s g raw) out.after ∧ out.assurance.entries = [] ∧
          out.after.balances = i.proposal.economics.after ∧
          out.after.nsmValueBalance = i.proposal.economics.change.child) := by
  obtain ⟨trees,mmr,jobs,prior,records,canonical,_,selected⟩ := exact_edge session domain allowed localProofs
  refine ⟨trees,mmr,jobs,records,canonical,selected.admitted.obligations,?_⟩
  intro job host cut width allocated room spool service
  refine (reached_source_at (job := job) (host := host) domain allowed selected.admitted attemptRoom ready
    compatible mode profile effects
    ⟨allocated,room.trans (left _ _),spool.modern (room.trans (right _ _)),
      fun cover u opened => (service cover u opened).1,
      fun cover u opened => WorkerInputs.delivered selected sessionWidth domain.generationABI (service cover u opened).2,
      confirm⟩ start).weaken ?_
  intro _ _ ⟨active,out,ran,same,source,individual⟩
  exact ⟨active,out,ran,same,source,individual,
    same.symm ▸ selected.admitted.resolution.ledger (x := i.fill trees mmr)⟩

open Zcash.Runtime in
/-- The selected payloads are admitted against the actual byte settings
and the reached owner's remaining credit, before sending any packet. -/
theorem exact_batch_packets {p : NU8Acceptance.Providers} {check : NU8AttemptCapacity.Action}
    {bp : Parallel.Plan} {limits : NU8MixedShieldedWire.Limits} {h : NU8BatchOwner.Handle}
    {lock : NU8BatchOwner.LockModel h} {s} {host : Resources.RouteCapacity.Vector}
    (items : Transport.MixedItems bp.mixed (Transport.residualJobs p.localSapling.isSome check.isSome bp.shielded)
      (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound))
    (owner : Transport.MixedOwners bp.mixed)
    (room : Covers host (Transport.batchMixedExtent bp p.localSapling.isSome check.isSome []).vector)
    (requests : limits.requestBytes = 0 ∨ host .requestBytes ≤ limits.requestBytes)
    (replies : limits.outputBytes = 0 ∨ host .replyBytes ≤ limits.outputBytes)
    (issued : (lock.state s).owner.issued.size ≤ h.cap)
    (credit : Covers (BatchSchedule.available h lock s)
      (BatchSchedule.reservation h (BatchSchedule.groups bp check.isSome p.localSapling.isSome))) :
    (∃ slots, bp.shielded.zipIdx.mapM (if check.isSome then
        NU8BatchWire.requestLocalAction bp limits p.localSapling.isSome else
        NU8BatchWire.request bp limits p.localSapling.isSome) = .ok slots ∧
      NU8ParallelWire.admitFrom limits.requestBytes NU8BatchWire.Request.packet slots = true) ∧
    NU8AttemptCapacity.batchGroups p check bp limits =
        .ok (BatchSchedule.groups bp check.isSome p.localSapling.isSome) ∧
      NU8AttemptCapacity.Funded h lock (BatchSchedule.groups bp check.isSome p.localSapling.isSome) s := by
  obtain ⟨slots,selected,admitted⟩ := Transport.batchAdequate (plan := bp) (limits := limits)
    (localSapling := p.localSapling.isSome) (localAction := check.isSome) (rows := []) items owner
    (Transport.MixedQuotas.of_host room requests replies)
  obtain ⟨packets,built,admit⟩ := Transport.batchProducer_admits selected admitted
  exact ⟨⟨packets,built,admit⟩,BatchSchedule.source_funded (p := p) (check := check)
    (bp := bp) (limits := limits) (lock := lock) (rows := packets) (by cases check <;> exact built) issued credit⟩

/-- Report interruption is independent of the selected state. The same
exact installed result remains the witness when the consumer loses output. -/
theorem interrupted_output {publish : IO α} {report : α → IO Unit} {world : World}
    {installed : α → World → Prop}
    (ran : At publish world installed)
    (closed : ∀ a t, installed a t → ∃ error u, report a t = .error error u) :
    ∃ a t e u, publish world = .ok a t ∧ installed a t ∧
      Zcash.Runtime.Report.publishThenReport publish report world = .error e u :=
  report_stopped ran closed

open Zcash.Runtime Zcash.Runtime.NU8AttemptCapacity Zcash.Runtime.NU8ScriptSupply in
open Zcash.Runtime.NU8ParallelScriptOwnership (LocalTask) in
open Authorization in
/-- The issued nonempty pool reaches its sample from a VM run, local task
ownership and reached primitive responses, not from a predicted task result. -/
theorem pooled_old_input {live id origin prepared r path profile pool j row prim s cap}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok [j])
    (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row)
    (wave : Wave live pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldSample path origin prepared.request.parameters.job j profile) cap)
    (owner : LocalTask path profile (wave.ready j))
    (turn : ∀ backend observed, owner.Opened backend observed → ∀ i e, row.events[i]? = some e →
      FramedPrimitive (owner.owned backend observed) backend
        (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e)
    (width : 0 < pool.plan.owner.limits.workers) (hs : live s)
    (enough : cap = 0 ∨ oldNeed ⟨Legacy.binding prepared.flight.context.profile prepared.request,[row]⟩ ≤ cap) :
    At (NU8ParallelPool.run pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldTask path origin prepared.request.parameters.job j profile) cap) s
      (fun out t => live t ∧ ∃ rows, out = .ok rows ∧
        let b := Legacy.binding prepared.flight.context.profile prepared.request
        NU8ParallelVM.oldPrefix b cap rows = .ok ⟨b,[row]⟩) := by
  refine (old_singleton ctx planned source wave owner turn width hs).weaken ?_
  rintro _ _ ⟨rfl,done⟩
  exact ⟨done,_,rfl,(old_singleton_prefix _ _ _).trans (if_pos enough)⟩

open Zcash.Experimental.NU8.Selection Monetary

/-- A failed speculative suffix can have reached several private installs.
The returned generation advances through the failed check, but monetary
readback uses exactly the incumbent's selected opening spine. -/
theorem failed_replacement_keeps_money {m p book key tip base s t stop} {v : Validators IO}
    {boundary : Boundary m p}
    (winner : nominate book = .ok tip) (ticketOwner : key = ticket book tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (stopped : Stopped Controller.generation (checkM v) (@install)
      ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) 0 s t stop)
    (reason : stop.reason = .modern (.operational "partial response"))
    (incumbent : SelectedSpine boundary book.current.session book.current.active) :
    At (publishM v book key) s (fun result _ =>
      Nonempty (SelectedSpine boundary book.current.session result.book.current.active)) := by
  have reached := Zcash.Runtime.NU8Capacity.Selection.publish_stopped winner ticketOwner cut stopped
  have blocked : classify stop.reason ≠ .published := by
    rw [reason]
    exact (by decide : Zcash.Chain.Historical.Selection.Status.blocked ≠ .published)
  exact refused_money (v := v) (book := book) (key := key) ⟨_,t,reached,blocked⟩ incumbent

open Parallel.SpendBatch

section NativeComparison
open Zcash.Runtime.Historical Zcash.Validation.Historical JoinSplitPlan
open Zcash.Chain.Historical Zcash.Primitives.Historical
open Zcash.Runtime.NU8HistoricalCapture (HistoricalCaptureCells)

/-- The selected deployment retains both native job families and does not
substitute local Sapling authorization. Use the same endpoint for every
historical edge, including the eligibility recheck. -/
def comparison (e : Endpoint) (key : Zcash.Primitives.Groth16.SelectedSproutKey) : Endpoint :=
  { e with
    historical := { e.historical with
      localHash := true
      localSapling := none
      sproutGroth16 := .compare key
      sproutPhgr := .native
      execution := none
      joinSplitSignatures := some (.compare .modern) }
    providers := {e.providers with localSapling := none, localRedJubjub := false} }

/-- Paired proof and signature verification, with the original occurrence
order and native rows. The allocation and Script callback refer to the
same normalized inventory, here the unchanged wire input. -/
theorem comparison_authorize (e : Endpoint) (key : Zcash.Primitives.Groth16.SelectedSproutKey)
    {sha blake cursor m mode b raw scope rows live s post}
    (projected : MixedBlockProjection.Source sha blake cursor scope.commitments.projection)
    (ordered : rows.map Receipt.job = historicalJobs (comparison e key).historical mode scope)
    (verified : ∀ inventory, plan Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash
        scope.prepared scope.commitments.projection = .ok inventory →
      let jobs := historicalJobs (comparison e key).historical mode scope
      let route := (comparison e key).historical.proofs
      route.Rows scope.prepared jobs (inventory.selectedProofCalls route) rows ∧
      MixedBlockValidation.LocalSignatureSource (.compare .modern) scope jobs inventory rows)
    (deliver : HistoricalAuthorizeDelivery m (comparison e key).historical mode b raw scope rows live s post) :
    HistoricalAuthorizeTurns m (comparison e key).historical mode b raw scope rows live s post ∧
    rows.map Receipt.job = (comparison e key).historical.proofs.wireJobs
      (JoinSplitSignatures.wireJobs (comparison e key).historical.joinSplitSignatures
        (historicalJobs (comparison e key).historical mode scope)) := by
  have source : HistoricalNormalizationSource (comparison e key).historical mode scope rows rows := by
    apply HistoricalNormalizationSource.ofProjection projected
    intro inventory h
    obtain ⟨proofs, signatures⟩ := verified inventory h
    exact ⟨rfl, fun _ => proofs, fun check eq => by
      cases Option.some.inj eq
      exact signatures⟩
  exact ⟨HistoricalAuthorizeTurns.ofSource source deliver, source.wireJobs ordered⟩

/-- V4 and V5/V6 use the captured backend's concrete Sapling exchange.
The provider owns proof decisions; the two digest schedules require
neither a preimage fit hypothesis nor a supplied interpreter result. -/
theorem comparison_digests (e : Endpoint) (key : Zcash.Primitives.Groth16.SelectedSproutKey) (trace : IO.Ref (List Lean.Json))
    (capture : ScriptTrace.Capture) (job : Nat) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) {s : World} {live : World → Prop} (ready : live s) :
    let send := capture.exchange (BranchProbe.blakeExchange (comparison e key).historical trace)
    let proj := scope.commitments.projection
    HistoricalAt live s (SaplingAuthorization.checkM send job proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange job proj rows) ∧
    HistoricalAt live s (SaplingV4.checkM send job scope.prepared proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange job scope.prepared proj rows) := by
  have captured := (HistoricalDigest.ConcreteActor.selected (p := (comparison e key).historical) rfl trace).capture capture
  exact ⟨HistoricalDigest.sapling_direct _ captured _ _ _ ready,
    HistoricalDigest.saplingV4_direct _ captured _ _ _ _ ready⟩

/-- Construct the paired historical finish service even when an original V4
JoinSplit is present. The checked inventory includes that proof occurrence;
its actual JoinSplit checker needs no local exchange delivery premise. -/
theorem comparison_v4_joinsplit_finish (e : Endpoint) (key : Zcash.Primitives.Groth16.SelectedSproutKey)
    (trace : IO.Ref (List Lean.Json)) {m action live} {c : Branch.Controller} {x : Branch.Candidate}
    {after : Branch.Path → Prop} {b : Branch.Backend BranchProbe.Transport}
    {calls : Branch.Exchanges BranchProbe.Transport} {capture : ScriptTrace.Capture}
    {scope : MixedBlockValidation.Prepared} {s : World} {result : MixedBlockValidation.Accepted}
    {cells : HistoricalCaptureCells live} {txIndex jsIndex description}
    (present : (⟨txIndex, jsIndex, .groth16 description⟩ : SproutSource.Occurrence) ∈
      SproutSource.fromOriginal scope.commitments.projection)
    (size : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes)
    (exchange : calls.blake = capture.exchange (BranchProbe.blakeExchange (comparison e key).historical trace))
    (localChecks : HistoricalLocalAuthorization (comparison e key).historical action scope)
    (inputs : HistoricalFinish.Inputs m (historicalReceiptMode (comparison e key).historical action)
      b.job calls.noteJob scope calls.receipts result)
    (external : HistoricalFinish.Turns cells capture (comparison e key).historical m calls
      (historicalReceiptMode (comparison e key).historical action) b.job scope s)
    (installed : after ⟨result.after, ⟨c.generation + 1, x.source, c.active.state, result⟩ :: c.active.records⟩) :
    HistoricalFinishService m (comparison e key).historical action c x live after b calls capture cells scope s result ∧
    ∃ inventory, (∃ tx ∈ inventory, ∃ row ∈ tx.proofs, row.site = ⟨txIndex, jsIndex, .groth16 description⟩) ∧
      ∀ w, (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
        calls.blake b.job scope.prepared scope.commitments.projection calls.receipts).run w =
        .ok (.ok (.ok inventory)) w := by
  obtain ⟨_, original⟩ := inputs.joinSplit.original
  obtain ⟨inventory, checked⟩ := inputs.joinSplit.checked
  have occurrence := JoinSplitPlan.select_source original (check_iff.mp checked).1 present
  refine ⟨⟨localChecks, inputs, external, installed⟩, inventory, occurrence, ?_⟩
  have actor : HistoricalDigest.ConcreteActor calls.blake :=
    exchange.symm ▸ (HistoricalDigest.ConcreteActor.selected (p := (comparison e key).historical) rfl trace).capture capture
  have joined := (JoinSplitPlan.checkM_eq_pure Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.Model.hash
    MixedBlockValidation.joinSplitSha ConcreteBlake.exchange
    (Zcash.Primitives.Sha256.Batch.ideal_truthful _) ConcreteBlake.exchange_truth b.job scope.prepared
    scope.commitments.projection calls.receipts
    (JoinSplitPlan.budget_of_source Zcash.Primitives.Blake2b256.Model.hash original size)).trans checked
  intro w
  rw [HistoricalDigest.joinSplits_direct calls.blake actor, joined] <;> rfl

end NativeComparison

/-- A historical occurrence followed immediately by activation. The second
source and its price are attached to the first actual installed child. -/
theorem historical_then_activation {m recipes e limit live c x y s price next after}
    (refs : Zcash.Runtime.NU8AttemptCapacity.References live) (disk : Nat)
    (lane : route c.active.image = .ok .historical)
    (first : RankedHistory recipes e.receiptMode (HistoricalEdges e limit m live disk) e.localSprout c x s price after)
    (empty : y.block.receipts.isEmpty = true)
    (second : ∀ (ok : Checked c x) t, checkM (e.validators limit) c x s = .ok (.ok ok) t →
      after ok.image.past → route (install ok).active.image = .ok .activation ∧
        ∃ post, EdgeSupply recipes e limit m True refs disk (install ok) y t next post) :
    Itinerary (e.validators limit) (RankedHistory recipes e.receiptMode (HistoricalEdges e limit m live disk) e.localSprout)
      (EdgeSupply recipes e limit m True refs disk) c [x,y] s (serial price next) := by
  refine .historical lane first (fun _ _ => next) (fun _ _ => Covers.refl _) ?_
  intro ok t reached past
  obtain ⟨activation,post,services⟩ := second ok t reached past
  exact .single (.inl activation) empty services

open Zcash.Runtime Zcash.Runtime.NU8Prefix in
/-- The selected production startup, including key acquisition, consumes a
raw block and positioned source lines, not an already initialized prefix. -/
theorem local_worker_startup {options startup profileBytes raw cut live paths m lines s monitor}
    (input : WorkerOpening options startup profileBytes raw cut live)
    (config : startup.config = .local .modern)
    (data : input.Prefix m lines paths) (initial : live s)
    (host : Resources.RouteCapacity.Vector)
    (resources : ∀ setup, input.Established setup → ∀ c : Zcash.Chain.Historical.Branch.Controller, c.generation = setup.last →
      HistoricalPrefix m (historicalReceiptMode setup.providers
        (options.authorization.action.map NU8Acceptance.historicalAction)) setup lines c →
      ∀ tag, Covers host (HistoricalWork.startup m.sha startup.config tag c.active)) :
    At (do
      let setup ← NU8Acceptance.prepareWorkerReplay options paths cut monitor
      let replay ← NU8Acceptance.replayPrepared options paths setup
      return (setup,replay)) s (fun (setup,replay) _ =>
        setup.providers.execution = some (.local .modern) ∧
        Zcash.Validation.Historical.LocalHeader.GenesisSource setup.deployment raw replay.initial ∧
        SelectedPrefixParent replay.controller.active ∧
        (∀ tag, Covers host (HistoricalWork.startup m.sha (.local .modern) tag replay.controller.active)) ∧
        ∀ session limits (recipes : SourcePlan) (paid : OwnedEntry → Prop),
          RetainedBook m recipes replay.controller.active paid
            (Zcash.Experimental.NU8.Selection.start replay.controller session limits)) := by
  apply (input.prepare (paths := paths) (monitor := monitor) initial).bind
  rintro setup t ⟨ht,opened⟩
  apply (data.replay opened ht).bind
  rintro replay u ⟨_,_,history,genesis,parent⟩
  exact At.pure ⟨opened.1.trans (congrArg some config),genesis,parent,
    by rw [← config]; exact resources setup opened replay.controller history.cut history.spine,
    fun session limits recipes paid => RetainedBook.started recipes paid session limits history⟩

open Zcash.Runtime Zcash.Runtime.NU8Prefix in
/-- The nonempty case constructs the line service, rather than assuming a
prefix validator. Price every actual preparation tag on the retained H1. -/
theorem first_raw_startup {options startup profileBytes raw cut live m lines paths check monitor s}
    {input : WorkerOpening options startup profileBytes raw cut live}
    (data : input.OneLine m lines paths check) (initial : live s) :
    At (do
      let setup ← NU8Acceptance.prepareWorkerReplay options paths cut monitor
      let replay ← NU8Acceptance.replayPrepared options paths setup
      pure (setup, replay)) s (fun (setup, replay) _ => input.Replayed m lines setup replay ∧
        replay.controller.active.state.height = 1 ∧ ∃ e, e ∈ replay.controller.active.records ∧
        ∀ tag, HistoricalWork.proofCalls startup.config e ≤
          HistoricalWork.startup m.sha startup.config tag replay.controller.active (.work .shieldedProofs)) := by
  refine (data.startup (monitor := monitor) initial).weaken ?_
  rintro ⟨setup,replay⟩ _ ⟨_,replayed,one,inhabited⟩
  obtain ⟨e,occurred⟩ := List.exists_mem_of_ne_nil _ inhabited
  exact ⟨replayed,one,e,occurred,fun tag => HistoricalWork.selected_proofs
    (HistoricalWork.startup_edge (Covers.refl (HistoricalWork.startup m.sha startup.config tag
      replay.controller.active)) occurred)⟩

open Zcash.Runtime.NU8Prefix Zcash.Chain.Historical in
/-- Start the public retained book from the returned raw-genesis replay,
    reading its independently derived original UTXO and MMR provenance. -/
theorem raw_local_root {m setup file actions lines live s profileBytes raw cut}
    (genesis : RawGenesisSetup profileBytes raw false cut setup)
    (files : HistoricalPrefixFile setup file id actions lines live (HistoricalAttemptPrefixSupply m live) s)
    (opened : live 0 s) (recipes : SourcePlan) (paid : OwnedEntry → Prop)
    (session : Nat) (limits : Zcash.Chain.Historical.Selection.Limits) :
    At (replayFile setup file id actions) s (fun replay _ =>
      Zcash.Validation.Historical.LocalHeader.GenesisSource setup.deployment raw replay.initial ∧
      SelectedPrefixParent replay.controller.active ∧
      RetainedBook m recipes replay.controller.active paid
        (Zcash.Experimental.NU8.Selection.start replay.controller session limits)) := by
  refine (replayFile_raw_complete genesis files opened).weaken ?_
  rintro _ _ ⟨_,replay,origin,parent⟩
  exact ⟨origin,parent,RetainedBook.started recipes paid session limits replay⟩

open Zcash.Runtime.NU8Prefix Zcash.Runtime.Historical Zcash.Chain.Historical in
/-- Supply two actual positioned lines, not a postulated valid prefix.
The second service is required only for the installed first return and
that operation's own post-world. -/
theorem two_line_startup {m setup file use actions lines live initial x₁ x₂}
    (height : setup.initial.height = 0) (profile : setup.initial.profile = setup.deployment)
    (cut : setup.last = 2) (opened : live 0 initial)
    (decode₁ : decodeReplayAdvance setup.providers 1 0 (lines 1) = .ok x₁)
    (decode₂ : decodeReplayAdvance setup.providers 2 1 (lines 2) = .ok x₂)
    (first : At file.getLine initial (fun row t => row = lines 1 ∧ live 1 t ∧
      HistoricalAttemptPrefixSupply m live setup.providers use actions (historicalPrefixInitial setup) x₁ t))
    (second : ∀ (ok : Branch.Checked (historicalPrefixInitial setup) x₁) t u,
      file.getLine initial = .ok (lines 1) t →
      BranchProbe.attemptWith setup.providers 1 use setup.providers.execution.isSome actions (historicalPrefixInitial setup) x₁ t =
        .ok (.ok ok) u → live 1 u → At file.getLine u (fun row v => row = lines 2 ∧ live 2 v ∧
          HistoricalAttemptPrefixSupply m live setup.providers use actions (Branch.install ok) x₂ v))
    (eof : ∀ s, live 2 s → At file.getLine s (fun row t => row.isEmpty = true ∧ live 2 t)) :
    At (replayFile setup file use actions) initial (fun r t => live setup.last t ∧
      HistoricalReplay m (historicalReceiptMode setup.providers actions) setup lines r) :=
  replayFile_historical_complete height profile
    (HistoricalPrefixFile.ofTwoLines cut decode₁ decode₂ first second eof
      (historical_attempt_prefix_delivery m live)) opened

open Zcash.Runtime.NU8Prefix Zcash.Runtime.Historical Zcash.Chain.Historical Zcash.Validation.Historical in
/-- The selected next-line preparation rules out a parent with a coin
inserted at index zero of any transaction in that block. Neither the file
cursor nor the previous block's receipt metadata can mask that change. -/
theorem no_substituted_coin {m setup file use actions lines live initial c s t}
    (files : HistoricalPrefixFile setup file use actions lines live (HistoricalAttemptPrefixSupply m live) initial)
    (reached : HistoricalPrefixReached setup file use actions lines initial c s)
    (room : c.generation < setup.last) (before : live c.generation s) (after : live (c.generation + 1) t)
    (read : file.getLine s = .ok (lines (c.generation + 1)) t) :
    ∃ x scope, decodeReplayAdvance setup.providers (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x ∧
      MixedBlockValidation.prepare m.sha Zcash.Primitives.Blake2b256.Model.hash c.active.state
        ⟨x.source.raw,0,x.source.raw.size⟩ x.source.receivedAt = .ok scope ∧
      ∀ tx ∈ scope.commitments.projection.block.transactions, ∀ (d : Branch.Controller) coin v,
        c.generation = d.generation →
        d.active.state.utxos[({hash := tx.hash,index := 0} : Zcash.Types.OutPoint)]? = some coin →
        ¬ HistoricalPrefixReached setup file use actions lines initial d v := by
  obtain ⟨x,scope,decoded,prepared,vacant⟩ := files.admitted_vacancy reached room before after read
  exact ⟨x,scope,decoded,prepared,fun tx member _ _ _ generation inserted =>
    reached.excludes_coin generation (vacant tx member 0) inserted⟩

/-- Reissuing the same V7 transaction at a fresh generation recomputes
its digest projection. Signing observations and economic rows need not
be equal as Lean objects for the rank to agree. -/
theorem fresh_v7_recipe (base m item joined plan occurrence spent first second fees fees') :
    Recipe.modern (coordinates (issueV7 base m item joined plan occurrence spent 793 first fees)) =
      Recipe.modern (coordinates (issueV7 base m item joined plan occurrence spent 985 second fees')) :=
  congrArg Recipe.modern (coordinates_reissue base m item joined plan occurrence spent 793 985 first second fees fees')

open Zcash.Chain.Historical Zcash.Validation.Historical.MixedBlockValidation in
/-- The selected replay itself initializes the retained book. Publish its
root with no new work, even though its historical receipt list did not
include every job. Only the ordinary policy test is needed at this cut. -/
theorem omitted_startup_publication {m mode setup lines replay edge}
    (checked : HistoricalReplay m mode setup lines replay)
    (member : edge ∈ replay.controller.active.records)
    (omitted : ∃ job, job ∈ edge.result.checked.scope.prepared.jobs ∧
      job ∉ mode.jobs edge.result.checked.scope)
    (recipes : SourcePlan) (paid : OwnedEntry → Prop) (session : Nat)
    (limits : Zcash.Chain.Historical.Selection.Limits)
    (allowed : assess limits ⟨⟨replay.controller.active,[]⟩,[]⟩ ⟨⟨replay.controller.active,[]⟩,[]⟩ = .checked)
    (v : Validators IO) (s : World) :
    let b := start replay.controller session limits
    let tip : Tip := ⟨0,b.current.active⟩
    HistoricalPrefixEdge m mode edge ∧
    mode.jobs edge.result.checked.scope ≠ edge.result.checked.scope.prepared.jobs ∧
    RetainedBook m recipes replay.controller.active paid b ∧
    publishM v b (ticket b tip) s = .ok ⟨{b with current := retire b.current},.published,0⟩ s := by
  intro b tip
  obtain ⟨job,memberJob,absent⟩ := omitted
  have sound := RetainedBook.started recipes paid session limits checked
  have elected : nominate b = .ok tip := by
    simp [b,tip,start,nominate,winner,eligible,Zcash.Chain.Historical.Selection.start,
      Zcash.Chain.Historical.Selection.choose,allowed]
  have registered : RegisteredInputs b 0 (Zcash.Experimental.NU8.Selection.sequence b.current.active) := .nil
  have settled := RetainedSettlement.ofHistory sound elected registered
  refine ⟨(checked.spine.source edge member).1,fun eq => absent (eq.symm ▸ memberJob),sound,?_⟩
  exact publish_empty_replacement (base := b.current.active) sound settled elected (by rfl) (by rfl)

open Zcash.Chain.Historical Zcash.Validation.Historical.MixedBlockValidation in
/-- A nonempty local historical tip with an actually omitted Sapling job.
Its residual receipts stay on the retained stack through the fresh
activation publication. A native all-jobs observation would not suffice. -/
theorem local_tip_activation {m recipes root paid book tip p g x y s budget live price after}
    {host : Resources.RouteCapacity.Vector} (e : Endpoint)
    (domain : SupportedBook m recipes root paid book tip)
    (registered : RegisteredInputs book 0 (Zcash.Experimental.NU8.Selection.sequence book.current.active))
    (prior : RetainedPath m recipes root paid book.current.session p)
    (old : Checked ⟨p,g,book.current.session⟩ x)
    (accepted : Branch.Checked (historicalParent ⟨p,g,book.current.session⟩) x.block)
    (wasHistorical : route p.image = .ok .historical)
    (image : old.image = ⟨(Branch.install accepted).active,[]⟩)
    (source : HistoricalSource (.actionFull true) m (Branch.recorded accepted) true)
    (ranked : recipes x.rank = .historical (.actionFull true) accepted.result.checked.scope accepted.result.receipts true)
    (omitted : ∃ job, job ∈ accepted.result.checked.scope.prepared.jobs ∧
      job ∉ (ReceiptMode.actionFull true).jobs accepted.result.checked.scope)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok (install old).active)
    (one : replacement book.current.active tip.path = [y])
    (activation : route (install old).active.image = .ok .activation)
    (empty : y.block.receipts.isEmpty = true)
    (ready : ModernReady e.providers)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (initial : live s) (room : book.current.generation < budget) (funded : Covers host price)
    (supply : EdgeSupply recipes e budget m True effects.refs (host .attemptSpoolBytes)
      ⟨(install old).active,book.current.generation,book.current.session⟩ y s price after) :
    (ReceiptMode.actionFull true).jobs accepted.result.checked.scope ≠ accepted.result.checked.scope.prepared.jobs ∧
    At (publishM (e.validators budget) book (ticket book tip)) s (fun r _ => r.status = .published ∧ r.progress = 1 ∧
      Matches r.book.current.active tip.path ∧
      RetainedPath m recipes root paid book.current.session r.book.current.active) := by
  obtain ⟨job,member,missing⟩ := omitted
  refine ⟨fun h => missing (h.symm ▸ member),?_⟩
  have past := prior.historical old accepted wasHistorical image source ranked
  have worker := delivered_modern ready compatible mode effects _ _ _ _ _ supply initial room funded
  have published := publish_activation_replacement (v := e.validators budget) (s := s)
    (post := fun ready _ => (∀ entry ∈ ready.assurance.entries, paid entry) ∧
      SourceStep m (recipes y.rank) (install old).active.image.phase book.current.generation y.block.source
        (.modern ready.after)) domain.history
    (RetainedSettlement.ofHistory domain.history domain.nominated registered)
    domain.nominated cut one activation empty
    (worker.weaken fun _ _ ⟨_,out,ran,_,step,noBatch⟩ =>
      ⟨out,ran,⟨fun entry mem => by simp [noBatch trivial] at mem,step⟩,step⟩)
  apply published.weaken
  rintro r _ ⟨status,progress,matchTip,ok,ready,current,extended,charges,step⟩
  refine ⟨status,progress,matchTip,?_⟩
  rw [current]
  exact past.modern ok ready (.inl activation) empty extended charges step

/-- A provider refusal after successful resolution cannot receive the
unresolved allowance. It reserves a header exchange, not a measured IO cost.
The unopened tail requires no parent or provider assumption. -/
theorem resolved_failure {m c x i price e s t} (xs : List Zcash.Experimental.NU8.Selection.Request) (v : Validators IO)
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (source : PreparedSource m (modernScope c x) i)
    (room : Covers price (attempt m (modernScope c x) (some (i.view (modernScope c x)))))
    (ran : checkM v c x s = .ok (.error e) t) :
    let stop : Zcash.Experimental.NU8.Selection.Stop := ⟨e,0,c.generation⟩
    let prepared := some (i.view (modernScope c x))
    ReplayTariff m v c (x :: xs) 0 s (.error stop) t price [(c,prepared)]
      (Resources.Replacement.allowance m c x prepared) ∧
    1 ≤ Resources.Replacement.allowance m c x prepared .headerExchanges ∧
    ∀ cost, ¬ ReplayTariff m v c (x :: xs) 0 s (.error stop) t price [(c,none)] cost := by
  obtain ⟨candidate,_,staged,_⟩ := source.complete
  refine ⟨ReplayTariff.modern_failure lane empty source room ran,
    (Projection.modern source).headers lane empty staged,?_⟩
  intro cost priced
  cases priced.head_projection lane empty candidate staged

/-- A stopped suffix still owes the source and dispatch work of the failed
call. Neither its unvisited tail nor a fabricated successful edge is billed. -/
theorem stopped_dispatch {m v line book tip base s t stop demand parents cost host}
    (cover : Covers host (publicationNeed line book tip demand))
    (priced : ReplayTariff m v ⟨base,book.current.generation,book.current.session⟩
      (replacement book.current.active tip.path) 0 s (.error stop) t demand parents cost)
    (meter : Resources.Replacement.Host m) :
    Stopped Controller.generation (checkM v) (@install) ⟨base,book.current.generation,book.current.session⟩
      (replacement book.current.active tip.path) 0 s t stop ∧
    Resources.Replacement.budget meter (replacement book.current.active tip.path) parents = cost ∧
    ∀ axis, administrationAt book tip stop.progress axis + cost axis ≤ host (.work axis) :=
  ⟨priced.stopped,priced.budget meter,publication_prefix_covered cover priced⟩

open Zcash.Runtime Zcash.Runtime.NU8MonetaryPublication in
/-- A modern contender replaces the selected local history. Project both
activation and the actual installed inventory from the returned session. -/
theorem installed_selection {options paths height s m params lines startup profileBytes raw live recipes deterministic check}
    {boundary : Boundary m params}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (data : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (localConfig : startup.config = .local .modern)
    (chosen : options.authorization.action = some check)
    (nonzero : 0 < opening.admission.last)
    (reports : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
        ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
          Nonempty (SelectorMoneyFrame boundary recipes deterministic (fun tip => tip.path.image.recent ≠ []) check setup replay modern stream installed live z))) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ReturnedSelectorMoney opening lines boundary recipes deterministic
        (fun tip => tip.path.image.recent ≠ []) check returned ∧
      (returned.book.current.active.image.recent ≠ [] ∧ AtActivation returned.book.current.active.image.past) ∧
      ∃ inventory, ImageAccounting boundary returned.book.current.active.image inventory) := by
  exact (selector_worker_local_money opening data services localConfig chosen nonzero reports).weaken
    (fun _ _ delivered => ⟨delivered,delivered.activation,delivered.accounting⟩)

open Zcash.Runtime AcceptanceWorker in
/-- Derive the installed controller, not an accepted command supplied by a caller. -/
theorem installed_acceptance {options startup profileBytes genesis live paths check m lines
    headerCommand deadline limits oldLimit source i s}
    (opening : WorkerOpening options startup profileBytes genesis none live)
    (config : startup.config = .local .modern)
    (data : opening.Prefix m lines paths)
    (action : options.authorization.action = some check)
    (positive : 0 < opening.admission.last)
    (scheduled : opening.admission.deployment.consensus.activations.nu8 = some (opening.admission.last + 1))
    (service : WorkerServices opening paths check m lines headerCommand deadline limits oldLimit source i)
    (initial : live s) :
    At (NU8Acceptance.runWorker options paths id .historical headerCommand deadline limits oldLimit) s
      (fun returned _ => ∃ setup replay,
        opening.Replayed m lines setup replay ∧
        HistoricalReplay m (.actionFull true) setup lines replay ∧
        replay.controller.active.records ≠ [] ∧ setup.providers.execution = some (.local .modern) ∧
        InstalledActivation m replay.controller.active.state source i returned) := by
  refine (runWorker_activation opening data action positive scheduled service initial).weaken ?_
  rintro _ _ ⟨setup,replay,origin,hist,nonempty,installed⟩
  exact ⟨setup,replay,origin,hist,nonempty,origin.1.1.trans (congrArg some config),installed⟩

/-- At the automatic replay limit, individual and strict-audit edges can
publish the exact monetary snapshot without a probabilistic exclusion.
The retained cut and eligible contenders cannot contain conditional rows. -/
theorem covered_publication_money {m recipes params root paid tip ss line budget s live demand}
    {boundary : Boundary m params} (e : Endpoint) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m recipes root paid ss.book tip) (auto : ss.capacity = none)
    (owner : ss.batch = e.providers.batch) (anchor : replay.controller.active = root)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : ModernReady e.providers)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active))
    (inputs : Resources.RouteCapacity.Vector) (funded : Covers inputs (publicationNeed line ss.book tip demand))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (RankedHistory recipes e.receiptMode
          (HistoricalEdges e (ss.book.current.generation + budget) m live (inputs .attemptSpoolBytes)) e.localSprout)
        (EdgeSupply recipes e (ss.book.current.generation + budget) m True effects.refs (inputs .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (cleanCut : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base → base.image.batchEntries = [])
    (initial : live s) {installed invocation}
    (output : ReportSupply e ss line (ticket ss.book tip) budget true s installed replay invocation inputs)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (eligibleClean : ∀ t ∈ eligible ss.book, t.path.image.batchEntries = []) :
    let v := e.validators (ss.book.current.generation + budget)
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ (result : Result) (publishedAt : World),
        publishM v ss.book (ticket ss.book tip) s = .ok result publishedAt ∧
        next = {ss with book := result.book, saved := none} ∧ result.status = .published ∧
        ReportOrigin e replay ss root ∧ PublicationDispatch m v ss.book tip s demand result publishedAt ∧
        (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ inputs (.work axis)) ∧
        result.book.current.active.image.batchEntries = [] ∧
        SourceSpine m recipes root result.book.current.active ∧
        (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
          PublicationReplay v ss.book (ticket ss.book tip) result current out ∧
          ImageAccounting boundary result.book.current.active.image out.live) ∧
        ∀ other ∈ eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live) := by
  obtain ⟨committed,served⟩ := publish_recorded_money e replay command domain owner anchor (.inl auto) budgetRoom
    funded ready compatible mode effects registered sources
    (fun base cut _ => cleanCut base cut) initial
    output laws current eligibleSpines (.deterministic trivial eligibleClean)
  exact ⟨committed,served.weaken fun _ _ ⟨r,t,ran,next,ok,origin,priced,admin,clean,readback⟩ =>
    ⟨r,t,ran,next,ok,origin,priced,admin,clean trivial,readback⟩⟩

/-- Consume the selected native-Sapling / paired-Sprout services in the
actual served publication. Both the installed book and its money evidence
come from the unique reached return, not from a rerun of the suffix. -/
theorem comparison_publication_money {m recipes params root paid tip ss line budget s live demand}
    {boundary : Boundary m params} (deployment : Endpoint) (key : Zcash.Primitives.Groth16.SelectedSproutKey) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m recipes root paid ss.book tip) (auto : ss.capacity = none)
    (owner : ss.batch = (comparison deployment key).providers.batch) (anchor : replay.controller.active = root)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : ModernReady (comparison deployment key).providers)
    (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode (comparison deployment key).providers (comparison deployment key).action)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects (comparison deployment key).providers live)
    (registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active))
    (inputs : Resources.RouteCapacity.Vector) (funded : Covers inputs (publicationNeed line ss.book tip demand))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary ((comparison deployment key).validators (ss.book.current.generation + budget))
        (RankedHistory recipes (comparison deployment key).receiptMode
          (HistoricalEdges (comparison deployment key) (ss.book.current.generation + budget) m live (inputs .attemptSpoolBytes))
          (comparison deployment key).localSprout)
        (EdgeSupply recipes (comparison deployment key) (ss.book.current.generation + budget) m True effects.refs (inputs .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (cleanCut : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base → base.image.batchEntries = [])
    (initial : live s) {installed invocation}
    (output : ReportSupply (comparison deployment key) ss line (ticket ss.book tip) budget true s installed replay invocation inputs)
    (laws : SelectionLaws boundary ((comparison deployment key).validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (eligibleClean : ∀ t ∈ eligible ss.book, t.path.image.batchEntries = []) :
    let v := (comparison deployment key).validators (ss.book.current.generation + budget)
    At (servedPublication (comparison deployment key) replay installed ss line invocation) s (fun next _ =>
      ∃ (result : Result) (publishedAt : World),
        publishM v ss.book (ticket ss.book tip) s = .ok result publishedAt ∧
        next = {ss with book := result.book, saved := none} ∧ result.status = .published ∧
        ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
          PublicationReplay v ss.book (ticket ss.book tip) result current out) := by
  have reached := (covered_publication_money (boundary := boundary) (comparison deployment key)
    replay command domain auto owner anchor budgetRoom ready rfl mode effects registered
    inputs funded sources cleanCut initial output laws current eligibleSpines eligibleClean).2
  exact reached.weaken fun _ _ ⟨r,t,ran,next,ok,_,_,_,_,_,⟨out,replay,_⟩,_⟩ => ⟨r,t,ran,next,ok,out,replay⟩

open Zcash.Runtime Zcash.Runtime.NU8BatchPublication Zcash.Runtime.NU8MonetaryPublication
open Zcash.Experimental.NU8.Selection.LiveBook (PublishCall)

/-- The selected joint-local conditional deployment: primitive and quota
services start at the actual owner cut, not an empty speculative journal.
The bad event is excluded on the returned and eligible observations. -/
theorem conditional_publication_money {m recipes params root tip ss line budget s live demand}
    {d : NU8BatchPublication.Deployment} {check : NU8Acceptance.ActionCheck} {origin before log}
    {journal : OwnedSession cap} {path : journal.Coordinates}
    {boundary : Boundary m params} (e : Endpoint) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m recipes root d.Paid ss.book tip) (auto : ss.capacity = none)
    (owner : ss.batch = e.providers.batch) (anchor : replay.controller.active = root)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : ModernReady e.providers)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active))
    (inputs : Resources.RouteCapacity.Vector) (funded : Covers inputs (publicationNeed line ss.book tip demand))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (RankedHistory recipes e.receiptMode
          (HistoricalEdges e (ss.book.current.generation + budget) m live (inputs .attemptSpoolBytes)) e.localSprout)
        (EdgeSupply recipes e (ss.book.current.generation + budget) m False effects.refs (inputs .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (initial : live s) {installed invocation}
    (output : ReportSupply e ss line (ticket ss.book tip) budget true s installed replay invocation inputs)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (safe : ∀ result t, publishM (e.validators (ss.book.current.generation + budget))
      ss.book (ticket ss.book tip) s = .ok result t →
        ¬ TranscriptBad ((LiveBook.entries ss.book result).map OwnedEntry.observation))
    (providers : e.providers = d.providers) (chosen : e.action = some check)
    (prior : RewindPaid d ss.book.current.active)
    (eligiblePaid : ∀ tip ∈ eligible ss.book, RewindPaid d tip.path)
    (priorDebits : ∃ spent, before spent ∧ (d.lock.state origin).Charges (d.lock.state s) spent)
    (closed : Closed d path)
    (frame : RecordedTraceFrame d (e.invocation log budget) (some check) e.attempts ss.book (ticket ss.book tip) s)
    (retirement : ∀ t call a w (hit : PublishCall
      (recordedSelector d (e.invocation log budget) (some check) e.attempts ss.book) ss.book (ticket ss.book tip)
      s t call a w), ActionCallRetirement d (e.invocation log budget) check e.attempts ss.book call a w hit.returns)
    (remaining : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book
      (ticket ss.book tip) s = .ok result t → OwnerContinues d t d.last) :
    let v := e.validators (ss.book.current.generation + budget)
    ServedSelection e replay installed ss line invocation (ticket ss.book tip) budget s (fun result t =>
      ReportOrigin e replay ss root ∧
      PublicationDispatch m v ss.book tip s demand result t ∧
      RewindPaid d result.book.current.active ∧
      (∀ entry ∈ LiveBook.entries ss.book result, d.Paid entry) ∧
      ¬ TranscriptBad ((LiveBook.entries ss.book result).map OwnedEntry.observation) ∧
      CumulativeDebits d (e.invocation log budget) (some check) e.attempts ss.book (ticket ss.book tip)
        origin s t path before ∧
      ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay v ss.book (ticket ss.book tip) result current out) := by
  have run := (publish_recorded_money e replay command domain owner anchor (.inl auto) budgetRoom
    funded ready compatible mode effects registered sources (fun _ _ impossible => False.elim impossible)
    initial output laws current eligibleSpines (.conditional safe)).2
  have charged := served_action_charges (e := e) (key := ticket ss.book tip) (budget := budget)
    run providers chosen prior eligiblePaid priorDebits closed frame retirement remaining
  apply At.weaken charged
  intro next report
  rintro ⟨result,t,ran,installed,published,⟨aligned,priced,_,_,_,⟨out,money,_⟩,_⟩,retained,paid,debits⟩
  exact ⟨result,t,ran,installed,published,aligned,priced,retained,paid,safe result t ran,debits,out,money⟩

/-- Strict SpendAuth audit from the funded source publication. No
conditional rows survive on the incumbent cut, winner or eligible
contenders. A successful audited call still has a paid owner history. -/
theorem audit_publication_money {m recipes params root tip ss line budget s live demand}
    {d : NU8BatchPublication.Deployment} {check : NU8Acceptance.ActionCheck} {origin before log}
    {journal : OwnedSession cap} {path : journal.Coordinates}
    {boundary : Boundary m params} (e : Endpoint) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m recipes root d.Paid ss.book tip) (auto : ss.capacity = none)
    (owner : ss.batch = e.providers.batch) (anchor : replay.controller.active = root)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : ModernReady e.providers)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active))
    (inputs : Resources.RouteCapacity.Vector) (funded : Covers inputs (publicationNeed line ss.book tip demand))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (RankedHistory recipes e.receiptMode
          (HistoricalEdges e (ss.book.current.generation + budget) m live (inputs .attemptSpoolBytes)) e.localSprout)
        (EdgeSupply recipes e (ss.book.current.generation + budget) m True effects.refs (inputs .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (cleanCut : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base → base.image.batchEntries = [])
    (initial : live s) {installed invocation}
    (output : ReportSupply e ss line (ticket ss.book tip) budget true s installed replay invocation inputs)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (eligibleClean : ∀ t ∈ eligible ss.book, t.path.image.batchEntries = [])
    (providers : e.providers = d.providers) (chosen : e.action = some check)
    (prior : RewindPaid d ss.book.current.active)
    (eligiblePaid : ∀ tip ∈ eligible ss.book, RewindPaid d tip.path)
    (priorDebits : ∃ spent, before spent ∧ (d.lock.state origin).Charges (d.lock.state s) spent)
    (closed : Closed d path)
    (frame : RecordedTraceFrame d (e.invocation log budget) (some check) e.attempts ss.book (ticket ss.book tip) s)
    (retirement : ∀ t call a w (hit : PublishCall
      (recordedSelector d (e.invocation log budget) (some check) e.attempts ss.book) ss.book (ticket ss.book tip) s t call a w),
      ActionCallRetirement d (e.invocation log budget) check e.attempts ss.book call a w hit.returns)
    (remaining : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book
      (ticket ss.book tip) s = .ok result t → OwnerContinues d t d.last) :
    let v := e.validators (ss.book.current.generation + budget)
    ServedSelection e replay installed ss line invocation (ticket ss.book tip) budget s (fun result t =>
      ReportOrigin e replay ss root ∧ PublicationDispatch m v ss.book tip s demand result t ∧
      RewindPaid d result.book.current.active ∧
      CumulativeDebits d (e.invocation log budget) (some check) e.attempts ss.book (ticket ss.book tip)
        origin s t path before ∧
      (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay v ss.book (ticket ss.book tip) result current out ∧
        ImageAccounting boundary result.book.current.active.image out.live) ∧
      LiveBook.entries ss.book result = []) := by
  have run := (covered_publication_money e replay command domain auto owner anchor budgetRoom ready compatible mode
    effects registered inputs funded sources cleanCut initial output laws current eligibleSpines eligibleClean).2
  have charged := served_action_charges (e := e) (key := ticket ss.book tip) (budget := budget)
    run providers chosen prior eligiblePaid priorDebits closed frame retirement remaining
  apply At.weaken charged
  intro next report
  rintro ⟨result,t,ran,installed,published,⟨aligned,priced,_,clean,_,money,_⟩,retained,_,debits⟩
  have noRows : LiveBook.entries ss.book result = [] := by
    rw [LiveBook.entries,clean,List.nil_append,List.flatMap_eq_nil_iff.mpr eligibleClean]
  exact ⟨result,t,ran,installed,published,aligned,priced,retained,debits,money,noRows⟩

/-- A stopped private suffix and the actual fresh served command use one
closed owner. Reusing the stale ticket does not visit the worker; fresh
accepted reservations strictly follow the failed ones. -/
theorem conditional_retry {d : NU8BatchPublication.Deployment} {e : Endpoint} {ss : NU8Selection.Session}
    {old failedRows before start failed priorEnd line invocation budget s
    check log failedKey winner post replay installed} {journal : OwnedSession cap} {path : journal.Coordinates}
    (closed : Closed d path) (providers : e.providers = d.providers) (chosen : e.action = some check)
    (planBefore : plan before = .ok failedKey)
    (attempt : publishM (recordedSelector d old (some check) failedRows before) before failedKey start =
      .ok failed priorEnd) (blocked : failed.status = .blocked)
    (speculative : RecordedTraceFrame d old (some check) failedRows before failedKey start)
    (gap : OwnerContinues d priorEnd s) (same : ss.book = failed.book)
    (fresh : RecordedTraceFrame d (e.invocation log budget) (some check) e.attempts ss.book winner s)
    (served : ServedSelection e replay installed ss line invocation winner budget s post)
    (remaining : ∀ result t, publishM (e.validators (ss.book.current.generation + budget))
      ss.book winner s = .ok result t → OwnerContinues d t d.last) :
    let i := e.invocation log budget
    let v := recordedSelector d i (some check) e.attempts ss.book
    ServedSelection e replay installed ss line invocation winner budget s (fun r t =>
      post r t ∧ failed.book.current.active = before.current.active ∧
      publishM v ss.book failedKey priorEnd = .ok ⟨ss.book,.stale,0⟩ priorEnd ∧
      recordedPublishVisits d i (some check) e.attempts ss.book failedKey priorEnd = [] ∧
      ∃ lost won,
        RecordedVisitCharges d old (some check) failedRows before
          (recordedPublishVisits d old (some check) failedRows before failedKey start) lost ∧
        RecordedVisitCharges d i (some check) e.attempts ss.book
          (recordedPublishVisits d i (some check) e.attempts ss.book winner s) won ∧
        (d.lock.state start).Charges (d.lock.state t) (lost ++ won) ∧
        (∀ a ∈ lost, ∀ b ∈ won, a.ticket.sequence < b.ticket.sequence) ∧
        ∀ c ∈ lost ++ won, ∃ entry : OwnedEntry, path.entries[c.ticket.sequence]? = some entry ∧
          entry.request = c.request) := by
  have actual : e.validators (ss.book.current.generation + budget) =
      recordedSelector d (e.invocation log budget) (some check) e.attempts ss.book :=
    endpoint_recorded_selector providers chosen
  have failedStatus : failed.status ≠ .published := by rw [blocked]; decide
  apply At.weaken served
  intro next report
  rintro ⟨out,t,run,written,accepted,kept⟩
  refine ⟨out,t,run,written,accepted,kept,?_⟩
  have rest := remaining out t run
  rw [actual] at run
  rw [same] at run fresh ⊢
  exact recorded_retry_charges closed planBefore attempt failedStatus speculative gap run fresh rest

#print axioms Zcash.Runtime.NU8HistoricalCapture.Model.noSpend
#print axioms Zcash.Runtime.NU8HistoricalCapture.Model.signingReplay
#print axioms HistoricalAuthorizeTurns.native
#print axioms Zcash.Runtime.NU8HistoricalCapture.ReceiptInventory.profileChecked
#print axioms Zcash.Runtime.NU8HistoricalCapture.ReceiptInventory.replay
#print axioms HistoricalFinish.HistorySource.plans
#print axioms HistoricalFinish.HistorySource.epochStep
#print axioms HistoricalFinish.SaplingSource.complete
#print axioms HistoricalFinish.NoteSource.complete
#print axioms Zcash.Validation.Historical.SourceCompletionRules.checked
#print axioms HistoricalFinish.Inputs.selected
#print axioms historical_attempt_prepared_complete
#print axioms pooled_old_input
#print axioms historical_then_activation
#print axioms historical_delivery
#print axioms replayTo_historical_complete
#print axioms publish_empty_replacement
#print axioms publish_activation_replacement
#print axioms HistoricalPrepare.Inputs.prepare
#print axioms SpendableParent.vmSource
#print axioms HistoricalPrefixFile.ofSpendable
#print axioms HistoricalPrefixReached.determined
#print axioms historical_local_attempt_complete
#print axioms raw_local_root
#print axioms local_worker_startup
#print axioms SelectorFrames.lastPublication
#print axioms replayPrepared_raw_complete
#print axioms serveLine_publication
#print axioms selector_serve_complete
#print axioms selector_worker_local_complete
#print axioms first_raw_startup
#print axioms installed_selection
#print axioms installed_acceptance
#print axioms Zcash.Runtime.NU8Capacity.BatchCollectorSupply.localRealize
#print axioms Zcash.Runtime.NU8LocalBatch.group_residual_refused
#print axioms Zcash.Runtime.NU8LocalBatch.funded_single_positive
#print axioms Zcash.Runtime.NU8LocalBatch.funded_single_invalid_proof
#print axioms Zcash.Runtime.NU8LocalBatch.counterfactual
#print axioms historicalEdgeNeed_covers
#print axioms two_line_startup
#print axioms no_substituted_coin
#print axioms fresh_v7_recipe
#print axioms omitted_startup_publication
#print axioms local_tip_activation
#print axioms resolved_failure
#print axioms stopped_dispatch
#print axioms PublicationDispatch.budget
#print axioms ReplayTariff.historical_failure
#print axioms ReplayTariff.historical_then_activation
#print axioms Recipe.frontier_separates
#print axioms SourceStep.determined
#print axioms comparison_authorize
#print axioms comparison_digests
#print axioms comparison_publication_money
#print axioms covered_publication_money
#print axioms conditional_publication_money
#print axioms audit_publication_money
#print axioms RecordedPrefix.accounted
#print axioms RecordedPrefix.sound
#print axioms RecordedPrefix.spool_then_checked
#print axioms conditional_retry

end NU8CapacityConsumer

namespace Zcash.Downstream.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime NU8Capacity.Transport

/-- Even a literal zero native-item budget and one-byte wire ceilings do
not suppress an all-local nonempty authorization schedule. Batch rows are
still priced as typed records, not as provider replies. -/
theorem tiny_batch_no_send {plan : Parallel.Plan} {job : MixedShielded.Job}
    (present : job ∈ plan.shielded)
    (selected : ∀ j ∈ plan.shielded, localSlot true true j = true)
    (row : Batch.Reply plan) :
    let limits : NU8MixedShieldedWire.Limits := { itemBound := 0, requestBytes := 1, outputBytes := 1 }
    let extent := batchMixedExtent plan true true [row]
    ¬ MixedItems plan.mixed plan.shielded limits.itemBound ∧
      (∃ requests, plan.shielded.zipIdx.mapM (NU8BatchWire.requestLocalAction plan limits true) = .ok requests ∧
        requests.map NU8BatchWire.Request.emit = List.replicate plan.shielded.length none ∧
        NU8ParallelWire.admitFrom limits.requestBytes NU8BatchWire.Request.packet requests = true) ∧
      extent.requests.bytes = 0 ∧ extent.replies.bytes = 0 ∧ extent.records.entries = 1 := by
  let limits : NU8MixedShieldedWire.Limits := { itemBound := 0, requestBytes := 1, outputBytes := 1 }
  obtain ⟨requests,built,absent,admitted,request0,reply0,_,records⟩ :=
    batch_no_send (limits := limits) (rows := [row]) selected
  refine ⟨?_,⟨requests,built,absent,admitted⟩,congrArg Extent.bytes request0,congrArg Extent.bytes reply0,records⟩
  intro native
  exact Nat.not_lt_zero _ (native job present).choose_spec.2

/-- Individual and pooled local authorization share the same no-send
schedule and reserve no native wave entries even at a literal zero item cap. -/
theorem tiny_parallel_no_send {plan : MixedShielded.Plan} {job : MixedShielded.Job} (session : Nat)
    (present : job ∈ MixedShielded.jobs plan)
    (selected : ∀ j ∈ MixedShielded.jobs plan, localSlot true true j = true)
    (row : MixedShielded.Evidence) :
    let limits : NU8MixedShieldedWire.Limits := { itemBound := 0, requestBytes := 1, outputBytes := 1 }
    let mode := SelectedMixed.selectedLocal true true
    let extent := selectedMixedExtent mode session plan [row]
    ¬ MixedItems plan (MixedShielded.jobs plan) limits.itemBound ∧
      MixedAdmission limits extent (List.replicate (MixedShielded.jobs plan).length none) ∧
      selectedParallelRetention extent = zero ∧ extent.records.bytes = evidenceRecordBytes row := by
  let limits : NU8MixedShieldedWire.Limits := { itemBound := 0, requestBytes := 1, outputBytes := 1 }
  obtain ⟨_,admitted,_,_,spill,records⟩ := local_no_send (session := session) (limits := limits) (rows := [row]) selected
  refine ⟨?_,admitted,spill,by simpa [Extent.ofSizes] using congrArg Extent.bytes records⟩
  intro native
  exact Nat.not_lt_zero _ (native job present).choose_spec.2

end Zcash.Downstream.NU8Capacity
