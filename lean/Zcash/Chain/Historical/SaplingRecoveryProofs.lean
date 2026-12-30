module

public import Zcash.Validation.Historical.SaplingOwnership
public import Zcash.Validation.Historical.SaplingRecoveryProofs
public import Zcash.Chain.Historical.IronwoodRecoveryProofs
public import Zcash.Chain.Historical.BranchProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingRecovery

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Upgrades.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open MixedBlockValidation (Accepted ReceiptMode finish finishM planNotes publishState)
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
  {p : Recovery.Primitives} {v : TxView} {r : Receipt}

/-- The receipt's rank counts only dispatched jobs before its original slot. -/
def dispatchedOrdinal (mode : ReceiptMode) (prepared : Prepared) (i : Nat) : Nat :=
  match mode with
  | .actionFull localSapling => ((prepared.jobs.take i).filter fun job =>
      (!localSapling || job.kind != .sapling) && !MixedBlockValidation.coveredActionJob prepared.era job).length
  | _ =>
    if mode.localSapling then ((prepared.jobs.take i).filter fun j => j.kind != .sapling).length
    else i

/-- Distinguish the prepared slot from the selected job and receipt slot. -/
def ReceiptPosition (mode : ReceiptMode) (result : Accepted) (r : Receipt) (i j : Nat) : Prop :=
  result.prepared.jobs[i]? = some r.job ∧ (mode.jobs result.checked.scope)[j]? = some r.job ∧
    result.receipts[j]? = some r ∧ SourceReceiptShape result.prepared r.job r ∧
    j = dispatchedOrdinal mode result.prepared i ∧
    ∀ k : Nat, result.prepared.jobs[k]? = some r.job → k = i

/-- The SDK comparison and funding witness are on the *same* completion.
The authorization occurrence supplies wire ownership, not recovery truth. -/
structure AcceptedBundle (p : Recovery.Primitives) (raw : ByteArray) (result : Accepted)
    (v : TxView) (r : Receipt) (mode : ReceiptMode := .native) : Prop where
  original : result.commitments.projection.view.transactions.head? = some v.supported
  bytes : v.bytes = raw
  owner : ∃ source : SaplingAuthorization.Occurrence,
    source.Original result.prepared result.commitments.projection raw ∧ source.transaction = v ∧
    source.job.txIndex = 0 ∧ source.transaction.span.Within result.commitments.projection.view.span
  enabled : result.prepared.effective.sapling.coinbaseNotes = true
  modern : result.prepared.effective.sapling.plaintextVersion = 2
  branch : v.branch = branchId result.prepared.era
  schedule : jobs result.prepared = [r.job]
  receipts : responses result.receipts = [r]
  position : ∃ i j, ReceiptPosition mode result r i j
  bound : r.job = expected result.prepared
  success : r.ok = true
  completion : r.recoveredOutputs = result.completion.recovered
  inventory : Inventory p v result.prepared.block.rawSha256 r.saplingRecovery result.completion.recovered
  replayed : Replayed p v result.prepared.block.rawSha256 0 (componentOf v).outputs
    r.saplingRecovery result.completion.recovered
  monetary : ∀ o ∈ result.completion.recovered, SourceRecoveredOutput result.prepared.before.profile.consensus
    (result.prepared.before.height + 1) o
  funding : ∃ tx, result.prepared.block.transactions.head? = some tx ∧ SourceCoinbaseShape tx ∧
    SourceFundingSatisfied result.prepared.before.profile.consensus (result.prepared.before.height + 1)
      result.prepared.totalSubsidy tx result.completion.recovered

structure Installed (p : Recovery.Primitives) (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (receivedAt : Nat) (result : Accepted) : Prop where
  source : SourceMixedPoolComposition sha hash before raw receivedAt result
  ledger : SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after
  legacy : selected result.commitments.projection = none → ∀ r ∈ result.receipts, r.saplingRecovery = []
  empty : ∀ {v}, result.commitments.projection.view.transactions.head? = some (TxView.supported v) →
    (componentOf v).outputs = [] → jobs result.prepared = [] ∧ responses result.receipts = [] ∧
      result.completion.recovered = []
  bundle : ∀ {v}, result.commitments.projection.view.transactions.head? = some (TxView.supported v) →
    (componentOf v).outputs ≠ [] → ∃ r, AcceptedBundle p raw result v r

private theorem getElem?_filter_rank {α : Type} {xs : List α} {keep : α → Bool} {i : Nat} {a : α}
    (found : xs[i]? = some a) (kept : keep a = true) :
    (xs.filter keep)[((xs.take i).filter keep).length]? = some a := by
  induction xs generalizing i with
  | nil => simp at found
  | cons x xs ih =>
    cases i with
    | zero =>
      have same : x = a := Option.some.inj found
      subst x
      simp [kept]
    | succ i =>
      have tail := ih (i := i) (by simpa using found)
      cases h : keep x <;> simpa [List.take_succ_cons, h] using tail

private theorem shape_at {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    (shapes : ExactNativeReceiptShapes prepared jobs receipts) {job : Job} {i : Nat}
    (atJob : jobs[i]? = some job) :
    ∃ r, receipts[i]? = some r ∧ SourceReceiptShape prepared job r := by
  induction jobs generalizing receipts i with
  | nil => simp at atJob
  | cons first jobs ih =>
    cases receipts with
    | nil => exact shapes.elim
    | cons r rs =>
      obtain ⟨head, tail⟩ := shapes
      cases i with
      | zero => cases Option.some.inj atJob; exact ⟨r, rfl, head⟩
      | succ i => exact ih tail (by simpa using atJob)

/-- Receipt position follows from the actual selected fold and the singleton
schedule, not a provider-supplied lookup. -/
theorem position {mode : ReceiptMode}
    (shapes : ExactNativeReceiptShapes result.prepared (mode.jobs result.checked.scope) result.receipts)
    (scheduled : jobs result.prepared = [r.job]) (replies : responses result.receipts = [r]) :
    ∃ i j, ReceiptPosition mode result r i j := by
  have mem : r.job ∈ jobs result.prepared := by rw [scheduled]; simp
  obtain ⟨inPlan, recovery⟩ := List.mem_filter.mp mem
  obtain ⟨i, atJob⟩ := List.getElem?_of_mem inPlan
  let j := dispatchedOrdinal mode result.prepared i
  have kind : r.job.kind = .coinbaseRecovery := by
    cases h : r.job.kind <;> first | rfl | rw [h] at recovery; contradiction
  have notSapling : (r.job.kind != .sapling) = true := by rw [kind]; rfl
  have atSelected : (mode.jobs result.checked.scope)[j]? = some r.job := by
    cases mode with
    | native => exact atJob
    | localOnly => exact getElem?_filter_rank atJob notSapling
    | actionFull localSapling =>
      rw [MixedBlockValidation.ReceiptMode.jobs_actionFull]
      have notAction : MixedBlockValidation.coveredActionJob result.prepared.era r.job = false := by
        rw [MixedBlockValidation.coveredActionJob, kind]
      have kept : ((!localSapling || r.job.kind != .sapling) &&
          !MixedBlockValidation.coveredActionJob result.prepared.era r.job) = true := by
        simp only [notSapling, notAction, Bool.or_true, Bool.not_false, Bool.and_true]
      exact getElem?_filter_rank atJob kept
    | actionLocal localSapling =>
      rw [MixedBlockValidation.ReceiptMode.jobs_actionLocal]
      have atBase : (if localSapling then MixedBlockValidation.residualJobs result.checked.scope
          else result.prepared.jobs)[j]? = some r.job := by
        cases localSapling
        · exact atJob
        · exact getElem?_filter_rank atJob notSapling
      change (if result.prepared.era.hasIronwood then
        (if localSapling then MixedBlockValidation.residualJobs result.checked.scope else result.prepared.jobs).map
          (MixedBlockValidation.residualActionJob result.prepared.era)
        else (if localSapling then MixedBlockValidation.residualJobs result.checked.scope else result.prepared.jobs))[j]?
          = some r.job
      by_cases active : result.prepared.era.hasIronwood = true
      · rw [ite_eq_left active, List.getElem?_map, atBase]
        simp [MixedBlockValidation.residualActionJob, kind, active]
      · rwa [ite_eq_right active]
  obtain ⟨reply, atReply, shape⟩ := shape_at shapes atSelected
  have found : reply ∈ responses result.receipts :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? atReply, by rw [shape.1.1]; exact recovery⟩
  rw [replies] at found
  have same : reply = r := by simpa using found
  subst reply
  exact ⟨i, j, atJob, atSelected, atReply, shape, rfl, fun _ other =>
    IronwoodRecoveryOwnership.singleton_filter_unique scheduled other atJob⟩

/-- The two constructors of `MixedStepObservation` are actual pure and staged
success. Neither this history nor its ledger projection assumes native job meanings. -/
theorem accepted (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (truth : Truthful p result.receipts) : Installed p sha hash before raw receivedAt result := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have checked := MixedBlockValidation.finish_sapling_recovery finished
  refine ⟨composition, ledger, fun old => (legacy old).mp checked,
    fun {_} head empty => absent checked (selected_iff.mpr head) empty, ?_⟩
  intro v head nonempty
  obtain ⟨enabled, version, branch, reply, scheduled, replies, bound, success, outputs, inventory, replayed⟩ :=
    present truth checked (selected_iff.mpr head) nonempty
  obtain ⟨tx, source, first, shape, original, same, index, within⟩ :=
    SaplingAuthorization.owner_from_outputs composition head nonempty
  obtain ⟨_, _, _, _, _, _, money, ⟨cb, cbHead, funding⟩, _⟩ := composition.original.2.2.2.2
  have sameTx : cb = tx := Option.some.inj (cbHead.symm.trans first)
  subst cb
  exact ⟨reply, head, same ▸ original.bytes, ⟨source, original, same, index, within⟩,
    enabled, version, branch, scheduled, replies, position composition.accepted.exactReceiptShapes scheduled replies,
    bound, success, outputs, inventory, replayed, money, tx, first, shape, funding⟩

/-- Original fixed extents, same-index SDK plaintext, deterministic replay,
unsigned projection and completion's separate monetary bound. -/
theorem AcceptedBundle.outputAt {mode} (bundle : AcceptedBundle p raw result v r mode)
    {i : Nat} {a : WireV5.Output.View} (found : (componentOf v).outputs[i]? = some a) :
    (∃ first last, WireV5.Output.ViewWireSpec first a last ∧ first.bytes = raw ∧
      last.position = first.position + WireV5.Output.wireBytes ∧
      a.encCiphertextSpan.start = first.position + 96 ∧ a.encCiphertextSpan.stop = first.position + 676 ∧
      a.outCiphertextSpan.start = first.position + 676 ∧ a.outCiphertextSpan.stop = last.position ∧
      (a.materialize raw).WellFormed) ∧
    ∃ t o n, r.saplingRecovery[i]? = some t ∧ r.recoveredOutputs[i]? = some o ∧
      result.completion.recovered[i]? = some o ∧ Entry p v result.prepared.block.rawSha256 i a t o n ∧
      Recovery.check (a.materialize raw) t.calls = .ok n ∧
      SourceMoney result.prepared.before.profile.consensus o.value := by
  obtain ⟨source, original, same, _⟩ := bundle.owner
  obtain ⟨_, first, last, _, _, _, wire, _, bytes, _⟩ := SaplingAuthorization.Occurrence.output_at original
    (by rw [SaplingAuthorization.Occurrence.component, same]; exact found : source.component.outputs[i]? = some a)
  obtain ⟨enc, encStop, out, outStop⟩ := wire.fixedOffsets
  obtain ⟨t, o, n, trace, output, entry, run⟩ := bundle.replayed found
  rw [bundle.bytes] at run
  exact ⟨⟨first, last, wire, bytes, wire.consumes.position_eq, enc, encStop, out, outStop,
    by simpa only [bytes] using wire.materialize_wellFormed⟩, t, o, n, trace,
    by rw [bundle.completion]; exact output, output, by simpa only [Nat.zero_add] using entry,
    run, (bundle.monetary o (List.mem_of_getElem? output)).1⟩

private theorem consume_at {xs : List RecoveredOutput} {initial final} {i : Nat} {o : RecoveredOutput}
    (flow : SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch xs initial final)
    (found : xs[i]? = some o) :
    ∃ prior next, SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (xs.take i) initial prior ∧
      SourceConsumeCoinbaseOutput (SourceShieldedCoinbaseOutputMatch o) prior next ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (xs.drop (i+1)) next final := by
  induction xs generalizing initial i with
  | nil => simp at found
  | cons x xs ih =>
    obtain ⟨mid, step, rest⟩ := flow
    cases i with
    | zero =>
      have same : x = o := Option.some.inj found
      subst x
      exact ⟨initial, mid, rfl, step, rest⟩
    | succ i =>
      obtain ⟨prior, next, left, atI, right⟩ := ih rest (i := i) found
      exact ⟨prior, next, ⟨mid, step, left⟩, atI, right⟩

/-- Each occurrence gets one turn, even when two obligations are identical.
A surplus output may leave the obligations unchanged. No equation between
plaintext sums and the public balance is assumed. -/
theorem AcceptedBundle.fundingAt {mode} (bundle : AcceptedBundle p raw result v r mode)
    {i : Nat} {a : WireV5.Output.View} (found : (componentOf v).outputs[i]? = some a) :
    ∃ n tx prior next remaining,
      Recovery.Related p (a.materialize raw) n ∧ result.completion.recovered[i]? = some (n.project i) ∧
      result.prepared.block.transactions.head? = some tx ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (result.completion.recovered.take i)
        (sourceActiveCoinbaseOutputObligations result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy) prior ∧
      SourceConsumeCoinbaseOutput (SourceShieldedCoinbaseOutputMatch (n.project i)) prior next ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (result.completion.recovered.drop (i+1)) next remaining ∧
      SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch tx.outputs remaining [] := by
  obtain ⟨_, _, o, n, _, _, output, entry, _⟩ := bundle.outputAt found
  obtain ⟨tx, head, _, remaining, _, shielded, transparent, rfl⟩ := bundle.funding
  rw [entry.projected] at output
  obtain ⟨prior, next, left, step, right⟩ := consume_at shielded output
  exact ⟨n, tx, prior, next, remaining, by simpa only [bundle.bytes] using entry.recovered,
    output, head, left, step, right, transparent⟩

/-- Only the modern original head's zero-OVK job is replaced. In particular
V4 still needs the old operation, and no authorization job is exempted. -/
def Remaining (native : HistoricalPrimitives) (raw : ByteArray) (result : Accepted) : Prop :=
  ∀ job receipt, (job, receipt) ∈ result.prepared.jobs.zip result.receipts →
    (job.kind = .coinbaseRecovery → selected result.commitments.projection = none) →
    SourceNativeJob native (nextNativeContext raw result.prepared.before result.prepared.block result.prepared.era)
      job receipt

theorem remaining_replace {native : HistoricalPrimitives} (modern : selected result.commitments.projection = some v)
    (other : NativeBlockContext → Nat → Option (List RecoveredOutput)) :
    Remaining { native with coinbaseRecovery := other } raw result ↔ Remaining native raw result := by
  constructor <;> intro old job receipt paired required <;>
    have meaning := old job receipt paired required <;>
    cases kind : job.kind <;> first
    | exact False.elim (by have := required kind; simp [modern] at this)
    | simpa only [SourceNativeJob, kind, SourceHeaderPrimitive, SourceOrchardVerification,
        SourceIronwoodVerification, SourceOrchardSignatures, SourceIronwoodSignatures] using meaning

/-- This stronger native consumer is separate from `accepted`: the only
non-opaque alternative has the actual bound receipt and its full inventory. -/
theorem Installed.nativeAt (installed : Installed p sha hash before raw receivedAt result)
    {native : HistoricalPrimitives} (other : Remaining native raw result) {job : Job}
    (paired : (job, r) ∈ result.prepared.jobs.zip result.receipts) :
    SourceNativeJob native (nextNativeContext raw result.prepared.before result.prepared.block result.prepared.era) job r ∨
    (job.kind = .coinbaseRecovery ∧ job = r.job ∧ ∃ v, AcceptedBundle p raw result v r) := by
  by_cases kind : job.kind = .coinbaseRecovery
  · cases active : selected result.commitments.projection with
    | none => exact Or.inl (other job r paired (fun _ => active))
    | some view =>
      have mem : job ∈ jobs result.prepared :=
        List.mem_filter.mpr ⟨(List.of_mem_zip paired).1, by rw [kind]; rfl⟩
      have head := selected_iff.mp active
      by_cases empty : (componentOf view).outputs = []
      · rw [(installed.empty head empty).1] at mem; contradiction
      obtain ⟨reply, bundle⟩ := installed.bundle head empty
      rw [bundle.schedule] at mem
      have same : job = reply.job := by simpa using mem
      obtain ⟨i, k, atJob, _, atReply, _, rank, unique⟩ := bundle.position
      change k = i at rank
      subst k
      obtain ⟨j, found⟩ := List.getElem?_of_mem paired
      obtain ⟨hj, hr⟩ := List.getElem?_zip_eq_some.mp found
      have eq := unique j (hj.trans (congrArg some same))
      subst j
      have eqR := Option.some.inj (hr.symm.trans atReply)
      subst reply
      exact Or.inr ⟨kind, same, view, bundle⟩
  · exact Or.inl (other job r paired (fun h => False.elim (kind h)))

theorem disagreement {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {native : Completion} (read : CheckedHistory.readCompletion scope.prepared receipts = .ok native)
    (diff : check scope.commitments.projection scope.prepared receipts native.recovered ≠ .ok ()) :
    ∃ e, planNotes scope receipts = .error e := by
  cases h : planNotes scope receipts with
  | error e => exact ⟨e, rfl⟩
  | ok notes =>
    obtain ⟨_, _, folded, _, _, matched⟩ := MixedBlockValidation.planNotes_success h
    cases Except.ok.inj (read.symm.trans folded)
    exact (diff matched).elim

/-- Publication is unchanged even with arbitrary later exchanges. Thus a
subsequent attempt sees exactly the original retained parent. -/
theorem refusal_retains {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {native : Completion} (read : CheckedHistory.readCompletion scope.prepared receipts = .ok native)
    (diff : check scope.commitments.projection scope.prepared receipts native.recovered ≠ .ok ())
    (prior : State) (blake : Blake2b256.Interpretation) (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : NoteTree.Pedersen) (exchange : List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply)
    (history : Zcash.Commitments.History.HashCall → Blake2b256.Batch.Request →
      Except HistoryStaged.Error (List Blake2b256.Batch.Reply))
    (trees : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)) (job noteJob : Nat) :
    publishState prior (finish blake sinsemilla pedersen scope receipts) = prior ∧
    publishState prior (finishM (m := Id) exchange history trees sapling job noteJob scope receipts) = prior := by
  obtain ⟨_, failed⟩ := disagreement read diff
  exact IronwoodRecovery.refusal_retains failed prior blake sinsemilla pedersen exchange history trees sapling job noteJob

end Zcash.Validation.Historical.SaplingRecovery

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingRecovery

/-- Every retained edge, not just the tip, still carries its exact source and
completion. Cutting and switching only select or append such records. -/
theorem BranchHistory.saplingRecovery {sha hash sinsemilla pedersen path} {p : Zcash.Pools.Sapling.Recovery.Primitives}
    (history : BranchHistory sha hash sinsemilla pedersen path) {edge : Edge} (member : edge ∈ path.records)
    (truth : SaplingRecovery.Truthful p edge.result.receipts) :
    Installed p sha hash edge.before edge.source.raw edge.source.receivedAt edge.result := by
  induction history with
  | genesis => simp at member
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact accepted prior.mixed observed.sapling.observation truth
    · exact ih earlier

theorem switch_saplingRecovery {interp : Interpreters} {checker : Checker Id} (sound : Refines interp checker)
    {c : Controller} {keys blocks} (history : Certified interp c.active)
    (success : (switchM checker c keys blocks).failure = none)
    {edge : Edge} (retained : edge ∈ (switchM checker c keys blocks).published.active.records)
    {p : Zcash.Pools.Sapling.Recovery.Primitives} (truth : SaplingRecovery.Truthful p edge.result.receipts) :
    Installed p interp.sha interp.blake edge.before edge.source.raw edge.source.receivedAt edge.result :=
  (switch_success sound history success).1.saplingRecovery retained truth

/-- A failed replacement retires its generation, not its retained parent.
The next accepted check is published at that parent with its own recovery
inventory, not with a scope borrowed from the failed replacement. -/
theorem retry_saplingRecovery {interp : Interpreters} {checker : Checker Id} (sound : Refines interp checker)
    {c : Controller} {keys blocks x} (history : Certified interp c.active)
    (failed : (switchM checker c keys blocks).failure ≠ none)
    {ok : Checked (switchM checker c keys blocks).published x}
    (healthy : checker (switchM checker c keys blocks).published x = .ok ok)
    {p : Zcash.Pools.Sapling.Recovery.Primitives} (truth : SaplingRecovery.Truthful p ok.result.receipts) :
    (switchM checker c keys blocks).published.active = c.active ∧
    switchM checker (switchM checker c keys blocks).published [] [x] = ⟨install ok, none, 1⟩ ∧
    Installed p interp.sha interp.blake c.active.state x.source.raw x.source.receivedAt ok.result := by
  obtain ⟨retained, published⟩ := healthy_after_failure failed healthy
  have prior : Certified interp (switchM checker c keys blocks).published.active := retained.symm ▸ history
  have seen := (sound _ _ _ healthy).sapling.observation
  have installed := accepted prior.mixed seen truth
  refine ⟨retained, published, ?_⟩
  rw [← retained]
  exact installed

end Zcash.Chain.Historical.Branch
