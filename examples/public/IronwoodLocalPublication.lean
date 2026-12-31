-- Legacy header: the concrete Ironwood verifier imports the upstream proof port.
import Zcash.Runtime.Historical.LocalPublication

section

open Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical.BranchProbe

/-- The selected worker's real return carries the original local Action
proof and the joint finisher certificate. The installed state is the same
returned child, and the residual signatures use only the selected receipts. -/
example {p providers realize sprout limit c x} {ok : Checked c x}
    (exchanges : LocalIOExchanges p providers realize)
    (done : Returned (attemptWith providers limit realize sprout standaloneAction c x) (.ok ok)) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result)
      (inventory : LocalAuthorization.Inventory LocalDecision.check out.result.checked.scope),
      (ok.localAction = same ▸ some ⟨LocalDecision.check, inventory⟩) ∧
      (ok.localAuthorization = same ▸ out.sapling) ∧
      (install ok).active.state = out.result.after ∧
      out.Completed .localOnly providers.localSapling p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ∧
      ∀ {site}, site ∈ inventory.val → (input site.source site.plan).Accepted postNu63 ∧
        ∀ primitives algorithms authenticate,
          AuthenticatedLocalReplies authenticate .localOnly providers.localSapling (recorded ok) →
          LocalIOResidual primitives authenticate .localOnly providers.localSapling (recorded ok) →
          site.SignedByResidual primitives
            (nextNativeContext x.source.raw c.active.state out.result.commitments.projection.block out.result.prepared.era)
            algorithms → site.Signatures algorithms := by
  obtain ⟨out,same,sapling,action,completed,residual⟩ := attemptWithLocalIronwood_completed exchanges done
  obtain ⟨inventory,selected,checked⟩ := completed.source.actionPresent (by decide)
  have coverage := (LocalAuthorization.runFor_policy (full := false) checked).1
  refine ⟨out,same,inventory,by simpa [selected] using action,sapling,
    congrArg MixedBlockValidation.Accepted.after same.symm,completed,?_⟩
  intro site member
  have modern := inventory.modern coverage member
  refine ⟨site.formalPostNu63 modern,fun primitives algorithms authenticate issued law adapter => ?_⟩
  apply completed.source.actionSignatures site modern primitives algorithms _ adapter
  simpa only [LocalIONativeMeanings, recorded, ProofMode.receiptMode, ← same] using
    residual primitives authenticate issued law

/-- Read the actually selected fresh suffix from the effectful publication;
no pure checker result or successful per-edge check is supplied. -/
example {p providers realize sprout limit book owner result}
    (exchanges : LocalIOExchanges p providers realize)
    (active : RetainedProofs p LocalDecision.check .localOnly providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (done : Returned (publishM (attemptWith providers limit realize sprout standaloneAction) book owner) result)
    (status : result.status = .published) :
    ∃ tip base fresh, Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧ Suffix base fresh result.book.current.active ∧
      fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .localOnly providers.localSapling edge := by
  obtain ⟨_,tip,base,fresh,_,greatest,agrees,_,suffix,originals,checked,_,_⟩ :=
    publishLocalIronwoodM exchanges active contenders done status
  exact ⟨tip,base,fresh,greatest,agrees,suffix,originals,checked⟩

/-- The actual comparison publication requires local success and keeps the
native Action proof jobs. This reads the fresh replay, not the saved contender. -/
example {p providers realize sprout limit book owner result}
    (exchanges : LocalIOExchanges p providers realize .compare)
    (active : RetainedProofs p LocalDecision.check .compare providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .compare providers.localSapling tip.path)
    (done : Returned (publishM (attemptWith providers limit realize sprout (standaloneAction .compare)) book owner) result)
    (status : result.status = .published) :
    ∃ tip base fresh, Greatest book.tips book.limits book.current.active tip ∧
      Suffix base fresh result.book.current.active ∧
      fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      ∀ edge ∈ fresh,
        ExactNativeReceiptShapes edge.result.prepared
          ((if providers.localSapling.isSome then MixedBlockValidation.ReceiptMode.localOnly else .native).jobs
            edge.result.checked.scope) edge.result.receipts ∧
        ∃ inventory : LocalAuthorization.Inventory LocalDecision.check edge.result.checked.scope,
          LocalAuthorization.run LocalDecision.check edge.result.checked.scope = .ok inventory ∧
          ∀ site ∈ inventory.val, (input site.source site.plan).Accepted postNu63 := by
  obtain ⟨_,tip,base,fresh,_,greatest,_,_,suffix,originals,replayed,_,_⟩ :=
    publishLocalIronwoodM exchanges active contenders done status
  refine ⟨tip,base,fresh,greatest,suffix,originals,?_⟩
  intro edge member
  obtain ⟨out,same,observed⟩ := replayed edge member
  rw [← same]
  obtain ⟨inventory,_,selected⟩ := observed.source.actionPresent (by decide)
  have coverage := (LocalAuthorization.runFor_policy (full := false) selected).1
  exact ⟨observed.source.residual,inventory,
    (LocalAuthorization.runFor_proofOnly _ _).symm.trans selected,
    fun site member => site.formalPostNu63 (inventory.modern coverage member)⟩

/-- A label-matching kind-19 reply with nonzero sigops is not a successful
shape. Its earlier refusal does not require authenticating it or supplying a
meaning for it; the only semantic premises concern the actual continuation. -/
example {p providers realize sprout limit c good} {bad : Candidate} {ok : Checked c good}
    {job : Job} {row : Receipt}
    (exchanges : LocalIOExchanges p providers realize)
    (badRows : bad.receipts = [row])
    (role : row.job.kind = .ironwoodSignatures)
    (label : SuccessfulNativeReceipt job row)
    (sigops : row.sigops = 1)
    (ran : Returned (do
      let first ← attemptWith providers limit realize sprout standaloneAction c bad
      let next ← attemptWith providers limit realize sprout standaloneAction c good
      pure (first,next)) (.error (.finish (.completion .receipt)),.ok ok)) :
    ¬ ExactNativeReceiptShapes ok.result.prepared [job] bad.receipts ∧
    LocalProofObserved p LocalDecision.check .localOnly providers.localSapling (recorded ok) ∧
    ∀ primitives authenticate,
      AuthenticatedLocalReplies authenticate .localOnly providers.localSapling (recorded ok) →
      LocalIOResidual primitives authenticate .localOnly providers.localSapling (recorded ok) →
      LocalIONativeMeanings primitives .localOnly providers.localSapling (recorded ok) := by
  obtain ⟨_,later⟩ := returned_then ran
  obtain ⟨out,same,_,_,completed,residual⟩ := attemptWithLocalIronwood_completed exchanges later
  refine ⟨?_,⟨out,same,completed⟩,residual⟩
  rw [badRows]
  intro shapes
  have shape := shapes.1
  unfold SourceReceiptShape at shape
  rw [← label.1, role] at shape
  have zero : row.sigops = 0 := shape.2.2.2.1.1
  simp [sigops] at zero

/-- A refused attempt does not advance the installed history; the next
publication in the same execution starts from the actual returned book. -/
example {p providers realize sprout limit retryLimit book owner retryOwner stopped next}
    (exchanges : LocalIOExchanges p providers realize)
    (active : RetainedProofs p LocalDecision.check .localOnly providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ book.tips, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (ran : Returned (do
      let failed ← publishM (attemptWith providers limit realize sprout standaloneAction) book owner
      let later ← publishM (attemptWith providers retryLimit realize sprout standaloneAction) failed.book retryOwner
      pure (failed,later)) (stopped,next))
    (refused : stopped.status ≠ .published) (published : next.status = .published) :
    stopped.book.current.active = book.current.active ∧
      RetainedProofs p LocalDecision.check .localOnly providers.localSapling next.book.current.active :=
  publishLocalIronwoodM_healthyAfterFailure exchanges active contenders ran refused published

end

namespace IronwoodLocalPublication

open Zcash.Chain.Historical.Branch Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical.Ironwood

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Chain.Historical.SaplingHistory
open Zcash.Validation.Historical
open SaplingGroth16 (AcceptedSite Computed LocalChecked LocalSite LocalTranscript OpenedBundle)
open SaplingCircuit SaplingEquationCircuit UtxoProvenance

/-- Readback of the successful joint H426, not the refused sibling. The
observed candidate and Output coordinates are premises about the returned
result. The opening still requires the offline certificates, extraction
and balance-security premises for the selected local transcript. -/
theorem h426_jointSapling {p providers realize sprout limit c candidate keys} {ok : Checked c candidate}
    (laws : LocalIOExchanges p providers realize)
    (selectedKeys : providers.localSapling = some keys)
    (ran : Returned (attemptWith providers limit realize sprout standaloneAction c candidate) (.ok ok))
    (time : candidate.source.receivedAt = 1900000000)
    (parent : StateInvariant c.active.state)
    (digest : ok.result.commitments.projection.block.rawSha256 =
      0x1be085212c8818b22efdbc89fbb594a97366e37516b07c0ff50fe5252552c61a#256)
    {coinbase actionTx tx : Transaction} {view : Zcash.Transaction.V6.View}
    (txs : ok.result.commitments.projection.block.transactions = [coinbase, actionTx, tx])
    (indexed : ok.result.commitments.projection.view.transactions[2]? = some (.v6 view))
    (outputs : tx.saplingCommitments =
      [0x42e7e5be9686af98c05d9733e99ec01e3b5b9ff895d079d9960171cfac785b63#256,
       0x738d793a673a38e95db21df5e52f510cf9f2cda0e568c98844a0a6d2896418cb#256])
    (firstProof : view.sapling.outputProofs[0]? = some ⟨9361, 9553⟩)
    (otherBalances : coinbase.saplingBalance = 0 ∧ actionTx.saplingBalance = 0)
    (txBalance : tx.saplingBalance = -50000)
    (priorBalance : c.active.state.sapling.valueBalance = 50437550006)
    {artifact} (matrices : checkSystems artifact = true) {parameters}
    (certs : Certificates keys artifact parameters) {r : BalanceReturns LocalTranscript}
    (openingAssumptions : ∀ (inventory : LocalChecked keys ok.result.checked.scope)
        (source : SaplingAuthorization.Occurrence) (checked : Computed keys source),
      ok.localAuthorization = some ⟨keys, inventory⟩ →
      AcceptedSite ⟨ok.result, inventory⟩ candidate.source.raw 2 tx (.modern source checked) →
      let site := LocalSite.modern source checked
      site.BalanceSecurity (selected matrices) r ∧
        ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes) :
    ∃ (inventory : LocalChecked keys ok.result.checked.scope)
      (source : SaplingAuthorization.Occurrence) (checked : Computed keys source)
      (a : Assignments) (i : OutputInputs) (x : R1CS.Assignment),
      ok.localAuthorization = some ⟨keys, inventory⟩ ∧ source.job.txIndex = 2 ∧
      source.job.rawSha256 = 0x1be085212c8818b22efdbc89fbb594a97366e37516b07c0ff50fe5252552c61a#256 ∧
      OpenedBundle ⟨ok.result, inventory⟩ candidate.source.raw 2 tx (.modern source checked) (selected matrices) r a ∧
      OutputSite candidate.source.raw ok.result.commitments.projection.view 2 0
        0x42e7e5be9686af98c05d9733e99ec01e3b5b9ff895d079d9960171cfac785b63#256 ∧
      (LocalSite.modern source checked).plan.outputs[0]? = some i ∧ a.outputs[0]? = some x ∧
      SatisfiesInput (artifact .output) i x ∧
      ((selected matrices).project a).outputs[0]? = some (outputWitness x.get) ∧
      OutputMeaning Coordinates.group Concrete.primitives i (outputWitness x.get) ∧
      Groth16.SaplingProofEquation (keys.get .output) i (candidate.source.raw.extract 9361 9553) ∧
      ExactNativeReceiptShapes ok.result.prepared
        ((MixedBlockValidation.ReceiptMode.actionLocal true).jobs ok.result.checked.scope) ok.result.receipts ∧
      Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine p.pedersen)
        (SaplingTreeValidation.plan ok.result.prepared ok.result.commitments.projection) =
          .ok ok.result.after.sapling.current ∧
      acceptPrepared ok.result.prepared ok.result.completion = .ok ok.result.after ∧
      ok.result.after.sapling.valueBalance = 50437600006 := by
  obtain ⟨action, _, done⟩ := attemptWithLocalIronwood_joint laws selectedKeys ran
  rw [time] at done
  let out : Finished LocalDecision.check := ⟨ok.result, ok.localAuthorization, some action⟩
  change out.Completed .localOnly (some keys) p.sha p.blake p.sinsemilla p.pedersen
    c.active.state ⟨candidate.source.raw, 0, candidate.source.raw.size⟩ 1900000000 at done
  have atTx : ok.result.commitments.projection.block.transactions[2]? = some tx := by simp [txs]
  have present : semanticHasSaplingBundle tx = true := by simp [semanticHasSaplingBundle, outputs]
  obtain ⟨inventory, source, checked, recorded, originalTx, siteAt⟩ :=
    done.saplingModernSite parent (transaction := .v6 view) atTx indexed present
  obtain ⟨security, extract⟩ := openingAssumptions inventory source checked recorded siteAt
  obtain ⟨a, opened⟩ := siteAt.openSelected matrices certs security extract
  have atOutput : tx.saplingCommitments[0]? =
      some 0x42e7e5be9686af98c05d9733e99ec01e3b5b9ff895d079d9960171cfac785b63#256 := by simp [outputs]
  have projection := done.source.preparation.commitments.projection
  obtain ⟨i, atInput, _, _⟩ := siteAt.outputAt_original projection atOutput
  obtain ⟨x, atAssignment, satisfied⟩ := opened.satisfied.outputs.atLeft atInput
  have atWitness : ((selected matrices).project a).outputs[0]? = some (outputWitness x.get) := by
    simp [Correspondence.project, selected, List.getElem?_map, atAssignment]
  obtain ⟨_, found, meaning⟩ := opened.ordered.outputs.atLeft atInput
  rw [Option.some.inj (found.symm.trans atWitness)] at meaning
  have origin : source.Original out.result.prepared out.result.commitments.projection candidate.source.raw := siteAt.original
  have exactDigest := origin.bound.2.2.2.1
  rw [← origin.block, digest] at exactDigest
  obtain ⟨proof, atProof, equation⟩ := (LocalSite.modern source checked).outputEquation atInput
  have bytes : some (candidate.source.raw.extract 9361 9553) = some proof := by
    simpa [LocalSite.proofBytes, SaplingAuthorization.Occurrence.circuitProofBytes,
      SaplingAuthorization.Occurrence.component, SaplingAuthorization.componentOf,
      originalTx, ← origin.bytes, firstProof, Span.extract] using atProof
  rw [← Option.some.inj bytes] at equation
  have balance := done.saplingInstalledBalance parent opened
  change ok.result.after.sapling.valueBalance = c.active.state.sapling.valueBalance -
    ((ok.result.commitments.projection.block.transactions.take 2).map Transaction.saplingBalance).sum -
    ((selected matrices).project a).net -
    ((ok.result.commitments.projection.block.transactions.drop 3).map Transaction.saplingBalance).sum at balance
  rw [← opened.balance, priorBalance, txs] at balance
  refine ⟨inventory, source, checked, a, i, x, recorded, siteAt.owner, exactDigest, opened,
    outputReadback projection atTx atOutput, atInput, atAssignment, satisfied, atWitness, meaning,
    equation, done.source.residual, done.checks.sapling, done.source.installation, ?_⟩
  simpa [otherBalances.1, otherBalances.2, txBalance] using balance

end IronwoodLocalPublication

section

open Zcash.Primitives.Historical Zcash.Validation.Historical
open ActionAuthorization RedPallas

/-- The actual comparison dispatch still requires the aggregate attachment,
with or without local Sapling. Its verifier reads the same original plan. -/
example {scope : MixedBlockValidation.Prepared} {receipts reports items localSapling}
    {raw : ByteArray} {source : Occurrence} {i : Nat}
    (canonical : CanonicalPlan scope.prepared)
    (original : source.Original scope.prepared scope.commitments.projection raw)
    (scheduled : ((Ironwood.ProofMode.compare.receiptMode localSapling).jobs scope)[i]? = some source.job)
    (collected : collect scope ((Ironwood.ProofMode.compare.receiptMode localSapling).jobs scope)
      receipts reports (Ironwood.ProofMode.compare.receiptMode localSapling) = .ok items)
    (verified : checkItems items = .ok ()) :
    items.map Item.job = sourceVerifyJobs scope.prepared.before scope.prepared.block
        scope.prepared.scriptContexts 0 scope.prepared.block.transactions ∧
    ∃ (row : Receipt) (plan : Pallas.PreparedPlan Pallas.realization Zcash.Primitives.Blake2b256.hash source),
      receipts[i]? = some row ∧ row.job = source.job ∧ row.ok = true ∧
      reports[i]? = some (some (Pallas.readback source plan.checked.val)) ∧
      verifyInputs (Pallas.readback source plan.checked.val) = .ok () := by
  have same : replyJob (Ironwood.ProofMode.compare.receiptMode localSapling) scope.prepared.era = id := by
    cases localSapling <;> rfl
  have action : isActionVerify source.job = true := by
    unfold isActionVerify
    rw [original.selected.kind]
    cases source.pool <;> rfl
  have kept : (Ironwood.ProofMode.compare.receiptMode localSapling).retainsActionJob scope.prepared.era =
      fun _ => true := by
    funext job
    cases localSapling <;> rfl
  have inventory := configured_inventory collected canonical
  rw [same, List.map_id, kept] at inventory
  obtain ⟨row, plan, atRow, echo, accepted, report, _, check⟩ :=
    configured_checkedAt collected verified original (by simpa only [same, id_eq] using scheduled)
  refine ⟨?_, row, plan, atRow, by simpa only [same, id_eq] using echo,
    accepted, by simpa [same, action] using report, check⟩
  simpa using inventory

/-- In a covered era the local-proof route instead matches the same slot
against a signature-only reply. No SDK attachment can supply its inputs. -/
example {scope : MixedBlockValidation.Prepared} {receipts reports items localSapling}
    {raw : ByteArray} {source : Occurrence} {i : Nat}
    (original : source.Original scope.prepared scope.commitments.projection raw)
    (active : scope.prepared.era.hasIronwood = true)
    (scheduled : let job := { source.job with kind := match source.pool with
      | .orchard => .orchardSignatures | .ironwood => .ironwoodSignatures }
      ((Ironwood.ProofMode.localOnly.receiptMode localSapling).jobs scope)[i]? = some job)
    (collected : collect scope ((Ironwood.ProofMode.localOnly.receiptMode localSapling).jobs scope)
      receipts reports (Ironwood.ProofMode.localOnly.receiptMode localSapling) = .ok items)
    (verified : checkItems items = .ok ()) :
    ∃ (row : Receipt) (plan : Pallas.PreparedPlan Pallas.realization Zcash.Primitives.Blake2b256.hash source),
      receipts[i]? = some row ∧ row.ok = true ∧ reports[i]? = some none ∧
      row.job = { source.job with kind := match source.pool with
        | .orchard => .orchardSignatures | .ironwood => .ironwoodSignatures } ∧
      verifyInputs (Pallas.readback source plan.checked.val) = .ok () := by
  let job := { source.job with kind := match source.pool with
    | .orchard => .orchardSignatures | .ironwood => .ironwoodSignatures }
  have same : replyJob (Ironwood.ProofMode.localOnly.receiptMode localSapling) scope.prepared.era source.job = job := by
    change MixedBlockValidation.residualActionJob scope.prepared.era source.job = job
    unfold MixedBlockValidation.residualActionJob
    rw [ite_eq_left active, original.selected.kind]
    cases h : source.pool <;> simp [h, Pool.jobKind, job]
  have notAggregate : isActionVerify job = false := by
    cases h : source.pool <;> simp [h, isActionVerify, job]
  obtain ⟨row, plan, atRow, echo, accepted, report, _, check⟩ :=
    configured_checkedAt collected verified original (by rw [same]; exact scheduled)
  exact ⟨row, plan, atRow, accepted, by simpa [same, notAggregate] using report,
    by simpa only [same] using echo, check⟩

end

section

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical.Ironwood

/-- The actual workPublish callback retains the selection theorem with the
same returned book, freshly checked source suffix, and replay exchanges. -/
example {p providers realize limit localSprout book owner result}
    (laws : LocalIOExchanges p providers (replayBackend providers realize))
    (active : RetainedProofs p LocalDecision.check .localOnly providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (done : Returned (publishRetained providers limit realize localSprout standaloneAction book owner) result)
    (status : result.status = .published) :
    RetainedProofs p LocalDecision.check .localOnly providers.localSapling result.book.current.active ∧
      ∃ tip base fresh, owner = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
        Matches result.book.current.active tip.path ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
        Suffix base fresh result.book.current.active ∧
        fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
        (∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .localOnly providers.localSapling edge) ∧
        result.progress = (replacement book tip).length := by
  obtain ⟨retained,tip,base,fresh,owned,greatest,agrees,rewound,suffix,sources,seen,progress,_⟩ :=
    publishLocalIronwoodM laws active contenders (publishRetained_returned.mp done) status
  exact ⟨retained,tip,base,fresh,owned,greatest,agrees,rewound,suffix,sources,seen,progress⟩

/-- The selected full-local publication uses the actual callback, original
chronological sources, installed branch and no Action-provider premise. -/
example {p providers realize localSprout limit book owner result}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (active : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (done : Returned (publishRetained providers limit realize localSprout (standaloneAction .fullLocal) book owner) result)
    (status : result.status = .published) :
    ∃ tip base fresh, Greatest book.tips book.limits book.current.active tip ∧
      Suffix base fresh result.book.current.active ∧
      fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      ∀ edge ∈ fresh, ∃ out : Finished LocalDecision.check, out.result = edge.result ∧
        out.FullActions edge.source.raw providers.localSapling := by
  obtain ⟨_,tip,base,fresh,_,greatest,_,_,suffix,sources,_,authorized⟩ :=
    publishLocalAuthorizationM laws active contenders done status
  refine ⟨tip,base,fresh,greatest,suffix,sources,?_⟩
  intro edge member
  obtain ⟨out,same,_,full⟩ := authorized edge member
  exact ⟨out,same,full⟩

end

section RedJubjubHistoryPublication

open Zcash.Runtime.Historical.RedJubjub
open Zcash.Runtime.Historical.BranchProbe (Returned)
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical

private abbrev historicalComparisonMode : ProofMode :=
  (ProofMode.select (["--compare-ironwood"].filter ProofMode.isFlag)).getD .native

-- The checked-history actor's comparison dispatch differs from standalone
-- local checking: original proof evidence and a matching combined native
-- receipt both remain attached to the published result.
example {keys before frame step out sha hash raw}
    (ran : Returned (historicalStep LocalDecision.check historicalComparisonMode keys before frame) step)
    (success : step.finished = some out)
    (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha hash before scope)
    (parent : StateInvariant before) :
    step.installed = out.result.after ∧
      (∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result) ∧
      ∃ inventory, out.action = some inventory ∧
        ∀ site ∈ inventory.val,
          site.source.Original out.result.prepared out.result.commitments.projection raw ∧
          (input site.source site.plan).Accepted Zcash.Primitives.Ironwood.postNu63 ∧
          ∃ receipt, (site.source.job, receipt) ∈
            ((ProofMode.compare.receiptMode keys.isSome).jobs out.result.checked.scope).zip out.result.receipts ∧
            SourceReceiptShape out.result.prepared site.source.job receipt := by
  obtain ⟨installed,replay,⟨_,_,checked⟩,inventory,found,owned⟩ :=
    historicalLocalIronwood_published ran success (by decide) original prepare parent
  exact ⟨installed,replay,inventory,found,fun site member =>
    ⟨(owned site member).1,(owned site member).2,checked.comparisonReceipt site⟩⟩

-- A refused frame, including a failed staged local check, cannot replace
-- the state supplied to the actual next local-only history step.
example {keys before frame retry stopped next out sha hash raw}
    (ran : Returned (do
      let stopped ← historicalStep LocalDecision.check .localOnly keys before frame
      let next ← historicalStep LocalDecision.check .localOnly keys stopped.installed retry
      pure (stopped,next)) (stopped,next))
    (refused : stopped.finished = none) (success : next.finished = some out)
    (original : retry.original raw)
    (prepare : ∀ scope, retry.admits scope → retry.prepared sha hash before scope)
    (parent : StateInvariant before) : stopped.installed = before ∧ next.installed = out.result.after := by
  obtain ⟨retained,installed,_⟩ := historicalLocalIronwood_retry ran refused success (by decide) original prepare parent
  exact ⟨retained,installed⟩

open Zcash.Chain.Historical Zcash.Chain.Historical.Ironwood
open Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment Zcash.Primitives.Pallas
open Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Validation.Historical.ActionAuthorization

-- The actual local-only IO return extends the supplied history and accounts
-- for exactly the installed child. The opening concerns the scheduled slot
-- of that same child; its signature and producer assumptions stay explicit.
example {keys before frame step out raw sinsemilla pedersen earlier} {slot : Nat} {job : Job}
    {algorithms : Algorithms} {p : Primitives}
    (ran : Returned (historicalStep LocalDecision.check .localOnly keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen)
    (parent : StateInvariant before) (history : CheckedHistory.HistoryOf Blake2b256.hash earlier before)
    (atJob : (LocalAuthorization.jobs out.result.checked.scope false)[slot]? = some job) :
    CheckedHistory.HistoryOf Blake2b256.hash
      (earlier ++ [⟨raw, out.result.commitments.projection.block, before.height + 1,
        CheckedHistory.PoolRoots.ofState step.installed⟩]) step.installed ∧
      SourceLedgerDelta before out.result.commitments.projection.block out.result.prepared.feeTotal step.installed ∧
      ∃ site : LocalSite out.result, (out.action.bind fun sites => sites.val[slot]?) = some site ∧
        site.source.job = job ∧
        site.source.Original out.result.prepared out.result.commitments.projection raw ∧
        (input site.source site.plan).Accepted postNu63 ∧
        ∀ {support : Supported (input site.source site.plan)} {f : Family (input site.source site.plan)},
          site.Signatures algorithms → Matches support f → Compatible p → Exclusions f → FixedBaseAgreement p →
          ∃ ws, Extracted (input site.source site.plan) f p ws ∧
            ∀ {T : Type} (transcript : T), ResidualConditions group algorithms site.source site.plan transcript ws →
              ∃ tx bundle, LocalOpened before raw frame.time site algorithms f p ws tx bundle := by
  obtain ⟨installed, done, _, _, delta⟩ :=
    historicalLocalIronwood_installed ran success original prepare exchanges parent
  refine ⟨?_, delta, openFinishedBundle done.source parent atJob⟩
  rw [installed]
  simpa using done.source.extendHistory history

/-- The full-local history worker installs the joint Sapling/Action result.
The one selected Action proof supplies the ordered witnesses for the
installed pool net; its signatures are established by that same return. -/
example {keys before frame step out raw sinsemilla pedersen} {slot issued : Nat} {job : Job}
    {p : Primitives}
    (ran : Returned (historicalStep LocalDecision.check .fullLocal (some keys) before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen)
    (parent : StateInvariant before)
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[slot]? = some job) :
    let algorithms := RedPallas.algorithms LocalDecision.aggregate
    step.installed = out.result.after ∧ out.SaplingChecked (some keys) ∧ out.FullActions raw (some keys) ∧
    ∃ site : LocalSite out.result, (out.action.bind fun sites => sites.val[slot]?) = some site ∧
      site.source.job = job ∧
      ∀ {support : Supported (input site.source site.plan)} {f : Family (input site.source site.plan)},
        Matches support f → Compatible p → Exclusions f → FixedBaseAgreement p →
        ∃ ws, Extracted (input site.source site.plan) f p ws ∧
          ∀ {T : Type} (transcript : T), ResidualConditions group algorithms site.source site.plan transcript ws →
            ∃ tx bundle, LocalOpened before raw frame.time site algorithms f p ws tx bundle ∧
              Lifecycle.Installed ⟨issued, ⟨raw, frame.time⟩, before, out.result⟩
                site.source.pool site.source.job.txIndex (totalNet ws) ∧
              ∀ {blocks index action},
                ShieldedHistory.Inventory site.source.pool blocks before →
                bundle.actions[index]? = some action →
                ∃ use w, LocalActionAt site p algorithms raw ws index bundle action use w ∧
                  (ShieldedHistory.poolState site.source.pool before).nullifiers[action.nullifier]? = none ∧
                  (ShieldedHistory.poolState site.source.pool step.installed).nullifiers[action.nullifier]? =
                    some action.nullifier := by
  obtain ⟨installed, done, _, _, _, authorized⟩ :=
    historicalLocalAuthorization_installed ran success original prepare exchanges parent
  obtain ⟨site, selected, owner, _, _, _, opening⟩ :=
    openFinishedAuthorizedBundle (p := p) done.source parent atJob
  refine ⟨installed, done.source.sapling, authorized, site, selected, owner, ?_⟩
  intro support f linked compatible exclusions bases
  obtain ⟨ws, extracted, openBundle⟩ := opening linked compatible exclusions bases
  refine ⟨ws, extracted, ?_⟩
  intro T transcript conditions
  obtain ⟨tx, bundle, opened⟩ := openBundle transcript conditions
  refine ⟨tx, bundle, opened, opened.lifecycleBalance, ?_⟩
  intro blocks index action prior atAction
  obtain ⟨use, w, row⟩ := opened.actionAt atAction
  obtain ⟨_, fresh, ⟨_, _, _, inserted⟩, _⟩ := opened.lifecycle prior atAction
  exact ⟨use, w, row, fresh, installed.symm ▸ inserted⟩

end RedJubjubHistoryPublication
