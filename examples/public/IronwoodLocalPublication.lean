-- Legacy header: the concrete Ironwood verifier imports the upstream proof port.
import Zcash.Runtime.Historical.LocalPublication

section

open Zcash.Primitives.Ironwood Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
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
        ∀ primitives algorithms, LocalIOResidual primitives providers realize →
          site.SignedByResidual primitives
            (nextNativeContext x.source.raw c.active.state out.result.commitments.projection.block out.result.prepared.era)
            algorithms → site.Signatures algorithms := by
  obtain ⟨out,same,sapling,action,completed,residual⟩ := attemptWithLocalIronwood_completed exchanges done
  obtain ⟨inventory,selected,_⟩ := completed.source.actionPresent (by decide)
  refine ⟨out,same,inventory,by simpa [selected] using action,sapling,
    congrArg MixedBlockValidation.Accepted.after same.symm,completed,?_⟩
  intro site _
  exact ⟨site.formal,fun primitives algorithms law adapter =>
    completed.source.actionSignatures site primitives algorithms (residual primitives law) adapter⟩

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
