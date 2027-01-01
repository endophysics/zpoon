import Zcash.Runtime.Historical.StateRecoveryPublication

namespace Downstream.LocalStatePublication

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical.BranchProbe Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Validation.Historical.Ironwood

/-- Read the installed caches (including frontier bytes and counts), the
original tree leaves, and the ledger rule from the actual checked edge. -/
theorem installed_caches {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge)
    (selected : state.trees = true)
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (sinsemilla : p.sinsemilla = LocalTrees.sinsemilla)
    (pedersen : p.pedersen = LocalTrees.pedersen)
    (parent : StateInvariant edge.before) :
    ∃ (tree : LocalTrees.Result edge.result.checked.scope),
      LocalTrees.Source edge.result.checked.scope tree ∧ TreeInstallation tree edge.result ∧
      Monetary.Installation edge := by
  obtain ⟨scope, tree, rfl, source, caches⟩ := observed.trees selected hash sinsemilla pedersen
  exact ⟨tree, source, caches, observed.monetary parent⟩

/-- Recovery stays indexed by the position in the original authorization
schedule, not the position in the shorter list returned by the provider. -/
theorem sapling_plaintext {p state authorization edge} {index : Nat} {job : Job}
    (observed : LocalStateObserved p state authorization edge)
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .saplingRecovery) :
    ∃ witness, LocalSaplingRecovery.SourceProduced edge.result.commitments.projection edge.result.prepared job witness ∧
      edge.result.receipts[index]? = some witness.receipt ∧ edge.result.completion.recovered = witness.outputs := by
  obtain ⟨scope, packet, _, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨witness, source, atRow, paid⟩ := done.saplingAt scheduled selected
  exact ⟨witness, by simpa only [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared,
    done.scope_eq] using source, atRow, paid⟩

/-- The exact V6 Ironwood Action inventory provides full authenticated notes
and the projected outputs consumed by the installed completion. -/
theorem ironwood_plaintext {p state authorization edge} {index : Nat} {job : Job}
    (observed : LocalStateObserved p state authorization edge)
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .ironwoodRecovery) :
    ∃ witness, LocalIronwoodRecovery.Source edge.result.checked.scope job witness ∧
      edge.result.receipts[index]? = some witness.receipt ∧
      edge.result.completion.ironwoodRecovered = witness.recoveredOutputs := by
  obtain ⟨scope, packet, _, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨witness, source, atRow, paid⟩ := done.ironwoodAt scheduled selected
  exact ⟨witness, done.scope_eq.symm ▸ source, atRow, paid⟩

/-- Earlier Orchard recovery installs the full V2 source witness and its
indexed projection on the same returned edge, with the original byte proof. -/
theorem orchard_plaintext {p state authorization edge} {index : Nat} {job : Job}
    (observed : LocalStateObserved p state authorization edge)
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .orchardRecovery) :
    ∃ w, OrchardInstallation edge.result index job w ∧
      MixedBlockValidation.PreparedSource p.sha p.blake edge.before
        ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope :=
  observed.orchard scheduled selected

theorem header_verdict {p state authorization edge} {index : Nat} {job : Job}
    (observed : LocalStateObserved p state authorization edge)
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .header) :
    ∃ w, LocalHeader.Source edge.result.checked.scope job w ∧ edge.result.receipts[index]? = some w.receipt := by
  obtain ⟨_, _, _, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨w, source, atRow⟩ := done.headerAt scheduled selected
  exact ⟨w, done.scope_eq.symm ▸ source, atRow⟩

theorem script_verdict {p state authorization edge} {index : Nat} {job : Job}
    (observed : LocalStateObserved p state authorization edge)
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .scripts) :
    ∃ w, LocalScript.Source edge.result.checked.scope job w ∧ edge.result.receipts[index]? = some w.receipt := by
  obtain ⟨_, _, _, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨w, source, atRow⟩ := done.scriptsAt scheduled selected
  exact ⟨w, done.scope_eq.symm ▸ source, atRow⟩

theorem commitment_verdict {p state authorization edge} {index : Nat} {job : Job}
    (observed : LocalStateObserved p state authorization edge)
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .commitment) :
    ∃ w, LocalCommitment.Source edge.result.checked.scope job w ∧ edge.result.receipts[index]? = some w.receipt ∧
      edge.result.checked.combined = some w.combined ∧ edge.result.completion.blockCommitment = some w.combined := by
  obtain ⟨_, _, _, _, done, _, finished⟩ := observed
  rw [done.scope_eq] at scheduled
  rw [hash] at finished
  obtain ⟨w, source, atRow, checked, installed⟩ := done.commitmentInstalledAt finished scheduled selected
  exact ⟨w, done.scope_eq.symm ▸ source, atRow, checked, installed⟩

theorem installed_sigops {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge) :
    ∃ plan, Sigops.fromOriginal edge.result.commitments.projection edge.result.prepared = some plan ∧
      Sigops.Replies plan edge.result.receipts ∧ edge.result.completion.sigops = plan.total := by
  obtain ⟨_, _, _, _, done, _, finished⟩ := observed
  simpa only [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared, done.scope_eq]
    using done.sigops finished

/-- The state used in selection is the replayed state. An ancestry proof of
the common cut extends over exactly the fresh original occurrences. -/
theorem fresh_local_replay {p providers realize sproutMode limit book key result}
    (enabled : providers.state.enabled = true)
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : LocalIOExchanges p providers
      (replayBackend providers (withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ realize)) .fullLocal)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (ran : Returned (publishRetained providers limit
      (withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ realize) sproutMode (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published) :
    ∃ tip common fresh, Greatest book.tips book.limits book.current.active tip ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
      Suffix common fresh result.book.current.active ∧
      (∀ edge ∈ fresh, LocalStateObserved p providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) edge) ∧
      ∀ earlier, CheckedHistory.HistoryOf p.blake earlier common.state →
        CheckedHistory.HistoryOf p.blake (earlier ++ fresh.map occurrence) result.book.current.active.state := by
  obtain ⟨_, tip, common, fresh, _, best, _, cut, suffix, _, _, seen⟩ :=
    publishRetained_state_local enabled sprout laws before contenders ran success
  exact ⟨tip, common, fresh, best, cut, suffix, fun edge mem => (seen edge mem).2,
    fun _ prior => suffix.localStateHistory (fun e mem => (seen e mem).2) prior⟩

/-- The selected Pedersen worker publishes one fresh suffix. The exchange
laws and return both use Pedersen outside the state materializer. -/
theorem pedersen_joint_installation {p providers extended profile localSprout limit book key result}
    (joint : providers.state = {trees := true, recovery := true})
    (laws : LocalIOExchanges p providers (replayBackend providers
      (withPedersenChecks none profile localSprout (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘
        withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ extended)) .fullLocal)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (ran : Returned (publishRetained providers limit
      (withPedersenChecks none profile localSprout (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘
        withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ extended)
      (localSprout || providers.state.trees) (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published) :
    ∃ common fresh, Suffix common fresh result.book.current.active ∧
      ∀ e ∈ fresh, LocalStateObserved p providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) e ∧
        (StateInvariant e.before → Monetary.Installation e) := by
  have enabled : providers.state.enabled = true := by simp [joint, Mode.enabled]
  obtain ⟨_, _, common, fresh, _, _, _, _, suffix, _, _, seen⟩ :=
    publishRetained_state_local_of_authorizer
      (fun _ => pedersenState_authorizer enabled) (fun trees => by simp [trees])
      laws before contenders ran success
  exact ⟨common, fresh, suffix, fun e mem => ⟨(seen e mem).2, (seen e mem).2.monetary⟩⟩

/-- With no Action policy, the retained Pedersen worker uses the Sapling-only
validator and publishes its checked inventory with the canonical trees. -/
theorem pedersen_sapling_installation {p providers extended profile localSprout keys limit book key result}
    (selected : providers.localSapling = some keys) (trees : providers.state.trees = true)
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (sinsemilla : p.sinsemilla = LocalTrees.sinsemilla) (pedersen : p.pedersen = LocalTrees.pedersen)
    (laws : LocalIOExchanges p providers (replayBackend providers
      (withPedersenChecks none profile localSprout .localOnly ∘ withState providers.state .localOnly ∘ extended)) .native)
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (ran : Returned (publishRetained providers limit
      (withPedersenChecks none profile localSprout .localOnly ∘ withState providers.state .localOnly ∘ extended)
      (localSprout || providers.state.trees) none book key) result)
    (success : result.status = .published) :
    ∃ common fresh, Suffix common fresh result.book.current.active ∧
      ∀ e ∈ fresh, ∃ tree : LocalTrees.Result e.result.checked.scope,
        LocalTrees.Source e.result.checked.scope tree ∧ TreeInstallation tree e.result ∧
          ∃ inventory, SaplingGroth16.checkLocal keys e.result.checked.scope = .ok inventory := by
  have enabled : providers.state.enabled = true := by simp [Mode.enabled, trees]
  obtain ⟨_, common, fresh, _, _, _, _, suffix, _, _, seen⟩ :=
    publishRetained_state_sapling_of_authorizer selected (fun _ => pedersenState_authorizer enabled)
      (fun checked => by simp [checked]) laws contenders ran success
  refine ⟨common, fresh, suffix, fun e mem => ?_⟩
  obtain ⟨scope, tree, rfl, source, caches⟩ := (seen e mem).1.trees trees hash sinsemilla pedersen
  exact ⟨tree, source, caches, (seen e mem).2⟩

/-- Local computation may fail without any effect on the incumbent or the
eligible contenders; no partially advanced frontier is published. -/
theorem refused_local_replay {providers realize sproutMode limit book key result}
    (ran : Returned (publishRetained providers limit
      (withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ realize) sproutMode (standaloneAction .fullLocal) book key) result)
    (refused : result.status ≠ .published) :
    result.book.current.active = book.current.active ∧ result.book.tips = book.tips :=
  publishRetained_state_refused ran refused

/-- Both legacy recovery selections run on the materialized vector, even
when tree jobs never reached the wire provider. -/
theorem legacy_recovery_on_local_trees {state authorization base selected profile sprout scope rows exchanges}
    (trees : state.trees = true)
    (ran : Returns ((withPedersenChecks (some selected) profile sprout authorization
      (withState state authorization base)).authorize scope rows) exchanges)
    (shaped : ExactNativeReceiptShapes scope.prepared (authorization.jobs scope) exchanges.receipts) :
    RecoveryKeys.checkSaplingM RecoveryKeys.silent scope exchanges.receipts selected.profile authorization = .ok () ∧
    RecoveryKeys.checkIronwoodM RecoveryKeys.silent scope exchanges.receipts selected.profile authorization = .ok () :=
  withPedersenChecks_pools (by simp [Mode.enabled, trees]) ran shaped

/-- Standalone signature normalization is proved from its execution. The
provider premise only quantifies over original wire rows, before any Script
enrichment and without any synthesized signature or local-state slot. -/
theorem standalone_wire_only {p packet result deployment supplied normalized blake}
    (installed : Installed p packet result)
    (normalizedOK : MixedBlockValidation.localSignatureReceipts (.standalone deployment)
      p.scope supplied p.residualJobs = .ok normalized)
    (scriptOnly : ScriptEnrichment normalized packet.residual)
    (primitives : HistoricalPrimitives) (raw : ByteArray)
    (wire : ∀ job row, (job, row) ∈ (p.wireJobs (some (.standalone deployment))).zip supplied →
      SourceNativeJob primitives
        (nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era) job row) :
    p.WireMeanings (some (.standalone deployment)) primitives raw supplied ∧
      MixedBlockValidation.LocalJoinSplitAuthorization deployment blake result :=
  installed.standaloneWire_enriched normalizedOK scriptOnly primitives raw wire

end Downstream.LocalStatePublication
