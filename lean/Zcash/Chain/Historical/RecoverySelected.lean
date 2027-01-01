module

public import Zcash.Chain.Historical.RecoveryKeyBranch
public import Zcash.Chain.Historical.LocalState
public import Zcash.Validation.Historical.LocalOrchardInstallation

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryKeys

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)

/-- The selected checker ran on this occurrence. The history supplies genesis,
    earlier checked transitions and the ledger origin, not native meanings. -/
structure Step (selection : Profile) (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (receivedAt : Nat) (result : MixedBlockValidation.Accepted) : Prop where
  prior : ∃ blocks, MixedExecutionHistory sha hash blocks before
  observed : MixedStepObservation sha hash before raw receivedAt result
  gate : check result.checked.scope result.receipts selection = .ok ()

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {before : State}
  {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted} {selection : Profile}

theorem Step.ofPure {sinsemilla pedersen scope receipts}
    (prior : MixedExecutionHistory sha hash blocks before)
    (prepared : MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (ok : finish hash sinsemilla pedersen scope receipts selection = .ok result) :
    Step selection sha hash before raw receivedAt result :=
  ⟨⟨blocks, prior⟩, .pure prepared (finish_checked ok).2, finish_success_gate ok⟩

open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful) in
open Zcash.Commitments.History (HashCall) in
theorem Step.ofStaged {scope receipts plan job noteJob}
    (prior : MixedExecutionHistory sha hash blocks before)
    (digest : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (blake : List Request → List Reply)
    (st : ∀ req, Sha256.Batch.Truthful sha req (digest req))
    (bt : ∀ req, Truthful hash req (blake req))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (ht : ∀ call req replies, history call req = .ok replies → Truthful hash [req] replies)
    {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (nt : NoteTreeStaged.Truthful sinsemilla note)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (pt : SaplingTreeStaged.Truthful pedersen sapling)
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (prepared : MixedBlockValidation.prepareExactM (m := Id) digest blake job before
      ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (ok : finishM (m := Id) blake history note sapling job noteJob scope receipts selection = .ok result) :
    Step selection sha hash before raw receivedAt result :=
  ⟨⟨blocks, prior⟩, .staged digest blake st bt history ht note nt sapling pt job noteJob planned count bound
    prepared (finishM_checked ok).2, finish_success_gate (staged_success_pure hash blake bt history ht note nt sapling pt ok)⟩

private theorem recordedStep {interp : Interpreters} {path : Path} {edge : Edge}
    (history : Certified interp path) (member : edge ∈ path.records) (checked : RecoveryKeyChecked edge selection) :
    Step selection interp.sha interp.blake edge.before edge.source.raw edge.source.receivedAt edge.result := by
  induction history with
  | genesis => simp at member
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨⟨_, prior.mixed⟩, observed.sapling.observation, checked⟩
    · exact ih earlier

/-- Both the retained prefix and every newly issued replacement edge carry
    the check. The caller does not postulate successful recovery on an edge. -/
theorem Step.ofSwitch {interp : Interpreters} {checker : Checker Id} {c : Controller} {keys blocks} {edge : Edge}
    (sound : RecoveryKeyRefines interp checker selection) (prior : RecoveryKeyCertified interp c.active selection)
    (success : (switchM checker c keys blocks).failure = none)
    (member : edge ∈ (switchM checker c keys blocks).published.active.records) :
    Step selection interp.sha interp.blake edge.before edge.source.raw edge.source.receivedAt edge.result := by
  have installed := (sound.switch_success prior success).1
  exact recordedStep (interp := interp) installed.history member (installed.checked member)

/-- Combined indexed note and installed-state conclusions, with no global
    provider premise. The two pools have different payout obligations. -/
def SaplingResult (p : SaplingPrimitives) (selection : Profile) (sha : Sha256.Interpretation)
    (hash : Blake2b256.Interpretation) (before : State) (raw : ByteArray) (receivedAt : Nat)
    (result : MixedBlockValidation.Accepted) (v : ActionAuthorization.TxView) (r : Receipt) : Prop :=
  SaplingRecovery.AcceptedBundle (Zcash.Pools.Sapling.Recovery.keyPrimitives p) raw result v r ∧
  SaplingEntries p v result.prepared.block.rawSha256 0 (SaplingAuthorization.componentOf v).outputs
    r.saplingRecovery result.completion.recovered selection.sapling ∧
  SourceMixedPoolComposition sha hash before raw receivedAt result ∧
  SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after

def IronwoodResult (p : IronwoodPrimitives) (selection : Profile) (sha : Sha256.Interpretation)
    (hash : Blake2b256.Interpretation) (before : State) (raw : ByteArray) (receivedAt : Nat)
    (result : MixedBlockValidation.Accepted) (v : Zcash.Transaction.V6.View) (r : Receipt) : Prop :=
  IronwoodRecovery.AcceptedBundle (Zcash.Pools.Orchard.Recovery.keyPrimitives p) raw result v r ∧
  IronwoodEntries p v result.prepared.block.rawSha256 0 v.ironwood.actions r.ironwoodRecovery
    result.completion.ironwoodRecovered selection.ironwood ∧
  SourceMixedPoolComposition sha hash before raw receivedAt result ∧
  SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after

theorem Step.sapling {v r} {p : SaplingPrimitives} (step : Step selection sha hash before raw receivedAt result)
    (selected : SaplingRecovery.selected result.commitments.projection = some v)
    (present : (SaplingAuthorization.componentOf v).outputs ≠ []) (response : SaplingRecovery.responses result.receipts = [r])
    (covered : ∀ t ∈ r.saplingRecovery, Zcash.Pools.Sapling.Recovery.Covers selection.sapling p t.calls) :
    SaplingResult p selection sha hash before raw receivedAt result v r := by
  obtain ⟨_, prior⟩ := step.prior
  exact saplingSelected (p := p) prior step.observed step.gate selected present response covered

theorem Step.ironwood {v r} {p : IronwoodPrimitives} (step : Step selection sha hash before raw receivedAt result)
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (covered : ∀ t ∈ r.ironwoodRecovery, Zcash.Pools.Orchard.Recovery.Covers selection.ironwood p t.calls) :
    IronwoodResult p selection sha hash before raw receivedAt result v r := by
  obtain ⟨_, prior⟩ := step.prior
  exact ironwoodSelected (p := p) prior step.observed step.gate selected response covered

end Zcash.Validation.Historical.RecoveryKeys

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives.Historical

/-- The selected original-byte worker exposes recovery from its actual
accepted preparation and folded output inventory, without a native
interpretation for the Orchard recovery job. -/
theorem LocalStateObserved.orchard {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge) {index : Nat} {job : Job}
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .orchardRecovery) :
    ∃ w, OrchardInstallation edge.result index job w ∧
      MixedBlockValidation.PreparedSource p.sha p.blake edge.before
        ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope := by
  obtain ⟨_, _, source, _, done, _⟩ := observed
  rw [done.scope_eq] at scheduled
  obtain ⟨w, installed⟩ := done.orchardAt scheduled selected
  exact ⟨w, installed, done.scope_eq.symm ▸ source⟩

/-- Read an exact indexed Orchard Action and its installed note from the
same edge, combining its original wire spans with the compatibility fold. -/
theorem orchard_action {p : Interpreters} {edge : Edge} {index job w}
    (installed : OrchardInstallation edge.result index job w)
    (original : MixedBlockValidation.PreparedSource p.sha p.blake edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope)
    {i : Nat} {a : Zcash.Pools.Orchard.WireV5.Action.View} (hit : w.view.orchard.actions[i]? = some a) :
    ∃ first last row, Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec first a last ∧
      first.bytes = edge.source.raw ∧ w.rows[i]? = some row ∧ row.index = i ∧ row.action = a ∧
      Zcash.Pools.Orchard.Recovery.V2.Related Zcash.Pools.Orchard.Recovery.V2.primitives
        (a.materialize edge.source.raw) row.note ∧
      edge.result.completion.orchardRecovered[i]? = some (row.note.project i) ∧
      (edge.result.receipts[index]?.bind (fun receipt => receipt.orchardPlaintexts[i]?)) = some row.note.plaintext ∧
      row.note.plaintext.size = 564 ∧ row.note.memo.size = 512 ∧ (row.note.project i).plaintextVersion = 2 := by
  obtain ⟨first, last, row, wire, bytes, present, ordinal, same, _, _, related, output, plaintext, full, memo, version⟩ :=
    installed.source.occurrence_at original hit
  refine ⟨first, last, row, wire, bytes, present, ordinal, same, related, installed.outputs.symm ▸ output,
    ?_, full, memo, version⟩
  simpa [installed.receipt] using plaintext

/-- A fresh proof belongs to an edge in the actual published path. Rewind
does not identify or substitute edges by a raw digest or recovered value. -/
theorem Suffix.localOrchard {p state authorization base fresh tip}
    (suffix : Suffix base fresh tip)
    (checked : ∀ edge ∈ fresh, LocalStateObserved p state authorization edge)
    {edge : Edge} (member : edge ∈ fresh) {index : Nat} {job : Job}
    (scheduled : (authorization.jobs edge.result.checked.scope)[index]? = some job)
    (selected : state.owner job.kind = .orchardRecovery) :
    edge ∈ tip.records ∧ ∃ w, OrchardInstallation edge.result index job w ∧
      MixedBlockValidation.PreparedSource p.sha p.blake edge.before
        ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope := by
  have retained {base edges tip} (h : Suffix base edges tip) :
      ∀ {e}, e ∈ edges → e ∈ tip.records := by
    induction h with
    | here => simp
    | next _ ih =>
      intro e present
      rcases List.mem_append.mp present with earlier | last
      · exact List.mem_cons_of_mem _ (ih earlier)
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp last))
  exact ⟨retained suffix member, (checked edge member).orchard scheduled selected⟩

end Zcash.Chain.Historical.Branch
