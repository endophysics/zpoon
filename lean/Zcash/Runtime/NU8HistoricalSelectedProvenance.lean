module

public import Zcash.Runtime.NU8HistoricalPrefixAttemptCapacity
public import Zcash.Runtime.NU8CapacityOrigins
public import Zcash.Runtime.NU8HistoricalVMService
public import Zcash.Chain.Historical.UtxoSpendable
import all Zcash.Runtime.NU8HistoricalAttemptAuthorize
import all Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Zcash.Validation.Historical Zcash.Primitives
open Zcash.Chain.Historical Zcash.Runtime.NU8Prefix Zcash.Runtime.Historical
open UtxoProvenance

open Lean NU8HistoricalCapture in
/-- The startup defaults keep every residual JoinSplit row. Once the
allocations and Script source turns are available on those original rows,
there is no separate normalization-success premise. -/
theorem HistoricalAuthorizeTurns.native {m} {p : BranchProbe.Providers} {mode} {b : Branch.Backend BranchProbe.Transport}
    {raw scope rows} {live : World → Prop} {s post}
    (proofs : p.proofs.enabled = false) (signature : p.joinSplitSignatures = none)
    (allocate : At p.note.allocateJob s fun note t => live t ∧ ∃ job, note = .ok job ∧
      At p.sapling.allocateJob t fun sapling u => sapling = .ok job ∧ live u ∧
        HistoricalCaptureTurns m p b.job raw scope rows (historicalJobs p mode scope) live u
          (fun script cells v => At (IO.mkRef (#[] : Array Json) : IO (IO.Ref (Array Json))) v (fun rounds z =>
            live z ∧ Preserves cells.Holds v z ∧
              post (historicalExchanges p b.blake job script script.receipts rounds) script cells z))) :
    HistoricalAuthorizeTurns m p mode b raw scope rows live s post := by
  refine ⟨rows,?_,allocate⟩
  unfold HistoricalNormalizationSource
  rw [signature]
  exact ⟨rows,.native proofs rows,.native rows⟩

/-- The selected prefix needs no relabelling as native `ExecutionHistory`.
Every live creation either survived the last block or was admitted by it. -/
structure SpendableParent (state : State) : Prop where
  invariant : StateInvariant state
  inventory : ∃ events, Inventory events state.utxos ∧
    ∀ origin, Live events origin → SourceSpendable origin.coin.output

theorem SpendableParent.genesis {profile block receipt state}
    (initialized : initializeGenesis profile block receipt = .ok state) : SpendableParent state :=
  ⟨initializeGenesis_stateInvariant _ _ _ _ initialized,
   [],genesis_inventory (initializeGenesis_success_origin _ _ _ _ initialized),by intro _ live; cases live⟩

theorem SpendableParent.step {m : Acceptance.Meaning} {mode g parent localSprout} {raw : Branch.Input}
    {result : MixedBlockValidation.Accepted}
    (previous : SpendableParent parent)
    (admission : MixedBlockValidation.prepare m.sha Blake2b256.Model.hash parent
      ⟨raw.raw,0,raw.raw.size⟩ raw.receivedAt = .ok result.checked.scope)
    (source : Selection.HistoricalSource mode m ⟨g,raw,parent,result⟩ localSprout) :
    SpendableParent result.after := by
  obtain ⟨sprout,_,finished⟩ := source.finishSteps
  obtain ⟨_,_,_,_,_,_,_,accepted⟩ := MixedBlockValidation.finishFor_success_steps _ _ _ _ _ finished
  have prepared := MixedBlockValidation.prepare_success_preparation _ _ _ _ _ _ admission
  have next := acceptPrepared_preserves_stateInvariant _ _ _ _ _ _ previous.invariant prepared accepted
  obtain ⟨events,inventory,spendable⟩ := previous.inventory
  obtain ⟨⟨final,contexts,trace,table,_⟩,_⟩ := prepare_history_trace previous.invariant inventory prepared
  have same := (acceptPrepared_success_state_effects _ _ _ accepted).2.1
  refine ⟨next,final,?_,?_⟩
  · rw [same]; exact table
  · intro origin live
    obtain inherited | ⟨_,_,_,created⟩ := trace.live_origin live
    · exact spendable _ inherited
    · exact created.fields.2.1

/-- Supply the resolved Script trace from the selected parent and this
candidate's pure input facts. No native-only ancestry or unproved bound on
previous-output scripts is required. -/
theorem SpendableParent.contexts {sha s raw now scope} (previous : SpendableParent s)
    (facts : HistoricalPrepare.Inputs sha s ⟨raw,0,raw.size⟩ now scope) :
    ∃ events, PreparedTrace events scope.prepared.before scope.commitments.projection.block scope.prepared ∧
      ∀ origin, Live events origin → SourceSpendable origin.coin.output := by
  obtain ⟨events,inventory,spendable⟩ := previous.inventory
  have prepared := MixedBlockValidation.prepare_success_preparation _ _ _ _ _ _ facts.prepare
  have binding := (prepareBlock_success_binding _ _ _ _ prepared).1
  rw [binding]
  exact ⟨events,(prepare_history_trace previous.invariant inventory prepared).1,spendable⟩

open Zcash.Primitives.Historical in
/-- Construct the VM source for a selected input from its evaluation, exact
coin and reached signing messages. The block, shape and provenance come
from the same prepared scope. -/
theorem SpendableParent.vmSource {sha s raw now scope prim job j tx input wire coin events}
    (previous : SpendableParent s) (facts : HistoricalPrepare.Inputs sha s ⟨raw,0,raw.size⟩ now scope)
    (selected : ScriptExecution.selected scope.commitments.projection scope.prepared j = some tx)
    (evaluation : ScriptExecution.InputSource Blake2b256.Model.hash prim tx j.previousOutputs input wire coin events)
    (context : scope.prepared.scriptContexts[j.txIndex]? = some j.previousOutputs)
    (jobBound : job < 2 ^ 64) (heightBound : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (owner : j.profileSha256 = Protocol.hexOfBytes profile.val) :
    NU8HistoricalVMService.Source sha raw scope.commitments.projection scope.prepared prim job j tx input wire coin
      events (.ok ()) := by
  have source := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ facts.prepare
  exact ⟨source.commitments.projection,source.admission.shape,selected,evaluation.selected,evaluation.spent,
    evaluation.evaluated,evaluation.primitive,evaluation.message,previous.contexts facts,context,
    jobBound,heightBound,profile,owner⟩

/-- Construct the file contract by induction on the already reached prefix.
The current line can use the spendability established by *earlier* attempts.
It is never required to supply a service on a different UTXO table. -/
theorem HistoricalPrefixFile.ofSpendable {m} {setup : ReplaySetup} {file use actions lines}
    {live : Nat → World → Prop} {initial}
    (genesis : SpendableParent setup.initial) (opened : live 0 initial)
    (read : ∀ c s, HistoricalPrefixReached setup file use actions lines initial c s →
      c.generation < setup.last → live c.generation s →
      At file.getLine s (fun row t => row = lines (c.generation + 1) ∧ live (c.generation + 1) t))
    (admit : ∀ c s t, HistoricalPrefixReached setup file use actions lines initial c s →
      SpendableParent c.active.state → c.generation < setup.last → live c.generation s →
      live (c.generation + 1) t → file.getLine s = .ok (lines (c.generation + 1)) t →
      ∃ x, decodeReplayAdvance setup.providers (c.generation + 1) c.generation (lines (c.generation + 1)) = .ok x ∧
        HistoricalAttemptPrefixSupply m live setup.providers use actions c x t)
    (eof : ∀ c s, HistoricalPrefixReached setup file use actions lines initial c s →
      c.generation = setup.last → live setup.last s →
      At file.getLine s (fun row t => row.isEmpty = true ∧ live setup.last t)) :
    HistoricalPrefixFile setup file use actions lines live (HistoricalAttemptPrefixSupply m live) initial := by
  have prefixLive : ∀ c s, HistoricalPrefixReached setup file use actions lines initial c s →
      live c.generation s ∧ SpendableParent c.active.state := by
    intro c s path
    induction path with
    | initial => exact ⟨opened,genesis⟩
    | @next c s t u x ok prior room got decoded ran ih =>
      obtain ⟨_,_,returned,rfl,ready⟩ := read c s prior room ih.1
      cases (EST.Out.ok.inj (returned.symm.trans got)).2
      obtain ⟨candidate,chosen,service⟩ := admit c s _ prior ih.2 room ih.1 ready returned
      cases Except.ok.inj (chosen.symm.trans decoded)
      obtain ⟨_,_,complete,hs,checked,rfl,_,edge,prepared,job,noteJob,sprout,picked,computed⟩ :=
        service.run (Nat.lt_succ_self _) ready
      obtain ⟨resultEq,rfl⟩ := EST.Out.ok.inj (complete.symm.trans ran)
      cases Except.ok.inj resultEq
      exact ⟨hs,ih.2.step (g := c.generation + 1) (raw := x.source) (result := ok.result)
        prepared (.selected edge picked computed)⟩
  exact ⟨read,fun c s t path => admit c s t path (prefixLive c s path).2,eof⟩

/-- Each history leaf names the exact original retained occurrence. -/
def historicalOccurrence (edge : Branch.Edge) : CheckedHistory.AcceptedOccurrence :=
  ⟨edge.source.raw, edge.result.commitments.projection.block, edge.before.height + 1,
    CheckedHistory.PoolRoots.ofState edge.after⟩

/-- UTXO and MMR provenance over the same reached prefix, without a native
receipt interpretation at genesis or in any reached epoch. -/
structure SelectedPrefixParent (path : Branch.Path) : Prop where
  spendable : SpendableParent path.state
  history : CheckedHistory.HistoryOf Blake2b256.Model.hash
    (path.records.reverse.map historicalOccurrence) path.state

theorem SelectedPrefixParent.rawGenesis {profile raw state}
    (checked : LocalHeader.initializeGenesis profile raw = .ok state) :
    SelectedPrefixParent ⟨state, []⟩ := by
  have initialized := LocalHeader.initializeGenesis_branchHistory checked
    Zcash.Primitives.Sinsemilla.tree Zcash.Primitives.Pedersen.Protocol.tree
  cases initialized with
  | genesis checked => exact ⟨SpendableParent.genesis checked, CheckedHistory.initialize_history checked⟩

theorem SelectedPrefixParent.step {m : Acceptance.Meaning} {mode localSprout g parent} {raw : Branch.Input}
    {result : MixedBlockValidation.Accepted}
    (previous : SelectedPrefixParent parent)
    (admission : MixedBlockValidation.prepare m.sha Blake2b256.Model.hash parent.state
      ⟨raw.raw,0,raw.raw.size⟩ raw.receivedAt = .ok result.checked.scope)
    (source : Selection.HistoricalSource mode m ⟨g,raw,parent.state,result⟩ localSprout) :
    SelectedPrefixParent ⟨result.after,⟨g,raw,parent.state,result⟩ :: parent.records⟩ := by
  obtain ⟨_,_,finished⟩ := source.finishSteps
  have prepared := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ admission
  have history := MixedBlockValidation.finishFor_success_history mode m.sha Blake2b256.Model.hash parent.state
    ⟨raw.raw,0,raw.raw.size⟩ raw.receivedAt result.checked.scope result.receipts result
    (parent.records.reverse.map historicalOccurrence) prepared previous.history finished
  exact ⟨previous.spendable.step admission source,
    by simpa [historicalOccurrence, Branch.Edge.after, List.reverse_cons, List.map_append] using history⟩

theorem HistoricalPrefixReached.selectedParent {m setup file use actions lines live start c s}
    (files : HistoricalPrefixFile setup file use actions lines live (HistoricalAttemptPrefixSupply m live) start)
    (root : SelectedPrefixParent ⟨setup.initial, []⟩) (opened : live 0 start)
    (reached : HistoricalPrefixReached setup file use actions lines start c s) :
    live c.generation s ∧ SelectedPrefixParent c.active := by
  induction reached with
  | initial => exact ⟨opened,root⟩
  | @next c s t u x ok prior room got decoded ran ih =>
    obtain ⟨_,_,returned,rfl,ready⟩ := files.read c s prior room ih.1
    cases (EST.Out.ok.inj (returned.symm.trans got)).2
    obtain ⟨candidate,chosen,service⟩ := files.admit c s _ prior room ih.1 ready returned
    cases Except.ok.inj (chosen.symm.trans decoded)
    obtain ⟨_,_,computed,hs,checked,rfl,_,edge,prepared,job,noteJob,sprout,picked,finished⟩ :=
      service.run (Nat.lt_succ_self _) ready
    obtain ⟨resultEq,rfl⟩ := EST.Out.ok.inj (computed.symm.trans ran)
    cases Except.ok.inj resultEq
    exact ⟨hs,ih.2.step (g := c.generation + 1) (raw := x.source) (result := ok.result)
      prepared (.selected edge picked finished)⟩

/-- The selected file worker returns a replay rooted in the original genesis
buffer with the exact installed UTXO and history provenance. EOF does not
replace the reached parent or its source inventory. -/
theorem replayFile_raw_complete {m setup file actions lines live s profileBytes raw overlay cut}
    (genesis : RawGenesisSetup profileBytes raw overlay cut setup)
    (files : HistoricalPrefixFile setup file id actions lines live (HistoricalAttemptPrefixSupply m live) s)
    (opened : live 0 s) :
    At (replayFile setup file id actions) s (fun r t => live setup.last t ∧
      HistoricalReplay m (historicalReceiptMode setup.providers actions) setup lines r ∧
      LocalHeader.GenesisSource setup.deployment raw r.initial ∧ SelectedPrefixParent r.controller.active) := by
  have shape := genesis.coordinates
  refine (replayFile_reached_complete shape.1 shape.2 files (historical_attempt_prefix_delivery m live) opened).weaken ?_
  rintro r _ ⟨liveOut, replay, beforeEOF, reached, _⟩
  exact ⟨liveOut,replay,replay.initial.symm ▸ genesis.genesis,
    (reached.selectedParent files (.rawGenesis genesis.initialized) opened).2⟩

end Zcash.Runtime.NU8Capacity
