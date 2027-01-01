module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubPublication
import all Zcash.Experimental.NU8.Selection.BatchPublication
import all Zcash.Runtime.NU8PedersenHistorical
public import Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Experimental.NU8.Selection.Path
import all Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalWork
import all Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalReplay
import all Zcash.Runtime.NU8LocalActionPublication
public import Zcash.Runtime.NU8LocalActionPublication
public import Zcash.Runtime.NU8HistoricalStagedIO
public import Zcash.Runtime.Historical.LocalActionIO
import Zcash.Runtime.Historical.SelectedExchanges
import Zcash.Primitives.Blake2b256.Proofs
public import Zcash.Experimental.NU8.Acceptance.Lifecycle.Path
public import Zcash.Experimental.NU8.Selection.LiveBook

public section
namespace Zcash.Runtime.NU8LocalAction

open Lean Zcash.Runtime.Historical
open Zcash.Experimental.NU8 Acceptance Selection Parallel.SpendBatch
open Zcash.Chain.Historical
open Zcash.Validation.Historical

abbrev selectedMeaning (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning) :=
  ActionLocal.meaning check p.localSapling m

/-- The tree realization used by the selected historical worker; it does not
choose the receipt or authorization schedule. -/
def historicalTrees (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (pedersen : Bool)
    (action sapling : Option (IO.Ref (Array Json))) :=
  NU8PedersenHistorical.selectedTrees memo pedersen action sapling

/-- The non-injected selector used by the production worker. The one policy
also controls historical replacement checks. -/
def validators (old : BranchProbe.Providers) (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (traces : IO.Ref (Array Json)) (limit : Nat) : Validators IO :=
  NU8Selection.authorizedValidators old p (some check) traces id (fun _ => none) memo limit

private theorem modern_returned {old p check memo traces limit session q out}
    (ran : Returned ((validators old p check memo traces limit).modern session q) (.ok out)) :
    Returned (selectedActionAttempt p check session traces q) (.ok out) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold validators NU8Selection.authorizedValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ limit
  · simp only [cap,↓reduceIte] at ran
    cases ran
  · simp only [cap,↓reduceIte] at ran
    obtain ⟨u,worker⟩ := NU8RedJubjub.default_modern_at ran
    exact ⟨s,u,worker⟩

private theorem historical_returned {old p check memo traces limit session c x ok}
    (ran : Returned ((validators old p check memo traces limit).historical session c x) (.ok ok)) :
    NU8PedersenHistorical.HistoricalReturn old p memo limit (some ⟨.fullLocal,check⟩) ok :=
  NU8PedersenHistorical.historical_returned
    (check := fun p session log exchange => NU8Acceptance.attemptAuthorized p (some check) session log exchange)
    (actions := some ⟨.fullLocal,check⟩) ran

/-- The selector used by the live command: attempt records are streamed to the
command's spool, without constructing legacy attempt JSON documents. -/
def recordedValidators (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (check : NU8Acceptance.ActionCheck) (memo : Option (IO.Ref ProtocolSinsemilla.Memo))
    (attempts : Report.Attempts) (limit : Nat) : Validators IO :=
  NU8Selection.observedValidators old p (some check) attempts id (fun _ => none) memo limit

theorem recorded_historical_returned {old p check memo attempts limit session c x ok}
    (ran : Returned ((recordedValidators old p check memo attempts limit).historical session c x) (.ok ok)) :
    NU8PedersenHistorical.HistoricalReturn old p memo limit (some ⟨.fullLocal,check⟩) ok :=
  NU8PedersenHistorical.recorded_historical_returned (action := some check) ran
/-- A successful report splice returns the same result as its one entered
worker. Recover the selected authorization mode from that worker, not from
the spool, and do not replay the owner call. -/
theorem recorded_modern_readback {old p check memo attempts limit session q out}
    (ran : Returned ((recordedValidators old p check memo attempts limit).modern session q) (.ok out)) :
    SelectedReturn p check session q out := by
  obtain ⟨s,t,ran⟩ := ran
  unfold recordedValidators NU8Selection.observedValidators at ran
  dsimp only at ran
  have withinBudget : ¬ q.input.job ≥ limit := by
    intro cap
    simp only [cap,↓reduceIte] at ran
    cases ran
  simp only [withinBudget,↓reduceIte] at ran
  obtain ⟨pair,_,prepared,ran⟩ := returned_bind ran
  unfold NU8Selection.observedModernPrepare at prepared
  obtain ⟨traces,_,_,prepared⟩ := returned_bind prepared
  obtain ⟨extra,_,_,prepared⟩ := returned_bind prepared
  obtain ⟨result,done,entered,prepared⟩ := returned_bind prepared
  obtain ⟨_,_,_,prepared⟩ := returned_bind prepared
  obtain ⟨_,_,_,prepared⟩ := returned_bind prepared
  have paired := (EST.Out.ok.inj prepared).1
  subst pair
  obtain ⟨saved,_,_,ran⟩ := returned_bind ran
  cases saved
  · obtain ⟨_,_,_,ran⟩ := returned_bind ran
    cases ran
  · cases ran
    unfold NU8Selection.validators at entered
    dsimp only at entered
    simp only [withinBudget,↓reduceIte] at entered
    obtain ⟨_,worker⟩ := NU8RedJubjub.default_modern_at entered
    exact selected_record_readback (traces := traces) (emit := fun record => do
      extra.set record.extra
      traces.modify (·.push record.fields)) ⟨_,_,worker⟩

/-- Interpret the reached historical exchanges for the configured route.
The selected state producer does not acquire the compatibility backends. -/
structure HistoricalPublicationLaws (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (check : NU8Acceptance.ActionCheck) (m : Meaning) (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) : Prop where
  compatibility : old.execution = none → ∀ action sapling,
    BranchProbe.LocalIOExchanges (Selection.primitives (selectedMeaning p check m))
      {old with localSapling := p.localSapling} (historicalTrees memo p.localPedersen action sapling) .fullLocal
  selected : ∀ {config}, old.execution = some config →
    BranchProbe.LocalIOExchanges (Selection.primitives (selectedMeaning p check m)) old id .fullLocal
  keys : old.execution.isSome = true → old.localSapling = p.localSapling

/-- The selected historical producer interprets its own SHA, BLAKE, and tree
replies. No native exchange or compatibility monitor is needed. -/
theorem HistoricalPublicationLaws.localExecution {old p check m memo config}
    (mode : old.execution = some config) (concrete : old.localHash = true)
    (keys : old.localSapling = p.localSapling) (sha : m.sha = Zcash.Primitives.Sha256.hash)
    (note : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree)
    (sapling : m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree) :
    HistoricalPublicationLaws old p check m memo := by
  refine ⟨fun absent => ?_, fun chosen => ?_, fun _ => keys⟩
  · cases absent.symm.trans mode
  · exact BranchProbe.selectedExchanges chosen concrete sha
      (by funext person bytes; exact (Zcash.Primitives.Blake2b256.hash_eq_model person bytes).symm) note sapling

structure PublicationLaws (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (check : NU8Acceptance.ActionCheck) (m : Meaning) (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) : Prop where
  modern : Exchanges p check m
  historical : HistoricalPublicationLaws old p check m memo

theorem HistoricalPublicationLaws.completed {old p check memo m limit c x} {ok : Branch.Checked c x}
    (laws : HistoricalPublicationLaws old p check m memo)
    (seen : NU8PedersenHistorical.HistoricalReturn old p memo limit (some ⟨.fullLocal,check⟩) ok) :
    ∃ (out : Ironwood.Finished check) (same : out.result = ok.result),
      ok.localAuthorization = same ▸ out.sapling ∧ ok.localAction = same ▸ out.action.map (⟨check, ·⟩) ∧
        out.Completed .fullLocal p.localSapling m.sha (Selection.primitives m).blake m.sinsemilla m.pedersen
          c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt := by
  cases seen with
  | compatibility mode a s ran =>
    obtain ⟨out,same,sapling,action,done,_⟩ :=
      BranchProbe.attemptWithLocalAction_completed (laws.compatibility mode a s) ran
    exact ⟨out,same,sapling,action,done⟩
  | selected mode ran =>
    obtain ⟨out,same,sapling,action,done,_⟩ :=
      BranchProbe.attemptWithLocalAction_completed (laws.selected mode) ran
    rw [laws.keys (by simp [mode])] at done
    exact ⟨out,same,sapling,action,done⟩

/-- Retained prior edges have their original provenance. A historical root
can contain an earlier native prefix; it is not labelled as full-local. -/
structure HistoryRoot (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (path : Branch.Path) : Prop where
  history : Branch.RetainedProofs (Selection.primitives (selectedMeaning p check m)) check .fullLocal p.localSapling path
  sapling : SaplingTreeValidation.InitialRootAgreement m.pedersen path.state.profile
  actions : NoteTreeValidation.InitialRootAgreement m.sinsemilla

private theorem HistoryRoot.activated {p check m path} (h : HistoryRoot p check m path)
    (lane : route ⟨path,[]⟩ = .ok .activation) : Fidelity (selectedMeaning p check m) (embed path.state) := by
  obtain ⟨sapling,_,hs⟩ := h.history.saplingTree h.sapling
  obtain ⟨orchard,_,ho⟩ := (h.history.modernTrees h.actions .orchard).1
  obtain ⟨ironwood,_,hi⟩ := (h.history.modernTrees h.actions .ironwood).1
  obtain ⟨a,admissible,_,atCut | ⟨nonempty,_⟩⟩ := route_new (.inl lane)
  · have cut : ActivationCut (embed path.state) := by
      change path.state.profile.consensus.activations.nu8 = some (path.state.height + 1)
      exact admissible.2.1.1.trans (congrArg some atCut.2.1.symm)
    have configured : Configured (embed path.state) := by
      unfold Configured
      change (embed path.state).profile.consensus.activations.nu8 = some _ at cut
      rw [cut]
      exact (Deployment.enabled_iff ..).mpr (atCut.2.1.symm ▸ admissible)
    obtain ⟨_,window⟩ := cut.historicalWindow configured
    exact ⟨⟨sapling,orchard,ironwood⟩,hs,ho,hi,
      History.historical_prefix_represented (s := embed path.state) (blocks := Branch.occurrences path)
        cut (Nat.succ_pos _) (Nat.lt_succ_self _) (Nat.le_refl _) window h.history.history⟩
  · exact (nonempty rfl).elim

/-- Every stored step is the actual returned edge of its own attempt. Trace
allocations and per-command horizons are not part of retained identity. -/
inductive Issued (old : BranchProbe.Providers) (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (root : Branch.Path) (session : Nat) : Selection.Path → Prop where
  | start : Issued old p check memo root session ⟨⟨root,[]⟩,[]⟩
  | next {path generation x traces limit} (prior : Issued old p check memo root session path)
      (ok : Selection.Checked ⟨path,generation,session⟩ x)
      (seen : ObservedEdge (validators old p check memo traces limit) ⟨path,generation,session⟩ x ok.image) :
      Issued old p check memo root session (Selection.install ok).active
  | recorded {path generation x attempts limit} (prior : Issued old p check memo root session path)
      (ok : Selection.Checked ⟨path,generation,session⟩ x)
      (seen : ObservedEdge (recordedValidators old p check memo attempts limit) ⟨path,generation,session⟩ x ok.image) :
      Issued old p check memo root session (Selection.install ok).active

private theorem Issued.rewind {old p check memo root session path generation handles base}
    (h : Issued old p check memo root session path)
    (cut : Selection.rewind session generation path handles = .ok base) : Issued old p check memo root session base := by
  induction handles generalizing path with
  | nil =>
    simp only [Selection.rewind,Zcash.Chain.Retained.rewind,Except.ok.injEq] at cut
    exact cut ▸ h
  | cons key rest ih =>
    cases h with
    | start => simp [Selection.rewind,Zcash.Chain.Retained.rewind,pop] at cut
    | @next path g x _ _ prior ok checked | @recorded path g x _ _ prior ok checked =>
      by_cases good : g < generation ∧ x.rank = key
      · exact ih prior (by simpa [Selection.rewind,Zcash.Chain.Retained.rewind,pop,Selection.install,before,good] using cut)
      · simp [Selection.rewind,Zcash.Chain.Retained.rewind,pop,Selection.install,before,good] at cut

private theorem Issued.replayed {old p check memo root first xs next traces limit}
    (ran : Replayed (@Selection.install)
      (fun c x out => ObservedEdge (validators old p check memo traces limit) c x out.image) first xs next)
    (basePath : Issued old p check memo root first.session first.active) :
    Issued old p check memo root first.session next.active := by
  induction ran with
  | nil => exact basePath
  | cons ok edge _ ih => exact ih (.next basePath ok edge)

private theorem Issued.replayed_recorded {old p check memo root first xs next attempts limit}
    (ran : Replayed (@Selection.install)
      (fun c x out => ObservedEdge (recordedValidators old p check memo attempts limit) c x out.image) first xs next)
    (basePath : Issued old p check memo root first.session first.active) :
    Issued old p check memo root first.session next.active := by
  induction ran with
  | nil => exact basePath
  | cons ok edge _ ih => exact ih (.recorded basePath ok edge)

/-- Historical provenance, actual per-edge Action and selected Sapling
inventories, and the connected modern trace of one image. No evidence is
transported from another tip. -/
structure ImageFacts (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (session : Nat) (image : Image) : Prop where
  past : HistoryRoot p check m image.past
  activation : image.recent ≠ [] → Fidelity (selectedMeaning p check m) (embed image.past.state)
  active : Active (selectedMeaning p check m) image.past image.suffix
  installed : ∀ edge ∈ image.recent, Fidelity (selectedMeaning p check m) edge.before.view →
    Installed p check m session edge.checked

private theorem ImageFacts.total {p check m session i} (h : ImageFacts p check m session i) :
    SourceTotal i.past (i.recent.map RetainedCore.Edge.source) i.work := by
  have base := h.past.history.work
  by_cases empty : i.recent = []
  · simpa only [Image.work,Image.phase,empty,List.map_nil] using SourceTotal.base base
  · rw [work_view]
    exact (SaplingLifecycle.suffixTotal base (h.activation empty) h.active).1

private theorem paired_history {m past suffix} (start : Fidelity m (embed past.state))
    (active : Active m past suffix) :
    ∃ xs, Chain m (embed past.state) xs suffix.state.view ∧
      xs.map (fun x => (x.request,x.child)) = suffix.records.map
        (fun e => (scope e.before.view e.issued e.source,e.checked.after)) := by
  induction active with
  | root atStart =>
    unfold Root at atStart
    subst_vars
    exact ⟨[],.origin,rfl⟩
  | next _ _ sound ih =>
    obtain ⟨xs,trace,order⟩ := ih
    obtain ⟨_,_,_,_,_,_,_,step⟩ := sound (trace.fidelity start)
    exact ⟨_,.next trace step,congrArg (_ :: ·) order⟩

/-- Read both inventories at an arbitrary ordinal of the actual retained image,
including a non-tip edge. The earlier modern chain is the connected tail of
that image. -/
theorem ImageFacts.edge {p check m session i n edge} (h : ImageFacts p check m session i)
    (hit : i.recent[n]? = some edge) :
    ∃ recent, Lifecycle.BranchParent (selectedMeaning p check m) i.past recent edge.before.view ∧
      recent.map (fun x => (x.request,x.child)) = (i.recent.drop (n+1)).map
        (fun e => (scope e.before.view e.issued e.source,e.checked.after)) ∧
      Installed p check m session edge.checked := by
  have nonempty : i.recent ≠ [] := by intro nil; simp [nil] at hit
  have start := h.activation nonempty
  obtain ⟨_,chain,pairs⟩ := paired_history start h.active
  obtain ⟨earlier,parent,tail⟩ := Lifecycle.branchParentPaired
    (Lifecycle.Prefix.ofRetained h.past.history h.past.actions) start chain pairs hit
  exact ⟨earlier,parent,tail,h.installed edge (List.mem_of_getElem? hit) (parent.chain.fidelity start)⟩

private theorem ImageFacts.advance {old p check memo m path session x} {v : Validators IO} {limit : Nat}
    (laws : PublicationLaws old p check m memo)
    (historical : ∀ {session c x ok}, Returned (v.historical session c x) (.ok ok) →
      NU8PedersenHistorical.HistoricalReturn old p memo limit (some ⟨.fullLocal,check⟩) ok)
    (modern : ∀ {session q out}, Returned (v.modern session q) (.ok out) → SelectedReturn p check session q out)
    {generation} {ok : Selection.Checked ⟨path,generation,session⟩ x}
    (edge : ObservedEdge v ⟨path,generation,session⟩ x ok.image)
    (before : ¬ TranscriptBad path.image.batch → ImageFacts p check m session path.image)
    (safe : ¬ TranscriptBad ok.image.batch) : ImageFacts p check m session ok.image := by
  have step : Replayed (@Selection.install) (fun c x out => ObservedEdge v c x out.image)
      ⟨path,generation,session⟩ [x] (Selection.install ok) := .cons ok edge .nil
  have prior := before (fun ⟨o,seen,bad⟩ => safe ⟨o,step.batch_mono seen,bad⟩)
  generalize ok.image = after at edge safe ⊢
  cases edge with
  | historical out _ returned =>
    obtain ⟨accepted,same,_,_,done⟩ := laws.historical.completed (historical returned)
    have history : Branch.RetainedProofs (Selection.primitives (selectedMeaning p check m)) check
        .fullLocal p.localSapling (Branch.install out).active :=
      .step prior.past.history ⟨accepted,same,done⟩
    have profile : out.result.after.profile = path.image.past.state.profile := by
      obtain ⟨_,_,_,_,_,_,_,_,_,effects,_⟩ := done.source.transition
      exact (congrArg (·.after.profile) same).symm.trans
        (effects.1.trans (congrArg (·.profile) done.source.preparation.binding.1))
    exact ⟨⟨history,by rw [show (Branch.install out).active.state.profile = _ from profile]; exact prior.past.sapling,
      prior.past.actions⟩,by simp,.root rfl,by simp⟩
  | modern out lane _ returned =>
    have outside : ¬ TranscriptBad out.batch := fun ⟨o,seen,bad⟩ => safe ⟨o,List.mem_append_left _ seen,bad⟩
    have installed := fun prior => (modern returned).installed laws.modern prior outside
    refine ⟨prior.past,fun _ => ?_,.next prior.active out (fun before => ?_),?_⟩
    · rcases (route_new lane).choose_spec.2.2 with ⟨empty,_,activation⟩ | ⟨active,_⟩
      · apply prior.past.activated
        change route path.image = .ok .activation at activation
        simpa only [← empty] using activation
      · exact prior.activation active
    · obtain ⟨b,c,w,r,a,trees,mmr,transition,_,_,_⟩ := installed before
      exact ⟨b,c,w,r,a,trees,mmr,transition⟩
    · intro found member before
      rcases List.mem_cons.mp member with rfl | earlier
      · exact installed before
      · exact prior.installed found earlier before

theorem Issued.inventory {old p check memo root session path m}
    (h : Issued old p check memo root session path) (laws : PublicationLaws old p check m memo)
    (initial : HistoryRoot p check m root) (safe : ¬ TranscriptBad path.image.batch) :
    ImageFacts p check m session path.image := by
  induction h with
  | start => exact ⟨initial,by simp,.root rfl,by simp⟩
  | @next path g x traces limit _ ok edge ih =>
    exact ImageFacts.advance laws historical_returned (fun ran => selected_readback (modern_returned ran))
      edge ih safe
  | @recorded path g x attempts limit _ ok edge ih =>
    exact ImageFacts.advance laws recorded_historical_returned recorded_modern_readback edge ih safe

private theorem publication_inventory {old p check m memo root v book key result}
    (laws : PublicationLaws old p check m memo) (initial : HistoryRoot p check m root)
    (current : Issued old p check memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ eligible book, Issued old p check memo root book.current.session t.path)
    (ran : Returned (publishM v book key) result)
    (replay : ∀ {first xs next}, Replayed (@Selection.install)
      (fun c x out => ObservedEdge v c x out.image) first xs next →
      Issued old p check memo root first.session first.active →
      Issued old p check memo root first.session next.active)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      ImageFacts p check m book.current.session result.book.current.active.image ∧
      ∀ t ∈ eligible book, ImageFacts p check m book.current.session t.path.image := by
  obtain ⟨_,_,ran⟩ := ran
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := publishIO ran success
  have actual : Issued old p check memo root book.current.session result.book.current.active := by
    have fresh := replay replayed (current.rewind cut)
    rw [installed]; split <;> exact fresh
  have outside {i : Image} (sub : i.batchEntries ⊆ LiveBook.entries book result) : ¬ TranscriptBad i.batch := by
    rw [← i.batchEntries_exact]
    rintro ⟨o,seen,bad⟩
    obtain ⟨entry,present,rfl⟩ := List.mem_map.mp seen
    exact safe ⟨_,List.mem_map_of_mem (sub present),bad⟩
  have eligibleFacts : ∀ t ∈ eligible book, ImageFacts p check m book.current.session t.path.image := by
    intro t mem
    exact (candidates t mem).inventory laws initial
      (outside fun _ seen => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,mem,seen⟩))
  exact ⟨tip,SaplingLifecycle.greatestOfNomination selected (fun t mem => (eligibleFacts t mem).total),keyEq,agrees,
    actual.inventory laws initial (outside fun _ seen => List.mem_append_left _ seen),eligibleFacts⟩

/-- Interpret the published path and each eligible contender under the exact
retained observations, not just the winner's. -/
theorem selected_publication {old p check m memo root traces limit book key result}
    (laws : PublicationLaws old p check m memo) (initial : HistoryRoot p check m root)
    (current : Issued old p check memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ eligible book, Issued old p check memo root book.current.session t.path)
    (ran : Returned (publishM (validators old p check memo traces limit) book key) result)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      ImageFacts p check m book.current.session result.book.current.active.image ∧
      ∀ t ∈ eligible book, ImageFacts p check m book.current.session t.path.image :=
  publication_inventory laws initial current candidates ran Issued.replayed success safe

/-- Publication through the live record spool proves the same source
installation and conditional accounting on the actual retained branches. -/
theorem recorded_publication {old p check m memo root attempts limit book key result}
    (laws : PublicationLaws old p check m memo) (initial : HistoryRoot p check m root)
    (current : Issued old p check memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ eligible book, Issued old p check memo root book.current.session t.path)
    (ran : Returned (publishM (recordedValidators old p check memo attempts limit) book key) result)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      ImageFacts p check m book.current.session result.book.current.active.image ∧
      ∀ t ∈ eligible book, ImageFacts p check m book.current.session t.path.image :=
  publication_inventory laws initial current candidates ran Issued.replayed_recorded success safe

end Zcash.Runtime.NU8LocalAction
