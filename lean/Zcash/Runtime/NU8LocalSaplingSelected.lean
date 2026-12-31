module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubPublication
import all Zcash.Runtime.NU8OrdinaryReadback
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Selection.Path
import all Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalReplay
import all Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalInventory
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalActivation
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalInventory
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.LocalWork
public import Zcash.Runtime.NU8LocalSaplingOwner
public import Zcash.Runtime.NU8OrdinaryReadback
public import Zcash.Runtime.NU8StrictVerdicts

public section
namespace Zcash.Runtime.NU8LocalSapling

open Lean Zcash.Runtime.Historical
open Zcash.Experimental.NU8 Acceptance Selection SaplingLifecycle Parallel.SpendBatch
open Zcash.Validation.Historical
open NU8BatchPublication (BatchReadback WireReached Reached LocalSemantics selectedValidators selectedAttempt)

/-- Provider obligations do not prescribe any global mode for a mutable
batch owner. Only a selected opt-in arm uses the batch exchange laws. -/
structure SelectedExchanges (m : Meaning) (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys) : Prop where
  ordinary : Exchanges m p keys
  opted : ∀ h, p.batch = some h → ∀ session q out (a : BatchReadback p session h q out),
    ∀ s mode, NU8BatchOwner.mode h s = .ok (some mode) a.workerAt → LocalSemantics m a

/-- A deterministic record comes from the individual arm or the actual
strict calls of its own batch readback. A later call can use the same
handle in conditional mode without changing the evidence for this record. -/
inductive StrictReturn (p : NU8Acceptance.Providers) (session : Nat) {q : Scope} (out : Ready q) : Prop where
  | ordinary {traces} (ran : Returned (NU8BatchPublication.ordinaryAttempt p session traces q) (.ok out))
  | opted {h} (active : p.batch = some h) (a : BatchReadback p session h q out) (r : Reached a)
      (checks : ∀ (wire : WireReached p h a.configuration _ r.answers.shielded),
        NU8StrictVerdicts.StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual
          wire.wireAt wire.saplingGate)

theorem StrictReturn.empty {p session q} {out : Ready q} (strict : StrictReturn p session out) : out.batch = [] := by
  cases strict with
  | ordinary ran =>
    obtain ⟨_,_,executed⟩ := ran
    obtain ⟨record⟩ := NU8BatchPublication.ordinary_read executed
    simp [Ready.batch, record.deterministic, Assurance.batch, Assurance.individual]
  | opted _ _ r checks => exact NU8StrictVerdicts.strict_observations r checks

def StrictImage (p : NU8Acceptance.Providers) (session : Nat) (image : Image) : Prop :=
  ∀ edge ∈ image.recent, StrictReturn p session edge.checked

/-- The issued publication and all eligible contenders, not every past or
future use of their handle. No condition is imposed on an abandoned edge. -/
structure StrictPublication (p : NU8Acceptance.Providers) (book : Selection.Book) (result : Selection.Result) : Prop where
  current : StrictImage p book.current.session result.book.current.active.image
  eligible : ∀ t ∈ Selection.eligible book, StrictImage p book.current.session t.path.image

theorem StrictPublication.empty {p book result} (strict : StrictPublication p book result) :
    LiveBook.entries book result = [] := by
  have none {i : Image} (hi : StrictImage p book.current.session i) : i.batchEntries = [] := by
    refine List.map_eq_nil_iff.mp (show i.batchEntries.map OwnedEntry.observation = [] from ?_)
    rw [i.batchEntries_exact]
    exact List.flatMap_eq_nil_iff.mpr fun e mem => (hi e mem).empty
  rw [LiveBook.entries, none strict.current, List.nil_append]
  exact List.flatMap_eq_nil_iff.mpr fun t mem => none (strict.eligible t mem)

theorem StrictPublication.safe {p book result} (strict : StrictPublication p book result) :
    ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation) := by
  rw [strict.empty]
  rintro ⟨_,member,_⟩
  exact List.not_mem_nil member

/-- Read the mode actually obtained at entry, including an individual
attempt with a live batch owner. The installed state and Sapling inventory
are those of the selected return, not those of a comparison run. -/
theorem selected_installed {m p session keys traces q out}
    (localMode : p.localSapling = some keys) (laws : SelectedExchanges m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (selectedAttempt p session traces q) (.ok out))
    (outside : ¬ TranscriptBad out.batch) :
    SaplingLocal.Installed keys m q out ∧ ∀ e ∈ out.localSapling, e.owner.session = session := by
  obtain ⟨s,t,ran⟩ := ran
  rcases NU8BatchPublication.worker_readback_at ran with ⟨u,ordinary⟩ | ⟨h,mode,a,batch,entered,_,_⟩
  · obtain ⟨a⟩ := attempt_entered (session := session) (traces := traces) localMode ordinary
    exact ⟨attempt_installed (traces := traces) (session := session) localMode laws.ordinary prior ⟨u,t,ordinary⟩,
      ordinary_owners a⟩
  · exact ⟨a.installedLocal localMode prior (laws.opted h batch session q out a s mode entered) outside,
      batch_owners a localMode⟩

/-- The live attempt recorder preserves the same installed local Sapling
evidence in individual and owner-claimed batch modes. -/
theorem recorded_installed {m p session keys traces emit q out}
    (localMode : p.localSapling = some keys) (laws : SelectedExchanges m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (NU8BatchPublication.recordedAttempt p session traces emit none q) (.ok out))
    (outside : ¬ TranscriptBad out.batch) :
    SaplingLocal.Installed keys m q out ∧ ∀ e ∈ out.localSapling, e.owner.session = session := by
  obtain ⟨s,t,ran⟩ := ran
  rcases NU8BatchPublication.recorded_worker_readback_at ran with ⟨u,ordinary⟩ | ⟨h,mode,a,batch,entered,_,_,_⟩
  · obtain ⟨a⟩ := attempt_entered_record (session := session) (traces := traces)
      (record := some emit) localMode ordinary
    exact ⟨a.installed prior laws.ordinary, ordinary_owners a⟩
  · exact ⟨a.installedLocal localMode prior (laws.opted h batch session q out a s mode entered) outside,
      batch_owners a localMode⟩

theorem recorded_acceptance_installed {m p session keys attempts q out}
    (localMode : p.localSapling = some keys) (laws : SelectedExchanges m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (NU8BatchPublication.recordedAcceptanceCheck p none session attempts q) (.ok out))
    (outside : ¬ TranscriptBad out.batch) :
    SaplingLocal.Installed keys m q out ∧ ∀ e ∈ out.localSapling, e.owner.session = session := by
  obtain ⟨_,_,returned⟩ := NU8BatchPublication.recorded_acceptance_returned ran
  exact recorded_installed localMode laws prior returned outside

/-- The caller supplies the initial roots and configured exchanges, not the
fidelity of a later frontier. The historical replay derives that frontier. -/
structure PublicationLaws (m : Meaning) (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (keys : SaplingGroth16.Keys) : Prop where
  selected : p.localSapling = some keys
  actions : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree
  historical : NU8PedersenHistorical.Providers m.sha old
  trees : NU8PedersenHistorical.RemainingTrees old keys memo p.localPedersen
  modern : SelectedExchanges (ProtocolPedersen.meaning m) p keys

structure HistoricalRoot (m : Meaning) (keys : SaplingGroth16.Keys) (root : Zcash.Chain.Historical.Branch.Path) : Prop where
  checked : CheckedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))) keys root
  sapling : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree root.state.profile
  actions : NoteTreeValidation.InitialRootAgreement m.sinsemilla

private theorem PublicationLaws.readback {m old p memo keys traces book budget session q out}
    (h : PublicationLaws m old p memo keys)
    (ran : Returned ((selectedValidators old p traces memo book budget).modern session q) (.ok out))
    (outside : ¬ TranscriptBad out.batch)
    (prior : Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) q.before) :
    SaplingLocal.Installed keys (ProtocolPedersen.meaning m) q out ∧ ∀ e ∈ out.localSapling, e.owner.session = session := by
  obtain ⟨s,t,returned⟩ := ran
  obtain ⟨u,entered⟩ := NU8BatchPublication.selected_modern returned
  exact selected_installed (session := session) (traces := traces) h.selected h.modern prior ⟨s,u,entered⟩ outside

/-- Prior-state provenance. Every stored edge was issued on the actual
predecessor by the mode-selecting worker. Budgets, trace handles and
issuance generations may differ between commands. No score, acceptance
judgment or native historical receipt schedule is assumed here. -/
inductive IssuedLocally (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (root : Zcash.Chain.Historical.Branch.Path) (session : Nat) : Selection.Path → Prop where
  | start : IssuedLocally old p memo root session ⟨⟨root,[]⟩,[]⟩
  | next {path generation x traces book budget} (prior : IssuedLocally old p memo root session path)
      (ok : Selection.Checked ⟨path,generation,session⟩ x)
      (ran : ObservedEdge (selectedValidators old p traces memo book budget) ⟨path,generation,session⟩ x ok.image) :
      IssuedLocally old p memo root session (Selection.install ok).active

private theorem IssuedLocally.rewind {old p memo root session path generation handles base}
    (h : IssuedLocally old p memo root session path)
    (cut : Selection.rewind session generation path handles = .ok base) : IssuedLocally old p memo root session base := by
  induction handles generalizing path with
  | nil =>
    simp only [Selection.rewind,Zcash.Chain.Retained.rewind,Except.ok.injEq] at cut
    exact cut ▸ h
  | cons key rest ih =>
    cases h with
    | start => simp [Selection.rewind,Zcash.Chain.Retained.rewind,pop] at cut
    | @next path g x _ _ _ prior ok checked =>
      by_cases good : g < generation ∧ x.rank = key
      · exact ih prior (by simpa [Selection.rewind,Zcash.Chain.Retained.rewind,pop,Selection.install,before,good] using cut)
      · simp [Selection.rewind,Zcash.Chain.Retained.rewind,pop,Selection.install,before,good] at cut

private theorem IssuedLocally.replayed {old p memo root first xs next traces book budget}
    (ran : Selection.Replayed (@Selection.install)
      (fun c x out => ObservedEdge (selectedValidators old p traces memo book budget) c x out.image) first xs next)
    (basePath : IssuedLocally old p memo root first.session first.active) : IssuedLocally old p memo root first.session next.active := by
  induction ran with
  | nil => exact basePath
  | cons ok edge _ ih => exact ih (.next basePath ok edge)

/-- Keep the same predecessor for both the tree/epoch derivation and the
modern installation. In particular a historical local step must carry the
Action-tree equations computed by its own finisher. -/
theorem IssuedLocally.inventory {m old p memo keys root session path}
    (h : IssuedLocally old p memo root session path) (laws : PublicationLaws m old p memo keys)
    (initial : HistoricalRoot m keys root) (safe : ¬ TranscriptBad path.image.batch) :
    HistoricalRoot m keys path.image.past ∧ LocalInventory m keys session path.image := by
  induction h with
  | start => exact ⟨initial, .historicalStart initial.checked.retained⟩
  | @next path g x traces book budget _ ok edge ih =>
    have step : Selection.Replayed (@Selection.install)
        (fun c x out => ObservedEdge (selectedValidators old p traces memo book budget) c x out.image)
        ⟨path,g,session⟩ [x] (Selection.install ok) := .cons ok edge .nil
    obtain ⟨roots,prior⟩ := ih (fun ⟨o,seen,bad⟩ => safe ⟨o,step.batch_mono seen,bad⟩)
    change ¬ TranscriptBad ok.image.batch at safe
    change HistoricalRoot m keys ok.image.past ∧ LocalInventory m keys session ok.image
    generalize ok.image = after at edge safe ⊢
    cases edge with
    | historical out _ returned =>
      have actual := NU8PedersenHistorical.observedSelectedChecks (memo := memo) (traces := traces)
        (book := book) (budget := budget) (session := session) (c := historicalParent ⟨path,g,session⟩)
        (x := x.block) (ok := out) laws.historical laws.selected laws.trees returned
      let prim := Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))
      have checked : Zcash.Chain.Historical.Branch.LocalObserved prim keys (Zcash.Chain.Historical.Branch.recorded out) ∧
          MixedBlockValidation.InstalledChecks prim.blake prim.sinsemilla prim.pedersen out.result := by
        simpa only [prim, Selection.primitives, ProtocolPedersen.meaning, SaplingLocal.meaning, laws.actions] using actual
      have history : CheckedLocal prim keys (Zcash.Chain.Historical.Branch.install out).active :=
        .step roots.checked checked.1 checked.2
      refine ⟨⟨history,?_,roots.actions⟩,.historicalStart history.retained⟩
      obtain ⟨accepted,same,source,_⟩ := checked.1
      obtain ⟨_,_,_,_,_,_,_,_,_,effects,_⟩ := source.transition
      change accepted.result = out.result at same
      change SaplingTreeValidation.InitialRootAgreement _ out.result.after.profile
      have parent : accepted.result.prepared.before = path.image.past.state := source.preparation.binding.1
      rw [← same,effects.1,parent]
      exact roots.sapling
    | modern out lane _ returned =>
      have outside : ¬ TranscriptBad out.batch := fun ⟨o,seen,bad⟩ => safe ⟨o,List.mem_append_left _ seen,bad⟩
      have readback := laws.readback (traces := traces) (book := book) (budget := budget) (session := session)
        (q := modernScope ⟨path,g,session⟩ x) (out := out) returned outside
      have observed : InventoryEdge m keys (selectedValidators old p traces memo book budget) ⟨path,g,session⟩ x
          (extend path.image g x.block.source out) := .modern out lane returned readback
      refine ⟨roots,⟨⟨prior.replay.historical,fun _ => ?_,.next prior.replay.modern out
        (installedPreserves fun before => (readback before).1)⟩,extendInventory observed prior.installed⟩⟩
      rcases (route_new lane).choose_spec.2.2 with ⟨empty,_,activation⟩ | ⟨active,_⟩
      · apply roots.checked.fidelity _ roots.sapling roots.actions
        change route path.image = .ok .activation at activation
        simpa only [← empty] using activation
      · exact prior.replay.activation active

private theorem IssuedLocally.inputs {old p memo root session path} (h : IssuedLocally old p memo root session path) :
    imageInputs path.image = Zcash.Chain.Historical.Selection.originals root ++ (Selection.sequence path).map Prod.snd := by
  induction h with
  | start => simp [imageInputs,Selection.sequence]
  | @next path g x _ _ _ _ ok checked ih =>
    have one : imageInputs ok.image = imageInputs path.image ++ [x.block.source] := by
      generalize ok.image = after at checked ⊢
      cases checked with
      | historical old lane seen =>
        have empty : path.image.recent = [] := (route_old lane).1
        simp [imageInputs,Zcash.Chain.Historical.Selection.originals,Zcash.Chain.Historical.Branch.install,historicalParent,empty]
      | modern ready lane empty seen => simp [imageInputs,extend]
    simp only [Selection.sequence,Selection.install,before,List.reverse_cons,List.map_append,List.map_singleton,one]
    unfold Selection.sequence at ih
    rw [ih,List.append_assoc]

/-- The selected state and every actual eligible contender have locally
owned authorization. Only the conditional variant needs the exclusion,
over precisely the observations counted by the existing live-book bound. -/
theorem selected_publication {m old p memo keys root traces budget key result} {book : Selection.Book}
    (laws : PublicationLaws m old p memo keys)
    (initial : HistoricalRoot m keys root)
    (current : IssuedLocally old p memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ Selection.eligible book, IssuedLocally old p memo root book.current.session t.path)
    (ran : Returned (publishM (selectedValidators old p traces memo book budget) book key) result)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ tip, Greatest (roster book) tip ∧ nominate book = .ok tip ∧ key = ticket book tip ∧
      Matches result.book.current.active tip.path ∧ imageInputs result.book.current.active.image = imageInputs tip.path.image ∧
      LocalInventory m keys book.current.session result.book.current.active.image ∧
      ∀ t ∈ Selection.eligible book, LocalInventory m keys book.current.session t.path.image := by
  obtain ⟨_,_,ran⟩ := ran
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := Selection.publishIO ran success
  have actual : IssuedLocally old p memo root book.current.session result.book.current.active := by
    have fresh := IssuedLocally.replayed replayed (current.rewind cut)
    rw [installed]; split <;> exact fresh
  have outside {i : Image} (sub : i.batchEntries ⊆ LiveBook.entries book result) :
      ¬ TranscriptBad i.batch := by
    rw [← i.batchEntries_exact]
    rintro ⟨o,seen,bad⟩
    obtain ⟨entry,present,rfl⟩ := List.mem_map.mp seen
    exact safe ⟨_,List.mem_map_of_mem (sub present),bad⟩
  have prior : ∀ t ∈ Selection.eligible book, LocalInventory m keys book.current.session t.path.image := by
    intro t mem
    exact ((candidates t mem).inventory laws initial
      (outside fun _ seen => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,mem,seen⟩))).2
  have greatest := greatestOfNomination selected (fun t mem => (prior t mem).replay.total)
  have eligibleTip : tip ∈ Selection.eligible book := Registry.eligible_iff.mpr ⟨greatest.1,greatest.2.1⟩
  refine ⟨tip,greatest,selected,keyEq,agrees,?_,(actual.inventory laws initial
    (outside fun _ seen => List.mem_append_left _ seen)).2,prior⟩
  rw [actual.inputs,(candidates tip eligibleTip).inputs,agrees.1]
end Zcash.Runtime.NU8LocalSapling
