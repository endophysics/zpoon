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

/-- `strict` chooses a proof obligation, not the configured mode. In the
strict case require individual checks at *each reached call*. In the
conditional case the exclusion belongs to the actual published image.
Only batch checks entered through the live handle require these laws. -/
structure SelectedExchanges (m : Meaning) (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys)
    (strict : Bool) : Prop where
  ordinary : Exchanges m p keys
  opted : ∀ h, p.batch = some h → ∀ session q out (a : BatchReadback p session h q out),
    ∀ s mode, NU8BatchOwner.mode h s = .ok (some mode) a.workerAt →
      LocalSemantics m a ∧ (strict = true → ∀ (r : Reached a)
        (wire : WireReached p h a.configuration _ r.answers.shielded),
        NU8StrictVerdicts.StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual
          wire.wireAt wire.saplingGate)

/-- Read the mode actually obtained at entry, including an individual
attempt with a live batch owner. The installed state and Sapling inventory
are those of the selected return, not those of a comparison run. -/
theorem selected_installed {m p session keys traces q out strict}
    (localMode : p.localSapling = some keys) (laws : SelectedExchanges m p keys strict)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (selectedAttempt p session traces q) (.ok out))
    (outside : strict = false → ¬ TranscriptBad out.batch) :
    SaplingLocal.Installed keys m q out ∧ ∀ e ∈ out.localSapling, e.owner.session = session := by
  have ordinary : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out) →
      SaplingLocal.Installed keys m q out ∧ ∀ e ∈ out.localSapling, e.owner.session = session := by
    rintro ⟨s,t,run⟩
    obtain ⟨a⟩ := attempt_entered localMode run
    exact ⟨attempt_installed (traces := traces) (session := session) localMode laws.ordinary prior ⟨s,t,run⟩,
      ordinary_owners a⟩
  obtain ⟨s,t,ran⟩ := ran
  unfold selectedAttempt NU8Acceptance.attemptSelected at ran
  cases batch : p.batch with
  | none =>
    simp only [batch] at ran
    exact ordinary ⟨s,t,ran⟩
  | some h =>
    simp only [batch] at ran
    obtain ⟨mode,u,selected,ran⟩ := returned_bind ran
    cases mode with
    | none => exact ordinary ⟨u,t,ran⟩
    | some mode =>
      obtain ⟨a,_,start,_⟩ := NU8BatchPublication.batch_returned_at (p := p) (h := h) (session := session)
        (traces := traces) (q := q) (out := out) ran
      obtain ⟨semantics,checks⟩ := laws.opted h batch session q out a s mode (by rw [start]; exact selected)
      refine ⟨a.installedLocal localMode prior semantics ?_, batch_owners a localMode⟩
      cases flag : strict with
      | false => exact outside flag
      | true =>
        obtain ⟨r⟩ := a.reached
        rw [NU8StrictVerdicts.strict_observations r (checks flag r)]
        rintro ⟨_,member,_⟩
        exact List.not_mem_nil member

/-- Protocol tree interpretation, selected keys and per-exchange assumptions.
The activation requirement is about the incoming embedded state alone. -/
structure PublicationLaws (m : Meaning) (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (keys : SaplingGroth16.Keys) (strict : Bool) : Prop where
  selected : p.localSapling = some keys
  actions : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree
  historical : NU8PedersenHistorical.Providers m.sha old
  trees : NU8PedersenHistorical.RemainingTrees old keys memo p.localPedersen
  modern : SelectedExchanges (ProtocolPedersen.meaning m) p keys strict
  activation : ∀ past : Zcash.Chain.Historical.Branch.Path, route ⟨past,[]⟩ = .ok .activation →
    Zcash.Chain.Historical.Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))) keys past →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (embed past.state)

private theorem PublicationLaws.boundary {m old p memo keys strict traces book budget}
    (h : PublicationLaws m old p memo keys strict) :
    LocalReplayBoundary (SaplingLocal.meaning keys m) keys (selectedValidators old p traces memo book budget) := by
  constructor
  · intro session c x ok returned
    have readback := NU8PedersenHistorical.observedSelected (memo := memo) (traces := traces) (book := book) (budget := budget)
      (session := session) (c := c) (x := x) (ok := ok) h.historical h.selected h.trees returned
    simpa only [Selection.primitives, ProtocolPedersen.meaning, SaplingLocal.meaning, h.actions] using readback
  · intro c x out lane _ prior
    apply h.activation _ _ prior
    have alternatives := (route_new (.inl lane)).choose_spec.2.2
    rcases alternatives with ⟨empty,_⟩ | ⟨_,_,other⟩
    · simpa only [← empty] using lane
    · rw [lane] at other; cases other

private theorem PublicationLaws.readback {m old p memo keys strict traces book budget session q out}
    (h : PublicationLaws m old p memo keys strict)
    (ran : Returned ((selectedValidators old p traces memo book budget).modern session q) (.ok out))
    (outside : strict = false → ¬ TranscriptBad out.batch)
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

theorem IssuedLocally.inventory {m old p memo keys strict root session path}
    (h : IssuedLocally old p memo root session path) (laws : PublicationLaws m old p memo keys strict)
    (initial : Zcash.Chain.Historical.Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)))
      keys root) (safe : strict = false → ¬ TranscriptBad path.image.batch) : LocalInventory m keys session path.image := by
  induction h with
  | start => exact .historicalStart initial
  | @next path g x traces book budget _ ok edge ih =>
    have step : Selection.Replayed (@Selection.install)
        (fun c x out => ObservedEdge (selectedValidators old p traces memo book budget) c x out.image)
        ⟨path,g,session⟩ [x] (Selection.install ok) := .cons ok edge .nil
    have prior := ih (fun flag ⟨o,seen,bad⟩ => safe flag ⟨o,step.batch_mono seen,bad⟩)
    refine LocalInventory.replayed laws.boundary prior step ?_
    intro attempt q out returned subset
    exact laws.readback returned (fun flag ⟨o,seen,bad⟩ => safe flag ⟨o,subset seen,bad⟩)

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
theorem selected_publication {m old p memo keys root traces budget key result strict} {book : Selection.Book}
    (laws : PublicationLaws m old p memo keys strict)
    (initial : Zcash.Chain.Historical.Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)))
      keys root)
    (current : IssuedLocally old p memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ Selection.eligible book, IssuedLocally old p memo root book.current.session t.path)
    (ran : Returned (publishM (selectedValidators old p traces memo book budget) book key) result)
    (success : result.status = .published)
    (safe : strict = false → ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation)) :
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
      strict = false → ¬ TranscriptBad i.batch := by
    rw [← i.batchEntries_exact]
    rintro flag ⟨o,seen,bad⟩
    obtain ⟨entry,present,rfl⟩ := List.mem_map.mp seen
    exact safe flag ⟨_,List.mem_map_of_mem (sub present),bad⟩
  have prior : ∀ t ∈ Selection.eligible book, LocalInventory m keys book.current.session t.path.image := by
    intro t mem
    exact (candidates t mem).inventory laws initial
      (outside fun _ seen => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,mem,seen⟩))
  have greatest := greatestOfNomination selected (fun t mem => (prior t mem).replay.total)
  have eligibleTip : tip ∈ Selection.eligible book := Registry.eligible_iff.mpr ⟨greatest.1,greatest.2.1⟩
  refine ⟨tip,greatest,selected,keyEq,agrees,?_,actual.inventory laws initial
    (outside fun _ seen => List.mem_append_left _ seen),prior⟩
  rw [actual.inputs,(candidates tip eligibleTip).inputs,agrees.1]
end Zcash.Runtime.NU8LocalSapling
