module

public import Zcash.Runtime.Historical.LocalOriginalRows
public import Zcash.Validation.Historical.LocalScriptSource
import all Zcash.Validation.Historical.LocalOrchardRecoveryProofs
import all Zcash.Runtime.Historical.LocalSourceRecovery

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Upgrades.Historical Zcash.Transaction
open ScriptDigest (TxView)

private theorem scriptAdmission {era : Era} {view : Supported.View} (wire : (TxView.ofView era view).Wire)
    (admitted : ScriptExecution.admittedAt era (TxView.ofView era view) = true) :
    LocalScript.ContextualFormat era view ∧ LocalScript.ContextualBranch era view := by
  have grammar : Supported.ViewWireSpec view.cursor view view.next := by
    simpa only [TxView.Wire, TxView.supported_ofView] using wire
  unfold ScriptExecution.admittedAt at admitted
  dsimp only at admitted
  simp only [Bool.and_eq_true] at admitted
  obtain ⟨branch,flags⟩ := admitted
  refine ⟨?_, ?_⟩
  · cases view with
    | legacy v =>
      have flag : v.version.overwintered = false := by
        cases v with
        | v1 v =>
          obtain ⟨_,_,_,_,_,_,_,select,_⟩ := grammar
          exact select.1
        | effectiveV2 v =>
          obtain ⟨_,_,_,_,_,_,_,_,_,select,_⟩ := grammar
          exact select.1
      cases era <;> first | rfl | simp [TxView.supported_ofView, Historical.Format.acceptsVersion,
        Supported.View.version, flag] at flags
    | v3 v =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨flag,raw,group⟩,_⟩ := grammar
      cases era <;> first | rfl | simp [TxView.supported_ofView, Historical.Format.acceptsVersion,
        Supported.View.version, Supported.View.groupId, flag, raw, group, Zcash.Transaction.V3.overwinterV3GroupId] at flags
    | v4 v =>
      obtain ⟨_,_,_,_,_,⟨flag,raw,group⟩,_⟩ := grammar
      cases era <;> first | (simp [LocalScript.ContextualFormat]; done) | simp [TxView.supported_ofView,
        Historical.Format.acceptsVersion, Supported.View.version, Supported.View.groupId, flag, raw, group,
        Zcash.Transaction.V4.saplingV4GroupId] at flags
    | v5 v =>
      obtain ⟨_,_,_,_,_,⟨flag,raw,group⟩,_⟩ := grammar
      cases era <;> first | (simp [LocalScript.ContextualFormat]; done) | simp [TxView.supported_ofView,
        Historical.Format.acceptsVersion, Supported.View.version, Supported.View.groupId, flag, raw, group,
        Zcash.Transaction.V5.nu5GroupId] at flags
    | v6 v =>
      obtain ⟨_,_,_,_,⟨flag,raw,group⟩,_⟩ := grammar
      cases era <;> first | (simp [LocalScript.ContextualFormat]; done) | simp [TxView.supported_ofView,
        Historical.Format.acceptsVersion, Supported.View.version, Supported.View.groupId, flag, raw, group,
        Zcash.Transaction.V6.nu6GroupId] at flags
  · cases view <;> first | trivial | exact eq_of_beq branch

private theorem scriptReadback {sha blake parent raw time scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake parent raw time scope)
    (made : LocalScript.produce scope job = .ok w) : LocalScript.ContextualSpend scope job := by
  obtain ⟨tx,coins,site,wire,checked⟩ := (LocalScript.produce_sound made).input prepared
  have selected := site.selected
  rw [ScriptExecution.selected, ite_eq_left site.kind, site.occurrence, Option.map_some] at selected
  have same := Option.some.inj selected
  have exactWire : (TxView.ofView scope.prepared.era tx.supported).Wire := same.symm ▸ wire
  have exactAdmission : ScriptExecution.admittedAt scope.prepared.era
      (TxView.ofView scope.prepared.era tx.supported) = true := same.symm ▸ site.admitted
  obtain ⟨format,branch⟩ := scriptAdmission exactWire exactAdmission
  refine ⟨tx.supported,coins,⟨site.occurrence,format,branch,site.coinsAt,site.original⟩,exactWire,?_⟩
  rw [same]
  exact checked

open WorkerCompletion.LocalSourceRecovery in
private theorem saplingReadback {scope job w}
    (known : LocalSaplingRecovery.SourceProduced scope.commitments.projection scope.prepared job w) :
    SaplingInputSource scope job := by
  obtain ⟨_,_,binding⟩ := known.selected.projected
  have version := binding.2.2.2.2.2.2.2.2.1
  have branch := binding.2.2.2.2.2.2.2.2.2.1
  have sameVersion : saplingVersion scope = w.source.version := by
    cases h : w.source.version <;> simp [saplingVersion, version, h, Zcash.Pools.Sapling.Recovery.Local.Version.tag]
  have exactSource : saplingOccurrence scope w.source.transaction = w.source := by
    cases source : w.source
    simp_all only [saplingOccurrence, eq_comm]
  have intervals {source i outputs rows} (seen : LocalSaplingRecovery.SourceRows source i outputs rows) :
      ∀ o ∈ outputs, LocalSaplingRecovery.InTransaction source o := by
    induction seen with
    | nil => simp
    | cons row _ ih =>
      intro o mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact row.interval
      · exact ih o later
  refine ⟨w.source.transaction,w.outputs,?_⟩
  rw [exactSource]
  exact ⟨known.selected, intervals known.rows, saplingOutputs known.rows⟩

/-- The locally owned slots give original state-primitive evidence. Neither
JoinSplit authorization nor any Sapling/Action proof key is an input. -/
theorem statePrimitive_of_produced {sha blake before cursor time scope packet}
    (original : MixedBlockValidation.PreparedSource sha blake before cursor time scope)
    (produced : Produced.Source (coveredPlan scope) packet) : StatePrimitiveSource scope := by
  refine ⟨fun job listed => ?_⟩
  obtain ⟨index,atJob⟩ := List.getElem?_of_mem listed
  obtain ⟨_,_,_,observed⟩ := produced.slots.at atJob
  cases owner : (coveredPlan scope).mode.owner job.kind <;> simp only [owner] at observed ⊢
  · obtain ⟨w,made,_⟩ := observed
    exact saplingReadback (LocalSaplingRecovery.produce_sound made)
  · obtain ⟨w,made,_⟩ := observed
    have seen := LocalIronwoodRecovery.produce_sound made
    obtain ⟨head, active⟩ := IronwoodRecovery.selected_some.mp seen.selected
    refine ⟨w.view,head,active,seen.association,fun action member => ?_⟩
    obtain ⟨j,atAction⟩ := List.getElem?_of_mem member
    obtain ⟨row,_,_,_,bounds,_,related⟩ := seen.ordered.atAction atAction
    exact ⟨bounds,row.note,related⟩
  · obtain ⟨w,made,_⟩ := observed
    have seen := LocalOrchardRecovery.produce_sound made
    obtain ⟨head, active, tail⟩ := LocalOrchardRecovery.selected_head seen.selected
    refine ⟨w.view,by simpa only [coveredPlan,List.head?_eq_getElem?] using head,
      active,tail,seen.association,fun action member => ?_⟩
    obtain ⟨j,atAction⟩ := List.getElem?_of_mem member
    obtain ⟨row,_,_,_,bounds,_,related⟩ := seen.ordered.atAction atAction
    exact ⟨bounds,row.note,related⟩
  · obtain ⟨w,made,_⟩ := observed
    have seen := LocalHeader.produce_sound made
    exact ⟨seen.bound, seen.observation.solution, ⟨_,seen.observation.target⟩,
      seen.observation.tree ▸ seen.observation.root, seen.observation.tree ▸ seen.observation.unmutated⟩
  · obtain ⟨w,made,_⟩ := observed
    exact scriptReadback original made
  · obtain ⟨w,made,_⟩ := observed
    have seen := LocalCommitment.produce_sound made
    exact ⟨seen.bound, by obtain ⟨parent, facts⟩ := seen.commitment; exact ⟨parent,w.combined,facts⟩⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalRows
