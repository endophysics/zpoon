-- Legacy header: the concrete Ironwood verifier imports the upstream proof port.
import Zcash.Chain.Historical.Ironwood.LocalAcceptance
import Zcash.Runtime.Historical.LocalActionIO

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Primitives Zcash.Primitives.Historical

/-- Concrete historical specialization of the policy shared with NU8 prefix replay. -/
def standaloneAction (mode : ProofMode := .localOnly) : Option ActionPolicy := some ⟨mode, LocalDecision.check⟩

/-- Read the actual worker return, both inventories and the installed state in
the selected Action-checking mode. Native meanings are optional and require issuance
evidence for the successfully shaped rows of this exact return. -/
theorem attemptWithLocalIronwood_completed {p providers realize sprout mode limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize mode)
    (ran : Returned (attemptWith providers limit realize sprout (standaloneAction mode) c x) (.ok ok)) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      ok.localAuthorization = same ▸ out.sapling ∧
      ok.localAction = same ▸ out.action.map (⟨LocalDecision.check, ·⟩) ∧
      out.Completed mode providers.localSapling p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ∧
      ∀ primitives authenticate,
        AuthenticatedLocalReplies authenticate mode providers.localSapling (recorded ok) →
        LocalIOResidual primitives authenticate mode providers.localSapling (recorded ok) →
        LocalIONativeMeanings primitives mode providers.localSapling (recorded ok) :=
  attemptWithLocalAction_completed (check := LocalDecision.check) laws ran

theorem attemptWithLocalIronwood_observed {p providers realize sprout mode limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize mode)
    (ran : Returned (attemptWith providers limit realize sprout (standaloneAction mode) c x) (.ok ok)) :
    LocalProofObserved p LocalDecision.check mode providers.localSapling (recorded ok) :=
  attemptWithLocalAction_observed laws ran

end Zcash.Runtime.Historical.BranchProbe

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Historical.BranchProbe
  (LocalIOExchanges LocalIOResidual AuthenticatedLocalReplies LocalIONativeMeanings
    Returned attemptWith standaloneAction attemptWithLocalIronwood_completed
    attemptWithLocalIronwood_observed returned_then)

/-- The comparison set can be certified from real contender checks too. -/
theorem completeLocalIronwoodM {p providers realize sprout mode limit s rank x result}
    (laws : LocalIOExchanges p providers realize mode)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path)
    (ran : Returned (completeM (attemptWith providers limit realize sprout (standaloneAction mode)) s rank x) result)
    (status : result.2 = .checked) :
    ∀ tip ∈ result.1.tips, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path := by
  obtain ⟨parent,candidate,ok,ready,checked,new⟩ := completeM_returned ran status
  obtain ⟨_,_,_,original,prior,_,same,_,_⟩ := checkedAt_info ready
  intro tip member
  rw [new] at member
  rcases List.mem_cons.mp member with rfl | earlier
  · have retained : RetainedProofs p LocalDecision.check mode providers.localSapling parent.active := by
      cases same
      exact contenders original prior
    exact .step retained (attemptWithLocalIronwood_observed laws checked)
  · exact contenders tip earlier

/-- Greatest work and exact replacement follow from what the actual IO
selector published. Every fresh edge has local evidence for the same
returned child, even in joint Sapling/Action mode. -/
theorem publishLocalIronwoodM {p providers realize sprout mode limit s key result}
    (laws : LocalIOExchanges p providers realize mode)
    (before : RetainedProofs p LocalDecision.check mode providers.localSapling s.current.active)
    (contenders : ∀ tip ∈ eligible s, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path)
    (ran : Returned (publishM (attemptWith providers limit realize sprout (standaloneAction mode)) s key) result)
    (success : result.status = .published) :
    RetainedProofs p LocalDecision.check mode providers.localSapling result.book.current.active ∧
      ∃ tip base fresh, key = ticket s tip ∧ Greatest s.tips s.limits s.current.active tip ∧
        Matches result.book.current.active tip.path ∧
        rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
        Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
        (∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check mode providers.localSapling edge) ∧
        result.progress = (replacement s tip).length ∧
        ∀ edge ∈ fresh, ∀ primitives authenticate,
          AuthenticatedLocalReplies authenticate mode providers.localSapling edge →
          LocalIOResidual primitives authenticate mode providers.localSapling edge →
          LocalIONativeMeanings primitives mode providers.localSapling edge := by
  let observed (edge : Edge) :=
    LocalProofObserved p LocalDecision.check mode providers.localSapling edge ∧
      ∀ primitives authenticate,
        AuthenticatedLocalReplies authenticate mode providers.localSapling edge →
        LocalIOResidual primitives authenticate mode providers.localSapling edge →
        LocalIONativeMeanings primitives mode providers.localSapling edge
  have observedReturn c x (ok : Checked c x)
      (done : Returned (attemptWith providers limit realize sprout (standaloneAction mode) c x) (.ok ok)) :
      observed (recorded ok) := by
    obtain ⟨out,same,_,_,completed,residual⟩ := attemptWithLocalIronwood_completed laws done
    exact ⟨⟨out,same,completed⟩,residual⟩
  obtain ⟨tip,base,fresh,picked,owned,agrees,cut,suffix,sources,seen,progress⟩ :=
    publishM_returned observedReturn ran success
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible s) (nomination picked).1
  obtain ⟨member,allowed⟩ := eligible_iff.mp best.1
  have greatest : Greatest s.tips s.limits s.current.active tip := by
    refine ⟨member,allowed,score tip,(contenders tip best.1).work,?_⟩
    intro u known policy w total
    have allowed := eligible_iff.mpr ⟨known,policy⟩
    rw [total_unique total (contenders u allowed).work]
    exact best.2 u allowed
  have checked := fun edge mem => (seen edge mem).1
  exact ⟨suffix.localProofs (before.rewind cut) checked,tip,base,fresh,owned,greatest,agrees,cut,suffix,sources,checked,
    progress,fun edge mem => (seen edge mem).2⟩

/-- A stopped or vetoed publication preserves the exact incumbent and
comparison set. A fresh successful `publishM` can continue from that book
with its own ticket and budget; no partial failed suffix becomes its parent. -/
theorem publishLocalIronwoodM_healthyAfterFailure {p providers realize sprout mode limit retryLimit s key retryKey stopped next}
    (laws : LocalIOExchanges p providers realize mode)
    (before : RetainedProofs p LocalDecision.check mode providers.localSapling s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path)
    (ran : Returned (do
      let failed ← publishM (attemptWith providers limit realize sprout (standaloneAction mode)) s key
      let later ← publishM (attemptWith providers retryLimit realize sprout (standaloneAction mode)) failed.book retryKey
      pure (failed,later)) (stopped,next))
    (refused : stopped.status ≠ .published) (published : next.status = .published) :
    stopped.book.current.active = s.current.active ∧
      RetainedProofs p LocalDecision.check mode providers.localSapling next.book.current.active := by
  obtain ⟨failed,later⟩ := returned_then ran
  obtain ⟨unchanged,tips⟩ := publishM_refused failed refused
  have current := unchanged.symm ▸ before
  have prior : ∀ tip ∈ eligible stopped.book, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path :=
    fun t mem => contenders t (tips ▸ (eligible_iff.mp mem).1)
  exact ⟨unchanged,(publishLocalIronwoodM laws current prior later published).1⟩

end Zcash.Chain.Historical.Selection
