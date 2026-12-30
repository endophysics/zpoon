-- Legacy header: the concrete Ironwood verifier imports the upstream proof port.
import Zcash.Runtime.Historical.LocalAcceptanceIO

open Zcash.Primitives.Ironwood Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Historical.BranchProbe

/-- The selected worker's real return carries the original local Action
proof and the joint finisher certificate. The installed state is the same
returned child, and the residual signatures use only the selected receipts. -/
example {p providers realize limit c x} {ok : Checked c x}
    (exchanges : LocalIOExchanges p providers realize)
    (done : Returned (attemptWith providers limit realize c x) (.ok ok)) :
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
example {p providers realize limit book owner result}
    (exchanges : LocalIOExchanges p providers realize)
    (active : RetainedProofs p LocalDecision.check .localOnly providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (done : Returned (publishM (attemptWith providers limit realize) book owner) result)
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
example {p providers realize limit retryLimit book owner retryOwner stopped next}
    (exchanges : LocalIOExchanges p providers realize)
    (active : RetainedProofs p LocalDecision.check .localOnly providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ book.tips, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (ran : Returned (do
      let failed ← publishM (attemptWith providers limit realize) book owner
      let later ← publishM (attemptWith providers retryLimit realize) failed.book retryOwner
      pure (failed,later)) (stopped,next))
    (refused : stopped.status ≠ .published) (published : next.status = .published) :
    stopped.book.current.active = book.current.active ∧
      RetainedProofs p LocalDecision.check .localOnly providers.localSapling next.book.current.active :=
  publishLocalIronwoodM_healthyAfterFailure exchanges active contenders ran refused published
