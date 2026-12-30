module

import Zcash.Runtime.NU8LocalSaplingSelected

open Zcash.Experimental.NU8 Acceptance SaplingLifecycle Parallel.SpendBatch
open Zcash.Runtime.NU8LocalSapling Zcash.Runtime.NU8BatchPublication
open Zcash.Validation.Historical

/-- Use one real publication, not a separately certified image. With strict
calls the exclusion is vacuous. Conditional mode ranges over the actual
published and eligible observations, including losing contenders. -/
example {m old p memo keys root traces budget key result strict} {book : Selection.Book}
    (laws : PublicationLaws m old p memo keys strict)
    (initial : Zcash.Chain.Historical.Branch.RetainedLocal
      (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m))) keys root)
    (current : IssuedLocally old p memo root book.current.session book.current.active)
    (candidates : ∀ t ∈ Selection.eligible book, IssuedLocally old p memo root book.current.session t.path)
    (ran : Returned (Selection.publishM (selectedValidators old p traces memo book budget) book key) result)
    (success : result.status = .published)
    (safe : strict = false → ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    (trees : SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree
      result.book.current.active.image.past.state.profile)
    {n : Nat} {edge} (hit : result.book.current.active.image.recent[n]? = some edge) :
    (∃ tip, Selection.Greatest (Selection.roster book) tip ∧ Selection.Matches result.book.current.active tip.path) ∧
      SaplingLocal.Installed keys (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked ∧
      ∀ ev ∈ edge.checked.localSapling, ev.owner.session = book.current.session := by
  obtain ⟨tip,best,_,_,matchesTip,_,inventory,_⟩ :=
    selected_publication laws initial current candidates ran success safe
  exact ⟨⟨tip,best,matchesTip⟩,(inventory.edge trees hit).2⟩
