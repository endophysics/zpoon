-- Opt in to the legacy Action verifier and historical setup proofs together.
import Zcash.Runtime.Historical.MonetaryPublication
import Zcash.Chain.Historical.SproutSelectedCircuit

namespace Zcash.Chain.Historical.Monetary

open Branch Selection Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical JoinSplitPlan

/-- The remaining Sprout knowledge assumption is restricted to *fresh*
proofs of this returned publication. Inherited openings remain fixed. -/
def ReplaySproutKnowledge (p : Interpreters) (c : CertifiedCircuit)
    (book : Book) (key : Ticket) (result : Result) : Prop :=
  ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    ReplayScope book key result call.edge → call.row.Knowledge c.key c.artifact

/-- Specialize the existing returned worker theorem without changing its
choice of opening family, tree provider, signing adapter or receipt schedule. -/
theorem ReplaySproutKnowledge.extract {p c book key result}
    (h : ReplaySproutKnowledge p c book key result) :
    ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) (selectedCircuit c.artifact) call := by
  intro i j call reached
  obtain ⟨extract, correspondence⟩ := call.certifiedMeaning c (h call reached)
  exact ⟨extract, correspondence⟩

end Zcash.Chain.Historical.Monetary
