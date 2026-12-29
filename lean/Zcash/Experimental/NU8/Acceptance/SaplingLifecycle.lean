module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Consume

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical
open Zcash.Transaction.Digest.V7 (Joined)

/-- The caller starts at the transaction index in the accepted original
block. Its resolver row, bounded original envelope and proof job need not
be supplied. A local Spend index refers to that envelope's actual owner. -/
def SpendSelection (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence) (q : Scope)
    (child : State) (c : Economics.Candidate) (work : Work) (replies : Answers) : Prop :=
  ∀ (i : Nat) tx, c.prepared.block.view.transactions[i]? = some (.v7 tx) →
    ∃ row view digests, c.prepared.proposal.rows[i]? = some row ∧
      row.frame.body = .modern (view : Joined) digests ∧
      ∀ (owner : V7Sapling) (j : Nat) effect, view.shielded.sapling = some owner →
        owner.body.effects.spends[j]? = some effect →
        ∃ s bs k b rep e x a, (b : Authorization.Shielded.SaplingPlan).source = owner ∧
          AcceptedSpend m past recent q child c work replies i j tx row view s bs k b rep e effect x a

theorem selectSpends {m past recent q child build c work replies auth trees mmr}
    (parent : Parent m past recent q.before)
    (step : Transition (ProtocolPedersen.meaning m) q child build c work replies auth trees mmr) :
    SpendSelection m past recent q child c work replies := by
  intro i tx hit
  obtain ⟨_,row,_,_,_,atRow,_,_,_,_,_,_,_,_,_⟩ := step.shielded.original i (.v7 tx) hit
  rcases acceptedFormat step hit atRow with ⟨_,_,eq,_⟩ | ⟨_,view,digests,_,body⟩
  · cases eq
  · exact ⟨row,view,digests,atRow,body,fun _ _ _ own spend => selectSpend parent step hit atRow body own spend⟩

/-- The same original-input query works at an indexed edge of any certified
retained branch, including the newly published replacement. It cannot turn
a retired handle, an old root or a cached frontier into a new live edge. -/
theorem RetainedEdge.selectSpends {m past records n edge} (retained : RetainedEdge m past records n edge) :
    ∃ recent build c work replies auth trees mmr,
      Parent m past recent (issuedScope edge).before ∧
      Transition (ProtocolPedersen.meaning m) (issuedScope edge) edge.checked.after build c work replies auth trees mmr ∧
      SpendSelection m past recent (issuedScope edge) edge.checked.after c work replies := by
  obtain ⟨recent,parent,_,build,c,work,replies,auth,trees,mmr,step⟩ := retained.accepted
  exact ⟨recent,build,c,work,replies,auth,trees,mmr,parent,step,SaplingLifecycle.selectSpends parent step⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
