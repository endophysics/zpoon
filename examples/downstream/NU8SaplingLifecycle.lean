module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

public section

open Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
open Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.UtxoProvenance

/-- The selected published edge supplies the original-input query. The
client doesn't supply a second checked block, a signing schedule, a coin
vector, or a historical origin. -/
theorem selectedSapling {m past records n edge} (edgeAt : RetainedEdge m past records n edge) :
    ∃ recent candidate work replies,
      Parent m past recent (issuedScope edge).before ∧
      SpendSelection m past recent (issuedScope edge) edge.checked.after candidate work replies := by
  obtain ⟨recent, _, candidate, work, replies, _, _, _, parent, _, query⟩ := edgeAt.selectSpends
  exact ⟨recent,candidate,work,replies,parent,query⟩

/-- The protocol signature conclusion is independent of the witness. If
extraction is supplied, use one assignment for the selected Spend and its
actual concrete equations. -/
theorem concreteSelected {m past recent q child c work replies i j tx row v s bs k b rep e effect x a extract}
    (site : AcceptedSpend (RedJubjub.meaning m) past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    (proofs : SaplingInputs.ProofExtraction (RedJubjub.primitives m.shielded) b rep e.receipts extract) :
    Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature ∧
    ∃ assignment w, ConcreteSpend site extract assignment w ∧ effect.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨assignment,w,spend⟩ := site.extract proofs
  exact ⟨site.localAuthority,assignment,w,spend,spend.nullifier⟩

#check @publishedEdges
#check @replacementEdge
#check @Parent.historicalCut
#check @Parent.modernCut
#check @ConcreteSpend.nonzero
#check @ConcreteSpend.ordinary
#check @ConcreteSpend.zero
#check @ConcreteSpend.installedBalance
#check @Parent.sameNoteInsertion
