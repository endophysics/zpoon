module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local

public section

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
open Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives.Blake2b256.Model (hash)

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

open Zcash.Validation.Historical
open SaplingInputs (v7CircuitPlan v7CircuitProofBytes V7CircuitTranscript V7BalanceSecurity)

/-- A client can join public setup certification and the configured local
Spend to the net of the very assignment that supplied its nullifier. -/
theorem certifiedLocalSpendAndBalance {m keys past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    (site : AcceptedSpend (SaplingLocal.meaning keys m) past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    {artifact parameterBytes} (matrices : SaplingCircuit.checkSystems artifact = true)
    (certs : SaplingEquationCircuit.Certificates keys artifact parameterBytes)
    {returns : SaplingCircuit.BalanceReturns V7CircuitTranscript}
    (extract : SaplingCircuit.ProofExtraction (SaplingEquationCircuit.selection keys artifact) returns.assignments
      site.bundle.circuitTranscript (v7CircuitPlan b rep) (v7CircuitProofBytes b))
    (binding : V7BalanceSecurity site.bundle.circuitTranscript returns) :
    ∃ assignment raw, CircuitSpend site (artifact := artifact) returns.assignments assignment raw ∧
      effect.nullifier = (Concrete.derive (Zcash.Pools.Sapling.Circuit.spendWitness raw.get)).nullifier ∧
      Fees.delta v.envelope 2 = (SaplingCircuit.projectAssignment assignment).net := by
  obtain ⟨assignment, raw, opened, _, _⟩ := site.openCertifiedCircuit matrices certs extract
  exact ⟨assignment, raw, opened, opened.nullifier, (opened.localInstalledBalance binding).1⟩

/-- For a Spend using a historical registration, supply events only for the
output at its witness position and commitment on the selected retained
path. No creator, other historical execution or suffix proof is assumed. -/
theorem historicalSaplingOpenings {m past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    {site : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    {extract assignment w n model} (spend : ConcreteSpend site extract assignment w)
    (registered : (SaplingHistory.anchorValues past.state.profile (Branch.occurrences past))[n]? =
      some (ShieldedState.anchorValue b.source.owner.authCursor.bytes a))
    (positive : w.value ≠ 0)
    (nativeAncestry : Branch.BranchHistory m.sha hash m.sinsemilla Zcash.Primitives.Pedersen.Protocol.tree past)
    (events : ∀ {coordinate edge call},
      SaplingOutputAt m.sha hash ((Branch.occurrences past).take n) w.path.position.toNat w.oldCommitment.u coordinate →
      RetainedSaplingCreator m.sha hash past ((Branch.occurrences past).take n) coordinate edge call →
      SaplingCreatorEvents model.historical call) :
    let old := (Branch.occurrences past).take n
    let Verified := VerifiedCreator m model past old [] w.path.position.toNat w.oldCommitment.u
    (PathDiscrepancy old [] w ∨ ∃ creator, Verified creator ∧
      (SaplingOpening.Agrees creator w ∨ SaplingOpening.ExtractionAmbiguity creator w ∨
        SaplingOpening.BindingFailure creator w)) ∧
    (¬ PathDiscrepancy old [] w →
      (∀ creator, Verified creator → ¬ SaplingOpening.ExtractionAmbiguity creator w) →
      (∀ creator, Verified creator → ¬ SaplingOpening.BindingFailure creator w) →
      ∃ creator, Verified creator ∧ SaplingOpening.Agrees creator w) := by
  have laws : CreatorLaws m model past ((Branch.occurrences past).take n) [] w.path.position.toNat w.oldCommitment.u := by
    refine ⟨nativeAncestry, events, ?_, ?_⟩
    · intro e i j v row o build c work replies auth trees mmr leaves job slot answer inputs origin
      obtain ⟨newer,earlier,split,_⟩ := origin.selected
      simp at split
    · intro e i j tx row o build c work replies auth trees mmr leaves v s bs slot b rep answer x origin
      obtain ⟨newer,earlier,split,_⟩ := origin.selected
      simp at split
  exact ⟨spend.nonzero (.historical registered) positive laws,
    spend.ordinary (.historical registered) positive laws⟩

/-- Substituting different replies cannot furnish a creator certificate
for the same retained suffix occurrence, even if its block and child agree. -/
example {m past suffix pos leaf e i j tx row o build c work replies auth trees mmr leaves}
    (original : ModernOutputAt m past suffix pos leaf e i j tx row o build c work replies auth trees mmr leaves)
    {other : Answers} (different : other.shielded ≠ replies.shielded) :
    ¬ ModernOutputAt m past suffix pos leaf e i j tx row o build c work other auth trees mmr leaves := by
  intro substitute
  exact different (congrArg SuffixOccurrence.shielded (substitute.transcript.symm.trans original.transcript))

#check @publishedEdges
#check @replacementEdge
#check @AcceptedSpend.anchorRegistration
#check @Parent.historicalCut
#check @Parent.modernCut
#check @ConcreteSpend.zero
#check @ConcreteSpend.installedBalance
#check @Parent.sameNoteInsertion
