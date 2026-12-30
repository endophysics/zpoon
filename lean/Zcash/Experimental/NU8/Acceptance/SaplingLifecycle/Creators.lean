module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Origin
public import Zcash.Experimental.NU8.Acceptance.SaplingInputsOpening

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.NoteTree (Node)
open Zcash.Primitives.Blake2b256.Model (hash)
open CheckedHistory (AcceptedOccurrence)
open SaplingInputs Authorization.Shielded
open SaplingAuthorization (componentOf)

/-- The selected protocol predicates and extractor functions. The old jobs
of the NU8 suffix have their own transcripts, as do the V7 per-site jobs. -/
structure CreatorModel where
  historical : SaplingCreatorModel
  oldSuffix : MixedShielded.OldRow → List Receipt → Option (List OutputWitness)
  modernSuffix : SaplingExtraction

/-- Conditional verifier and extractor events at one position and commitment
of one chosen cut. Each route is guarded by the original creator coordinate,
its retained edge or suffix transition, and that creator's exact call. -/
structure CreatorLaws (m : Meaning) (model : CreatorModel) (past : Branch.Path)
    (old : List AcceptedOccurrence) (suffix : List SuffixOccurrence) (pos : Nat) (leaf : Node) : Prop where
  nativeAncestry : Branch.BranchHistory m.sha hash m.sinsemilla Zcash.Primitives.Pedersen.Protocol.tree past
  historical : ∀ {site edge call}, SaplingOutputAt m.sha hash old pos leaf site →
    RetainedSaplingCreator m.sha hash past old site edge call → SaplingCreatorEvents model.historical call
  oldSuffix : ∀ {e i j v row o build c work replies a trees mmr oldLeaves job slot answer inputs},
    ModernOutputAt m past suffix pos leaf e i j (.old v.supported) row o build c work replies a trees mmr oldLeaves →
    OldOutputsAt c.prepared work.plan replies.shielded i v row job slot answer m.shielded inputs →
    (componentOf v).outputs[j]? = some o →
    OldOutputExtraction m.shielded job answer.receipts inputs model.oldSuffix
  modernSuffix : ∀ {e i j tx row o build c work replies a trees mmr oldLeaves v s bs slot b rep answer x},
    ModernOutputAt m past suffix pos leaf e i j (.v7 tx) row o build c work replies a trees mmr oldLeaves →
    V7BundleAt c.prepared work.plan replies.shielded i tx row v s bs slot b rep answer m.shielded →
    V7OutputAt b rep answer j o x → ProofExtraction m.shielded b rep answer.receipts model.modernSuffix

/-- Distinguish the three proof-adapter routes, without reserializing any
transaction or requiring all three routes to share a signature context. -/
inductive VerifiedCreator (m : Meaning) (model : CreatorModel) (past : Branch.Path)
    (old : List AcceptedOccurrence) (suffix : List SuffixOccurrence) (pos : Nat) (leaf : Node) : OutputWitness → Prop where
  | historical {site edge call assignment w}
      (verified : VerifiedRetainedSaplingCreator m.sha hash past old pos leaf site edge call model.historical assignment w) :
      VerifiedCreator m model past old suffix pos leaf w
  | oldSuffix {e i j v row o build c work replies a trees mmr oldLeaves job slot answer inputs assignment input span w}
      (origin : ModernOutputAt m past suffix pos leaf e i j (.old v.supported) row o build c work replies a trees mmr oldLeaves)
      (use : OldOutputsAt c.prepared work.plan replies.shielded i v row job slot answer m.shielded inputs)
      (returned : model.oldSuffix job answer.receipts = some assignment)
      (indexed : (componentOf v).outputs[j]? = some o ∧
        inputs[j]? = some input ∧ (componentOf v).outputProofs[j]? = some span)
      (opening : SaplingOutputOpening (algorithms m.shielded).outputProof v.bytes j leaf input span assignment w) :
      VerifiedCreator m model past old suffix pos leaf w
  | v7 {e i j tx row o build c work replies a trees mmr oldLeaves v s bs slot b rep answer x assignment w}
      (origin : ModernOutputAt m past suffix pos leaf e i j (.v7 tx) row o build c work replies a trees mmr oldLeaves)
      (use : V7BundleAt c.prepared work.plan replies.shielded i tx row v s bs slot b rep answer m.shielded)
      (selected : V7OutputAt b rep answer j o x)
      (returned : Extracted b rep answer.receipts model.modernSuffix assignment)
      (opening : SaplingOutputOpening (algorithms m.shielded).outputProof tx.cursor.bytes
        j leaf (rep.output x) x.proof assignment.outputs w) :
      VerifiedCreator m model past old suffix pos leaf w

theorem acceptedFormat {m q child build c work replies a trees mmr} {i : Nat}
    {tx : Block.Wire.Tx} {row : Coins.Resolved}
    (step : Transition m q child build c work replies a trees mmr)
    (atTx : c.prepared.block.view.transactions[i]? = some tx) (atRow : c.prepared.proposal.rows[i]? = some row) :
    (∃ v b, tx = .old (v : ActionAuthorization.TxView).supported ∧ row.frame.body = .old b) ∨
    (∃ v joined digests, tx = .v7 v ∧ row.frame.body = .modern joined digests) := by
  obtain ⟨_, actual, sig, scheduled, _, atActual, _, _, _, _, _, _, _, _, dispatch⟩ := step.shielded.original i tx atTx
  have same := Option.some.inj (atActual.symm.trans atRow)
  subst actual
  cases tx with
  | old v =>
    cases body : row.frame.body with
    | old b =>
      cases v <;> first
      | exact .inl ⟨ActionAuthorization.TxView.v5 _, b, rfl, rfl⟩
      | exact .inl ⟨ActionAuthorization.TxView.v6 _, b, rfl, rfl⟩
      | (simp only [MixedShielded.row] at dispatch; split at dispatch <;> contradiction)
    | modern v' digests =>
      cases v <;> simp only [MixedShielded.row,body] at dispatch <;> split at dispatch <;> contradiction
  | v7 v =>
    cases body : row.frame.body with
    | old b => simp only [MixedShielded.row,body] at dispatch; split at dispatch <;> contradiction
    | modern joined digests => exact .inr ⟨v,joined,digests,rfl,rfl⟩

theorem OutputOrigin.verify {m model past old suffix pos leaf}
    (origin : OutputOrigin m past old suffix pos leaf) (laws : CreatorLaws m model past old suffix pos leaf) :
    ∃ w, VerifiedCreator m model past old suffix pos leaf w := by
  cases origin with
  | historical source retained =>
    obtain ⟨assignment,w,verified⟩ := retained.verify source (laws.historical source retained)
    exact ⟨w,.historical verified⟩
  | @modern e i j tx row o build c work replies a trees mmr oldLeaves origin =>
    have step := origin.step
    have atRow := origin.rowAt
    have installed := origin.output
    rcases acceptedFormat step installed.transaction atRow with ⟨v,b,rfl,body⟩ | ⟨v,joined,digests,rfl,body⟩
    · obtain ⟨job,k,answer,inputs,use,atEffect⟩ := oldOutputsAtOriginal step installed.transaction atRow body installed.output
      obtain ⟨assignment,input,proof,w,returned,atInput,atProof,opening⟩ :=
        use.outputOpening (laws.oldSuffix origin use atEffect) installed.output installed.encoded
      exact ⟨w,.oldSuffix origin use returned ⟨atEffect,atInput,atProof⟩ opening⟩
    · have output := installed.output
      rw [ProtocolPedersen.originalSaplingOutputs,body] at output
      cases own : joined.shielded.sapling with
      | none => simp [own] at output
      | some creator =>
        obtain ⟨s,bs,k,b,rep,answer,use,bEq⟩ := v7BundleAt step installed.transaction atRow body own
        obtain ⟨x, selected⟩ := use.outputAt (by simpa only [own,Option.elim_some,bEq] using output)
        obtain ⟨assignment, extracted⟩ := use.extract (laws.modernSuffix origin use selected)
        obtain ⟨w,opening⟩ := use.outputOpening selected extracted installed.encoded
        exact ⟨w,.v7 origin use selected extracted opening⟩

/-- The creator's concrete statement is a consequence of verification at
that origin; extracting u does not assert equality of full points. -/
theorem VerifiedCreator.statement {m model past old suffix pos leaf w}
    (creator : VerifiedCreator m model past old suffix pos leaf w) :
    ∃ inputs, inputs.cmu = leaf ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w := by
  cases creator with
  | historical verified => exact ⟨_,verified.verified.commitment,verified.verified.meaning⟩
  | oldSuffix _ _ _ _ opening | v7 _ _ _ _ opening => exact ⟨_,opening.commitment,opening.meaning⟩

theorem VerifiedCreator.openingOrFailure {m model past old suffix i} {w : SpendWitness} {creator : OutputWitness}
    (verified : VerifiedCreator m model past old suffix w.path.position.toNat w.oldCommitment.u creator)
    (spend : SpendMeaning Coordinates.group Concrete.primitives i w) :
    SaplingOpening.Agrees creator w ∨ SaplingOpening.ExtractionAmbiguity creator w ∨ SaplingOpening.BindingFailure creator w := by
  obtain ⟨inputs,same,output⟩ := verified.statement
  exact SaplingOpening.openingOrFailure output spend
    (cmu := encodeBase w.oldCommitment.u) ((decodeBase_encodeBase _).trans (congrArg some same.symm)) rfl

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
