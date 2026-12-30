module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Creators
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Selection

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Types Zcash.Pools.Sapling.Statement Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Encoding.Fields (Span)
open Zcash.Transaction.Digest.V7 (Joined Computed)
open Authorization.Shielded (Bundle SaplingPlan SaplingRepresentation Spend SaplingExtraction SaplingExtractionLaws)
open SaplingInputs (V7BundleAt V7SpendAt)
open SaplingAuthorization (Witnesses)

/-- The selected original Spend, before interpreting a proof witness. Both
signed contexts, the exact typed plan rows and receipts, and the same parent
history belong to one reached transition. -/
structure AcceptedSpend (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence) (q : Scope)
    (child : State) (c : Economics.Candidate) (work : Work) (replies : Answers)
    (i j : Nat) (tx : Zcash.Transaction.V7.Envelope.View) (row : Coins.Resolved) (v : Joined)
    (s : Computed) (bs : List Bundle) (k : Nat) (b : SaplingPlan) (rep : SaplingRepresentation)
    (e : MixedShielded.Evidence) (effect : Zcash.Pools.Sapling.WireV5.Spend.View) (x : Spend) (a : Span) : Prop where
  bundle : V7BundleAt c.prepared work.plan replies.shielded i tx row v s bs k b rep e m.shielded
  verifier : V7SpendAt i row v s b rep e j effect x
  state : SpendStateAt m past recent q child c work i j row v b.source effect a
  anchor : decodeBase (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) = some (rep.spend x).anchor
  parent : Parent m past recent q.before

theorem selectSpend {m past recent q child build c work replies authorized trees mmr} {i j : Nat}
    {tx : Zcash.Transaction.V7.Envelope.View} {row : Coins.Resolved} {v : Joined} {digests}
    {owner : V7Sapling} {effect : Zcash.Pools.Sapling.WireV5.Spend.View}
    (parent : Parent m past recent q.before)
    (step : Transition (ProtocolPedersen.meaning m) q child build c work replies authorized trees mmr)
    (atTx : c.prepared.block.view.transactions[i]? = some (.v7 tx))
    (atRow : c.prepared.proposal.rows[i]? = some row) (body : row.frame.body = .modern v digests)
    (present : v.shielded.sapling = some owner) (hit : owner.body.effects.spends[j]? = some effect) :
    ∃ s bs k b rep e x a, (b : SaplingPlan).source = owner ∧
      AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a := by
  obtain ⟨s,bs,k,b,rep,e,use,owned⟩ := SaplingInputs.v7BundleAt step atTx atRow body present
  have atEffect : b.source.body.effects.spends[j]? = some effect := by rwa [owned]
  obtain ⟨x, selected⟩ := use.spendAt atEffect
  obtain ⟨a, span, decoded⟩ := use.anchorAt selected
  have ord : row.frame.request.ordinal = i := congrArg Coins.Occurrence.ordinal use.source.coins.request
  exact ⟨s,bs,k,b,rep,e,x,a,owned,use,selected,
    spendStateAt parent step atRow ord body use.owner atEffect span,decoded,parent⟩

variable {m past recent q child c work replies i j tx row v s bs k b rep e effect x a}

/-- The checked Spend supplies an eligible registration in its actual
parent. A client may also select a different eligible registration of the
same anchor explicitly, without identifying two cuts by root equality. -/
theorem AcceptedSpend.anchorRegistration
    (accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a) :
    ∃ old suffix, AnchorRegistration past recent (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) old suffix := by
  obtain ⟨old,suffix,cut⟩ := accepted.state.cut
  exact ⟨old,suffix,cut.registration⟩

/-- Both the zero and nonzero branches use this one ordered proof assignment.
Binding, when needed for stronger accounting, is a separate premise. -/
structure ConcreteSpend {m past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    (accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    (extract : SaplingExtraction) (assignment : Witnesses) (w : SpendWitness) : Prop where
  assignmentAt : SaplingInputs.Extracted b rep e.receipts extract assignment
  atWitness : assignment.spends[j]? = some w
  meaning : SpendMeaning Coordinates.group Concrete.primitives (rep.spend x) w
  equations : Concrete.SpendEquations (rep.spend x) w
  nullifier : effect.nullifier = (Concrete.derive w).nullifier

theorem AcceptedSpend.extract (accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a)
    {extract} (laws : SaplingInputs.ProofExtraction m.shielded b rep e.receipts extract) :
    ∃ assignment w, ConcreteSpend accepted extract assignment w := by
  obtain ⟨assignment,extracted⟩ := accepted.bundle.extract laws
  obtain ⟨w,atW,meaning,equations,nf⟩ := accepted.verifier.extracted extracted
  exact ⟨assignment,w,extracted,atW,meaning,equations,nf⟩

/-- The native-retained route gives the exact native signature predicates;
this statement is not a request for native signature truth on the local route. -/
theorem AcceptedSpend.verified (accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a) :
    (SaplingInputs.algorithms m.shielded).spendAuthorization (rep.spend x).rk x.auth.message x.auth.signature ∧
    (SaplingInputs.algorithms m.shielded).bindingAuthorization (Authorization.Shielded.saplingBindingKey
      Coordinates.group b rep) b.binding.message b.binding.signature :=
  ⟨(accepted.bundle.verified.spend j x accepted.verifier.plan).2,accepted.bundle.verified.binding⟩

theorem AcceptedSpend.localAuthority
    (accepted : AcceptedSpend (RedJubjub.meaning m) past recent q child c work replies i j tx row v s bs k b rep e effect x a) :
    Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature :=
  accepted.bundle.protocolSpend accepted.verifier

variable {accepted : AcceptedSpend m past recent q child c work replies i j tx row v s bs k b rep e effect x a}
  {extract assignment w}

/-- At the specific chosen anchor the nonzero case gives a local compression
failure or an original creator with its associated Output witness. The zero
case needs none of those creator proof laws to derive its state consequences. -/
theorem ConcreteSpend.nonzero {old suffix model}
    (spend : ConcreteSpend accepted extract assignment w)
    (anchor : AnchorRegistration past recent (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) old suffix)
    (positive : w.value ≠ 0)
    (laws : CreatorLaws m model past old suffix w.path.position.toNat w.oldCommitment.u) :
    PathDiscrepancy old suffix w ∨ ∃ creator,
      VerifiedCreator m model past old suffix w.path.position.toNat w.oldCommitment.u creator ∧
      (SaplingOpening.Agrees creator w ∨ SaplingOpening.ExtractionAmbiguity creator w ∨
        SaplingOpening.BindingFailure creator w) := by
  have cut := accepted.parent.anchorCut anchor
  rcases cut.originOrDiscrepancy accepted.parent laws.nativeAncestry accepted.anchor spend.meaning positive with origin | discrepancy
  · obtain ⟨creator, verified⟩ := origin.verify laws
    exact .inr ⟨creator,verified,verified.openingOrFailure spend.meaning⟩
  · exact .inl discrepancy

theorem ConcreteSpend.ordinary {old suffix model}
    (spend : ConcreteSpend accepted extract assignment w)
    (anchor : AnchorRegistration past recent (ShieldedState.anchorValue b.source.owner.authCursor.bytes a) old suffix)
    (positive : w.value ≠ 0)
    (laws : CreatorLaws m model past old suffix w.path.position.toNat w.oldCommitment.u)
    (noCollision : ¬ PathDiscrepancy old suffix w)
    (unambiguous : ∀ creator, VerifiedCreator m model past old suffix w.path.position.toNat w.oldCommitment.u creator →
      ¬ SaplingOpening.ExtractionAmbiguity creator w)
    (binding : ∀ creator, VerifiedCreator m model past old suffix w.path.position.toNat w.oldCommitment.u creator →
      ¬ SaplingOpening.BindingFailure creator w) :
    ∃ creator, VerifiedCreator m model past old suffix w.path.position.toNat w.oldCommitment.u creator ∧
      SaplingOpening.Agrees creator w := by
  obtain ⟨creator,verified,outcome⟩ := (spend.nonzero anchor positive laws).resolve_left noCollision
  exact ⟨creator,verified,outcome.resolve_right (fun failure => failure.elim (unambiguous _ verified) (binding _ verified))⟩

/-- Zero waives membership only. There is no claim of an allocated position
or creator at this boundary, and no separate witness for the insertion. -/
theorem ConcreteSpend.zero {extract assignment w}
    {accepted : AcceptedSpend (RedJubjub.meaning m) past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    (spend : ConcreteSpend accepted extract assignment w) (value : w.value = 0) :
    w.value = 0 ∧ Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth (rep.spend x).rk x.auth.message.val x.auth.signature ∧
    Concrete.SpendEquations (rep.spend x) w ∧
    (Concrete.derive w).nullifier ∉ keys (Branch.occurrences past) recent ++
      (ShieldedState.Inventory.keys .sapling work.effects.rows).take (spendOffset work.effects.rows i j) ∧
    child.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier ∧
    AccountingAt q.before child c work.effects.rows i row v b.source.owner.balance :=
  ⟨value,accepted.localAuthority,spend.equations,(accepted.state.current spend.nullifier).1,
    (accepted.state.current spend.nullifier).2,accepted.state.accounted⟩

/-- The same assignment that furnished the selected Spend supplies the net
value *at this exact ordinal*. Other transactions keep their own effects. -/
theorem ConcreteSpend.installedBalance {extract assignment w}
    {accepted : AcceptedSpend (RedJubjub.meaning m) past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    (spend : ConcreteSpend accepted extract assignment w)
    (binding : SaplingExtractionLaws Coordinates.group b rep (RedJubjub.algorithms m.shielded)
      Concrete.primitives RedJubjub.red e.receipts extract) :
    Fees.delta v.envelope 2 = assignment.net ∧
    child.sapling.valueBalance = q.before.sapling.valueBalance -
      (((work.effects.rows.take i).map (·.balance .sapling)).sum + assignment.net +
        ((work.effects.rows.drop (i+1)).map (·.balance .sapling)).sum) := by
  have net := accepted.bundle.net spend.assignmentAt binding
  exact ⟨net,(accepted.state.accounted.delta.trans net) ▸ accepted.state.accounted.installed⟩

theorem ConcreteSpend.checkedSteps {extract assignment w build auth trees mmr}
    {accepted : AcceptedSpend (RedJubjub.meaning m) past recent q child c work replies i j tx row v s bs k b rep e effect x a}
    (spend : ConcreteSpend accepted extract assignment w)
    (step : Transition (ProtocolPedersen.meaning (RedJubjub.meaning m)) q child build c work replies auth trees mmr)
    (binding : SaplingExtractionLaws Coordinates.group b rep (RedJubjub.algorithms m.shielded)
      Concrete.primitives RedJubjub.red e.receipts extract) :
    Fees.delta v.envelope 2 = assignment.net ∧
    Coins.EconomicPoolSteps q.before.profile.consensus q.before.balances.physical
      c.prepared.proposal.economics.rows child.balances.physical := by
  obtain ⟨net,_,_,_,_,_,_,_,_,steps,_⟩ := SaplingInputs.v7PairedInstalledNet
    (m := ProtocolPedersen.meaning m) step accepted.bundle spend.assignmentAt binding
  exact ⟨net,steps⟩

/-- A deterministic concrete PRF result is present at the exact global
Spend index in the *child* history. This can later be compared with another
selected insertion using `Parent.samePreimageInsertion`. -/
theorem ConcreteSpend.installedIndex (spend : ConcreteSpend accepted extract assignment w) :
    let next := SuffixOccurrence.ofTransition q c work replies child
    (keys (Branch.occurrences past) (next :: recent))[
      (keys (Branch.occurrences past) recent).length + spendOffset work.effects.rows i j]? =
      some (Concrete.derive w).nullifier := by
  intro next
  rw [keys_cons, ← spend.nullifier]
  exact accepted.state.insert.global

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
