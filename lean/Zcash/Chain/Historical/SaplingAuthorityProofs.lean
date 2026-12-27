module

public import Zcash.Chain.Historical.SaplingProvenanceProofs
public import Zcash.Pools.Sapling.Statement.Concrete

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Pools.Sapling.Statement

/-- The selected verifier/circuit meanings must refer to the concrete
statement. This instantiation does not prove a circuit or extract a witness. -/
theorem AcceptedUse.concreteStatements {hash result raw source receipt plan native alg red}
    (use : AcceptedUse hash result raw source receipt plan) (adapter : AdapterMeaning native receipt)
    (sound : BatchSound native alg source.job (plan.batch source))
    (meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red) :
    Statements Coordinates.group Concrete.primitives red raw source plan :=
  use.statements adapter sound Jubjub.laws meaning

end Zcash.Validation.Historical.SaplingAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (Span)
open Zcash.Chain.Historical
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization
open ActionAuthorization (TxView)
open MixedBlockValidation (Accepted)
open Zcash.Primitives.Pedersen.Protocol (tree)

/-- Public association, with no verifier meaning. The position in the Spend
array and the parent anchor cut are not the witness's note position. -/
structure ConcreteSpendAt (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray) (time : Nat) (result : Accepted)
    (ordinal index : Nat) (tx : Transaction) (transaction : TxView) (spend : Zcash.Pools.Sapling.Spend)
    (source : Occurrence) (receipt : Receipt) (plan : Plan) (inputs : SpendInputs) (proof signature : Span) : Prop where
  state : SaplingSpendAt sha hash tree blocks before raw result ordinal index tx spend
  accounting : AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction source receipt plan
  indexed : plan.spends[index]? = some inputs
  nullifier : inputs.nullifier = spend.nullifier
  anchor : decodeBase spend.anchor = some inputs.anchor
  proofAt : source.component.spendProofs[index]? = some proof
  signatureAt : source.component.spendAuthSigs[index]? = some signature
  sharedAnchor : (plan.batch source).anchor = some spend.anchor
  nativeRow : (plan.batch source).spends[index]? = some (spendCall raw inputs (proof, signature))

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {source : Occurrence} {receipt : Receipt} {plan : Plan} {inputs : SpendInputs} {proof signature : Span}

/-- The very same original nullifier that is fresh at the checked insertion
cut and installed in state is computed by the concrete witness derivation.
For zero-valued old notes, `SpendMeaning` still permits the path waiver;
no historical creation, uniqueness or authenticated note position follows. -/
theorem ConcreteSpendAt.witness {native alg red}
    (atSpend : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (adapter : AdapterMeaning native receipt) (sound : BatchSound native alg source.job (plan.batch source))
    (meaning : VerifierMeaning Coordinates.group alg Concrete.primitives red) :
    inputs.Admitted Coordinates.group ∧
      RedJubjub.SpendValid Coordinates.group red inputs.rk plan.message (signature.extract raw) ∧
      ∃ w, SpendMeaning Coordinates.group Concrete.primitives inputs w ∧ Concrete.SpendEquations inputs w ∧
        spend.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨_, sig, _, atSig, admitted, ⟨w, witness⟩, auth⟩ :=
    (atSpend.accounting.use.concreteStatements adapter sound meaning).spend index inputs atSpend.indexed
  have sameSig : sig = signature := Option.some.inj (atSig.symm.trans atSpend.signatureAt)
  have equations := Concrete.spendEquations witness
  exact ⟨admitted, sameSig ▸ auth, w, witness, equations, atSpend.nullifier.symm.trans equations.nullifier⟩

/-- Select the actual original V5/V6 row before assuming anything about
native proof soundness. `ConcreteSpendAt.witness` then takes the meanings for
that exact receipt and batch. This works for either fixed execution route. -/
theorem FixedSaplingStep.concreteSpend (history : FixedSaplingHistory sha hash tree blocks before)
    (observed : FixedSaplingStep sha hash tree before raw time result)
    (initial : InitialRootAgreement tree before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingSpends[index]? = some spend) :
    ∃ source receipt plan inputs proof signature,
      ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
        source receipt plan inputs proof signature := by
  obtain ⟨state, ⟨source, receipt, plan, inputs, proof, signature, accounting, row,
    nf, anchor, proofAt, signatureAt, shared, nativeRow⟩⟩ := observed.verifiedSpend history initial atTx indexed selected
  exact ⟨source, receipt, plan, inputs, proof, signature,
    ⟨state, accounting, row, nf, anchor, proofAt, signatureAt, shared, nativeRow⟩⟩

/-- Independently select a retained anchor occurrence by its index, even if
its root also occurs at another cut. It witnesses eligibility, not creation. -/
theorem ConcreteSpendAt.retainedAnchor
    (atSpend : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (history : FixedSaplingHistory sha hash tree blocks before) (initial : InitialRootAgreement tree before.profile)
    {n : Nat} (registered : (SaplingHistory.anchorValues before.profile blocks)[n]? = some spend.anchor) :
    ∃ cut, FixedSaplingHistory sha hash tree (blocks.take n) cut ∧ cut.profile = before.profile ∧
      cut.height = n ∧ cut.sapling.current.root = spend.anchor ∧ SaplingHistory.Inventory (blocks.take n) cut ∧
      SaplingTreeAt tree (blocks.take n) cut ∧ decodeBase cut.sapling.current.root = some inputs.anchor := by
  obtain ⟨cut, retained, profile, height, root, inventory, treeAt⟩ := history.recordedTree initial registered
  exact ⟨cut, retained, profile, height, root, inventory, treeAt, root.symm ▸ atSpend.anchor⟩

end Zcash.Validation.Historical.UtxoProvenance
