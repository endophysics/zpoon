module

public import Zcash.Chain.Historical.SaplingLifecycle
meta import Zcash.Chain.Historical.SaplingLifecycle.Path

public section

namespace Downstream.SaplingLifecycle

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Primitives.Pedersen.Protocol (tree canonicalBits)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization (BalanceModel VerifierMeaning)
open ActionAuthorization (TxView)

/-- The selected edge and its original V5/V6 Spend belong to the result of
publication, not to the formerly active branch. -/
theorem publishedSpend {p : Branch.Interpreters} {root : Branch.Path} {s : Selection.Book}
    {check : Branch.Checker Id} {key : Selection.Ticket} {heightIndex ordinal index : Nat} {edge : Branch.Edge}
    {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend} {model : BalanceModel}
    (managed : Selection.Managed p root s) (sound : Branch.Refines p check)
    (fixed : p.pedersen = tree) (success : (Selection.publish check s key).status = .published)
    (owned : (Selection.publish check s key).book.current.active.records.reverse[heightIndex]? = some edge)
    (initial : InitialRootAgreement tree edge.before.profile)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atView : edge.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (atSpend : tx.saplingSpends[index]? = some spend)
    (concrete : model.primitives = Concrete.primitives) (protocol : model.Protocol Coordinates.group)
    (events : SaplingEventsAt model p.blake edge.result edge.source.raw ordinal) :
    ∃ call ws w, RetainedSaplingLifecycle p.sha p.blake p.sinsemilla
      (Selection.publish check s key).book.current.active heightIndex edge ordinal index tx transaction spend call model ws w :=
  publishedSaplingLifecycle managed sound fixed success owned initial atTx atView atSpend concrete protocol events

/-- Read the origin alternative at the specified earlier registration. The
cut index is unrelated to the Spend index and to the witness's note position. -/
theorem origin {sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w}
    (selected : RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w)
    (initial : InitialRootAgreement tree edge.before.profile) {n : Nat}
    (registered : (SaplingHistory.anchorValues edge.before.profile ((Branch.occurrences path).take heightIndex))[n]? = some spend.anchor)
    (positive : w.value ≠ 0) :
    let blocks := (Branch.occurrences path).take heightIndex
    ∃ cut, RetainedSaplingAnchor sha hash blocks edge.before spend.anchor call.inputs.anchor n cut ∧
      (SaplingByteOrigin sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u ∨
        SaplingPathCollision (blocks.take n) w) := by
  obtain ⟨cut, atCut⟩ := selected.accepted.anchorChoice initial registered
  exact ⟨cut, atCut, selected.accepted.originOrCollision atCut positive⟩

/-- The ordinary case with separate, local path and opening exclusions.
Read the creator from the chosen past cut but use freshness at the actual
spending block. The selected extracted amount also appears in the installed
balance consequence, not in an additional premise. -/
theorem ordinary {sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w}
    (selected : RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w)
    (initial : InitialRootAgreement tree edge.before.profile) {n : Nat}
    (registered : (SaplingHistory.anchorValues edge.before.profile ((Branch.occurrences path).take heightIndex))[n]? = some spend.anchor)
    (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (((Branch.occurrences path).take heightIndex).take n) w)
    (modern : ∀ site, SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
      w.path.position.toNat w.oldCommitment.u site → ModernSaplingCreator sha hash site)
    (meaning : VerifierMeaning Coordinates.group model.algorithms Concrete.primitives model.red)
    (events : ∀ site creator, SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
      w.path.position.toNat w.oldCommitment.u site →
      SelectedSaplingCreator sha hash (((Branch.occurrences path).take heightIndex).take n)
        site creator → SaplingCreatorEvents model creator)
    (unambiguous : ∀ site creator inventory opening,
      VerifiedSaplingCreator sha hash (((Branch.occurrences path).take heightIndex).take n) w.path.position.toNat
        w.oldCommitment.u site creator model inventory opening → ¬ SaplingOpening.ExtractionAmbiguity opening w)
    (binding : ∀ site creator inventory opening,
      VerifiedSaplingCreator sha hash (((Branch.occurrences path).take heightIndex).take n) w.path.position.toNat
        w.oldCommitment.u site creator model inventory opening → ¬ SaplingOpening.BindingFailure opening w) :
    let blocks := (Branch.occurrences path).take heightIndex
    let txs := edge.result.commitments.projection.block.transactions
    ∃ cut site creator inventory opening,
      RetainedSaplingAnchor sha hash blocks edge.before spend.anchor call.inputs.anchor n cut ∧
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator model inventory opening ∧
      SaplingOpening.Agrees opening w ∧ edge.before.sapling.nullifiers[spend.nullifier]? = none ∧
      spend.nullifier = (Concrete.derive w).nullifier ∧
      RedJubjub.SpendValid Coordinates.group model.red call.inputs.rk call.plan.message
        (call.signature.extract edge.source.raw) ∧
      (PoolEffects.sourceContributions tx call.source.job.previousOutputs).sapling.delta = -ws.net ∧
      edge.after.sapling.valueBalance = edge.before.sapling.valueBalance -
        ((txs.take ordinal).map Transaction.saplingBalance).sum - ws.net -
        ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨cut, atCut⟩ := selected.accepted.anchorChoice initial registered
  obtain ⟨site, creator, inventory, opening, verified, agrees, fresh, _, _, nf, sig, _, _, installed⟩ :=
    selected.accepted.consume atCut initial positive noCollision modern meaning events unambiguous binding
  exact ⟨cut, site, creator, inventory, opening, atCut, verified, agrees, fresh, nf, sig,
    selected.accepted.transactionAccounting.2.1, installed⟩

-- A sibling at the same index (or absent altogether) cannot be selected,
-- even when its prefix and observed step are otherwise valid.
example {sha hash blocks site creator}
    (discarded : blocks[site.blockIndex]? ≠ some site.block) :
    ¬ SelectedSaplingCreator sha hash blocks site creator :=
  fun selected => discarded selected.atBlock

/-- Compare an already certified Spend against a later Spend in the added
suffix without re-extracting the earlier call, assignment or witness. -/
theorem repeatAfterExtension {sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w}
    {suffix tip j edge' ord' i' tx' view' spend' call' model' ws' w'}
    (selected : RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w)
    (extension : Branch.Forward sha hash sinsemilla tree path suffix tip)
    (other : RetainedSaplingLifecycle sha hash sinsemilla tip j edge' ord' i' tx' view' spend' call' model' ws' w')
    (later : path.records.length ≤ j) :
    SaplingNullifier.preimage w ≠ SaplingNullifier.preimage w' := by
  have within : heightIndex < path.records.length := by
    simpa using (List.getElem?_eq_some_iff.mp selected.owned).1
  apply (selected.extend extension).excludesRepeat other
  intro same
  have sameIndex := congrArg SaplingRepeat.Coordinate.block same
  change heightIndex = j at sameIndex
  omega

/-- The zero case still authorizes the exact Spend and updates the current
inventory. It requires no old path, creator, or collision exclusion. -/
theorem zeroValue {sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w}
    (selected : RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx transaction spend call model ws w)
    (zero : w.value = 0) :
    w.value = 0 ∧ RedJubjub.SpendValid Coordinates.group model.red call.inputs.rk call.plan.message
      (call.signature.extract edge.source.raw) ∧
      edge.after.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier := by
  obtain ⟨amount, _, sig, _, _⟩ := selected.accepted.zeroValue zero
  exact ⟨amount, sig, (SaplingRepeat.currentFresh selected.accepted.selected selected.accepted.meaning).2⟩

end Downstream.SaplingLifecycle

open Zcash.Pools.Sapling.NoteTree Zcash.Pools.Sapling.Statement in
open Zcash.Primitives.Pedersen.Protocol (tree canonicalBits) in
/-- A small executable diagnostic of the public, fixed-width path query API.
No fixture, secret, proof extractor or simulated receipt is involved. -/
def main : IO UInt32 := do
  let first := (layer ⟨0, by decide⟩).val
  let last := (layer ⟨31, by decide⟩).val
  let left := (queryAt tree 0 0 7 [11] 0).map fun q => (q.1.val, q.2.val)
  let right := (queryAt tree 0 1 7 [11] 0).map fun q => (q.1.val, q.2.val)
  let raw : MerkleBits := ⟨jubjubQ + 7, by decide⟩
  let congruent := raw != canonicalBits 7 && baseOfNat raw.val == 7
  let display (children : Option (Nat × Nat)) :=
    children.elim "none" (fun (l, r) => s!"{l},{r}")
  IO.println s!"sapling-lifecycle first={first} last={last} left={display left} right={display right} noncanonical-congruent={congruent}"
  return if first == 31 && last == 0 && left == some (7, 11) && right == some (11, 7) && congruent then 0 else 1
