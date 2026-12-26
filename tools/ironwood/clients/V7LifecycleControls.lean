import Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Types Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical Zcash.Experimental.NU8.ShieldedState
open Zcash.Chain.Historical.Lifecycle (CompressionFault canonicalBits)

-- Fixed data at the inventory boundary, not a purported signed block.
private def key : Hash32 := 27
private def parent : NotePoolState := emptyOrchardState
private def used : NotePoolState := {parent with nullifiers := parent.nullifiers.insert key key}
private def oldRoot : Hash32 := parent.current.root

example : Inventory.checkAnchors parent [oldRoot] = true ∧ Inventory.checkAnchors used [oldRoot] = true := by native_decide
example : ((Inventory.insertFresh parent.nullifiers [key]).map (fun ks => ks[key]?)) = some (some key) := by native_decide
example : (Inventory.insertFresh parent.nullifiers [key,key]).isNone = true := by native_decide
example : (Inventory.insertFresh used.nullifiers [key]).isNone = true := by native_decide
-- The other namespace's parent has not acquired `key` merely because this one has.
example : (Inventory.insertFresh parent.nullifiers [key]).isSome = true := by native_decide

private def toy : Primitives := ⟨fun _ _ => .identity, fun _ _ _ => none, fun _ _ => none, fun _ _ => 0⟩
private def zeroPath : MerklePath := ⟨List.replicate 32 0, by simp, 0⟩

-- The permissive exceptional case does not imply equality of the leaf with padding
-- or an occupied index. It can admit a path even for an inconsistent anchor.
example : zeroPath.Valid toy 0 7 := by
  change ∃ a b : ScalarBits, _
  exact ⟨0,0,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

-- A noncanonical circuit representative may decode to the same exact node.
private def highZero : ScalarBits := ⟨pallasQ, by decide⟩
example : baseOfNat highZero.val = 0 ∧
    CompressionFault toy ⟨0, by decide⟩ (highZero,0) (canonicalBits 0,0) :=
  ⟨Fin.ext (Nat.mod_self _), .noncanonical (.inl (Nat.le_refl _))⟩

-- Both affine points really satisfy y²=x³+5 at x = -1.
private def pt : NonidentityPoint :=
  ⟨.affine ⟨pallasQ-1, by decide⟩ 2 (by decide) (by decide) (by decide), by intro h; cases h⟩
private def opposite : Point :=
  .affine ⟨pallasQ-1, by decide⟩ ⟨pallasQ-2, by decide⟩ (by decide) (by decide) (by decide)
example : pt.val.extract = opposite.extract ∧ pt.val ≠ opposite := ⟨rfl, by decide⟩

-- Model construction, not a purported native proof. Note commitment is
-- defined, but incoming-key and path compression take the exceptional case.
private def model : Primitives :=
  {toy with sinsemillaCommit := fun d _ _ =>
    if d = "z.cash:Orchard-NoteCommit" then some pt.val else none}
private def witness (amount : UInt64) (key : BaseField) : AuxiliaryInputs :=
  ⟨zeroPath, pt, pt, amount, 0, 0, 0, pt.val, 0, pt, key, 0, pt, pt, 0, 0, 0, 0⟩
private def publicRow (amount : UInt64) (key : BaseField) : PublicInputs :=
  let w := witness amount key
  let g := Zcash.Primitives.Pallas.group
  ⟨7, g.commit w.rcv.toScalar w.net, model.deriveNullifier g w.nk w.rhoOld w.psiOld w.cmOld,
    g.add w.ak.val (g.scale w.alpha.toScalar g.spendBase), pt.val.extract, amount != 0, false, some true⟩
private theorem relation (amount : UInt64) (key : BaseField) :
    ActionRelation Zcash.Primitives.Pallas.group model .postNu63 (publicRow amount key) (witness amount key) := by
  refine ⟨rfl,.inl rfl,.inr ?_,rfl,rfl,rfl,.inl rfl,.inl rfl,?_,.inl rfl,fun _ => .inr ⟨rfl,rfl⟩⟩
  · change ∃ a b : ScalarBits, _
    exact ⟨canonicalBits pt.val.extract,0,
      Zcash.Chain.Historical.Lifecycle.decode_canonicalBits _,rfl,.inl ⟨rfl,rfl⟩⟩
  · by_cases zero : amount = 0
    · exact .inl zero
    · exact .inr (by simp [publicRow,zero])

-- Positive old value, defined note, a padded (unoccupied) position, but
-- exceptional compression. No admitted origin follows from validity.
example : ActionRelation Zcash.Primitives.Pallas.group model .postNu63 (publicRow 1 0) (witness 1 0) ∧
    (witness 1 0).oldValue ≠ 0 ∧ (witness 1 0).oldCommitment model = some pt.val ∧
    ([] : List NoteTree.Node)[(witness 1 0).path.position.toNat]? = none ∧
    (witness 1 0).path.Valid model pt.val.extract 7 :=
  ⟨relation _ _,by decide,rfl,rfl,(relation 1 0).path_of_nonzero (by decide)⟩

-- Neither sign of the tree's actual padding word (x = 2) decodes to a
-- Pallas point. Do not invent a signed, nonexceptional old-note opening.
#guard (Zcash.Primitives.Pallas.decode 2).isNone
#guard (Zcash.Primitives.Pallas.decode (BitVec.ofNat 256 (2^255+2))).isNone

-- Both flags disabled, but a full relation and two genuine row positions.
-- Renumbering the swapped auxiliaries cannot repair the old-value clause.
example : OrderedActions (ActionRelation Zcash.Primitives.Pallas.group model .postNu63)
      [publicRow 0 0,publicRow 1 0] [witness 0 0,witness 1 0] ∧
    (publicRow 0 0).enableSpends = false ∧ (publicRow 0 0).enableOutputs = false ∧
    ¬ OrderedActions (ActionRelation Zcash.Primitives.Pallas.group model .postNu63)
      [publicRow 0 0,publicRow 1 0] [witness 1 0,witness 0 0] := by
  refine ⟨.cons (relation _ _) (.cons (relation _ _) .nil),rfl,rfl,?_⟩
  intro exchanged
  cases exchanged with
  | cons first _ => exact (show (witness 1 0).oldValue ≠ 0 by decide) (first.oldValue_of_disabled rfl)

-- Equal nonexceptional old openings and two valid model Actions still do
-- not imply the separate authority-consistency premise.
example : ActionRelation Zcash.Primitives.Pallas.group model .postNu63 (publicRow 1 0) (witness 1 0) ∧
    ActionRelation Zcash.Primitives.Pallas.group model .postNu63 (publicRow 1 1) (witness 1 1) ∧
    Zcash.Chain.Historical.Lifecycle.old (witness 1 0) = Zcash.Chain.Historical.Lifecycle.old (witness 1 1) ∧
    (witness 1 0).nk ≠ (witness 1 1).nk := ⟨relation _ _,relation _ _,rfl,by decide⟩

#eval "inventory and permissive-path model controls passed"
