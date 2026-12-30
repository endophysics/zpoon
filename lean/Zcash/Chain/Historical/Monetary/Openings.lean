module

public import Zcash.Chain.Historical.Monetary.Shielded
public import Zcash.Chain.Historical.Monetary.InventoryCut
public import Zcash.Chain.Historical.SaplingLifecycle.Nullifier

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open UtxoProvenance

namespace SaplingMatch

open Zcash.Pools.Sapling.Statement

/-- Compare the selected creator from the same transaction witness family that
contributes to the inventory. Neither the old note value nor `cmu` alone
licenses replacing its original Output witness. -/
theorem creator {sha hash blocks e ordinal tx ws} {site : SaplingOutputCoordinate}
    {o : OutputWitness} {s : SpendWitness} {i : SpendInputs}
    (opened : SaplingOpened e ordinal tx ws)
    (edge : Branch.occurrence e = site.block)
    (owner : ordinal = site.ordinal) (transaction : tx = site.tx)
    (origin : SaplingOutputAt sha hash blocks s.path.position.toNat s.oldCommitment.u site)
    (chosen : ws.outputs[site.index]? = some o)
    (spend : SpendMeaning Coordinates.group Concrete.primitives i s)
    (unambiguous : ¬ SaplingOpening.ExtractionAmbiguity o s)
    (binding : ¬ SaplingOpening.BindingFailure o s) :
    SaplingOpening.Agrees o s ∧ o.value = s.value := by
  have actual : tx.saplingCommitments[site.index]? = some site.cmu := transaction.symm ▸ origin.atOutput
  obtain ⟨_, returned, hit, relation, decoded⟩ := opened.outputAt actual
  cases Option.some.inj (hit.symm.trans chosen)
  have same := SaplingOpening.agreeOfExclusions relation spend decoded origin.encoded unambiguous binding
  exact ⟨same, congrArg SaplingOpening.Message.value same.message⟩

/-- Authority consistency concerns the actual encoded nullifier input, not
an assumption of double-spend exclusion or ideal hash injectivity. -/
theorem key {o : OutputWitness} {first second : SpendWitness} {pos : Nat} {a b : Hash32}
    (left : SaplingOpening.Agrees o first) (right : SaplingOpening.Agrees o second)
    (posA : first.path.position.toNat = pos) (posB : second.path.position.toNat = pos)
    (authority : SaplingNullifier.KeyConsistent first second)
    (wireA : a = (Concrete.derive first).nullifier) (wireB : b = (Concrete.derive second).nullifier) : a = b :=
  wireA.trans ((SaplingNullifier.repeatPreimage
    (SaplingNullifier.sameNotePreimage left right posA posB authority)).trans wireB.symm)

/-- Matching a pre-cut note uses its selected initial opening and key, not
an inference of earlier issuance from the modern spender's proof. -/
theorem initial {p : Zcash.Pools.Orchard.Statement.Primitives} {note : Note} {o : OutputWitness}
    {old s : SpendWitness} {i : SpendInputs} {wire : Hash32}
    (certified : InitialOpening p note (.sapling o i old))
    (agrees : SaplingOpening.Agrees o s) (position : s.path.position.toNat = note.occurrence.position)
    (authority : SaplingNullifier.KeyConsistent s old) (derived : wire = (Concrete.derive s).nullifier) :
    note.occurrence.pool = .sapling ∧ s.value.toNat = note.value ∧
      wire = (InitialWitness.sapling o i old).key p := by
  cases certified with
  | sapling pool _ value oldAgrees oldPos _ =>
    exact ⟨pool, (congrArg (fun m : SaplingOpening.Message => m.value.toNat) agrees.message).symm.trans value.symm,
      key agrees oldAgrees position oldPos authority derived rfl⟩

end SaplingMatch

namespace ActionMatch

open Zcash.Pools.Orchard.Statement
open ActionAuthorization (Pool)
open Zcash.Pools.Orchard.Historical (Bundle)

private theorem wireKey {key : Hash32} {field : BaseField} (decoded : decodeBase key = some field) :
    key = encodeBase field := by
  apply BitVec.eq_of_toNat_eq
  exact ((decodeBase_eq_some_iff _ _).mp decoded).trans (encodeBase_value _).symm

/-- Resolve an authenticated earlier creator using exactly the witness that
was counted when that original Action was created. This accepts the same
route-neutral opening object for local and native creators. -/
theorem creator {g p h parent pool k s c ordinal tx bundle source plan ws} {sha}
    {r i} {aux : AuxiliaryInputs}
    (opened : ActionOpened g p h.blake c.edge pool ordinal tx bundle source plan ws)
    (projection : MixedBlockProjection.Source sha h.blake ⟨c.edge.source.raw, 0, c.edge.source.raw.size⟩
      c.edge.result.commitments.projection)
    (ordinal_eq : ordinal = c.site.txIndex)
    (location : Lifecycle.Located h parent pool k s c)
    (spend : ActionRelation g p r i s) (chosen : ws[c.site.index]? = some aux)
    (binding : ∀ use, plan.actions[c.site.index]? = some use → ¬ Lifecycle.OpeningFailure p use.inputs aux s) :
    ∃ use, plan.actions[c.site.index]? = some use ∧ Lifecycle.created use.inputs aux = Lifecycle.old s ∧
      s.oldCommitment p = some s.cmOld ∧ aux.newValue = s.oldValue := by
  have atTx := opened.atTx
  rw [ordinal_eq, c.site.atTx] at atTx
  cases Option.some.inj atTx
  have selected := opened.present
  rw [c.site.selected] at selected
  cases Option.some.inj selected
  obtain ⟨use, w, atUse, atW, rel, _, cm, _, _, _⟩ := opened.row projection c.site.atAction
  cases Option.some.inj (atW.symm.trans chosen)
  rw [location.commitment, decodeBase_encodeBase] at cm
  obtain ⟨matched, defined, _⟩ := (Lifecycle.opening_or_failure rel spend (Option.some.inj cm).symm).resolve_right
    (binding use atUse)
  exact ⟨use, atUse, matched, defined, congrArg Lifecycle.Opening.value matched⟩

/-- The caller excludes a discrepancy of authority on this same authenticated
opening, not repetition of a resulting nullifier. The latter is a consequence. -/
theorem key {g p r t i j} {a b : AuxiliaryInputs} {x y : Hash32}
    (first : ActionRelation g p r i a) (second : ActionRelation g p t j b)
    (defined : a.oldCommitment p ≠ none) (note : Lifecycle.old a = Lifecycle.old b)
    (authority : a.nk = b.nk) (wireA : decodeBase x = some i.nullifier) (wireB : decodeBase y = some j.nullifier) :
    x = y := by
  rw [wireKey wireA, wireKey wireB, Lifecycle.same_nullifier first second
    (Lifecycle.same_preimage first second defined note authority)]

/-- A pre-cut Action note's accounting value and authority are carried from
its certified opening. Equal commitment encodings do not imply this match. -/
theorem initial {p} {note : Note} {opening : Lifecycle.Opening} {nk cm} {wire : Hash32}
    {r i} {s : AuxiliaryInputs} (certified : InitialOpening p note (.action opening nk cm))
    (spend : ActionRelation Zcash.Primitives.Pallas.group p r i s)
    (decoded : decodeBase wire = some i.nullifier) (opening_eq : Lifecycle.old s = opening)
    (defined : s.oldCommitment p ≠ none) (authority : s.nk = nk) :
    s.oldValue.toNat = note.value ∧ wire = (InitialWitness.action opening nk cm).key p := by
  cases certified with
  | action _ _ value commit _ =>
    have actual : (Lifecycle.old s).commit p = some s.cmOld := spend.oldNote_of_nonexceptional defined
    rw [opening_eq, commit] at actual
    have cm_eq : s.cmOld = cm := (Option.some.inj actual).symm
    have rho : s.rhoOld = opening.rho := congrArg Lifecycle.Opening.rho opening_eq
    have psi : s.psiOld = opening.psi := congrArg Lifecycle.Opening.psi opening_eq
    refine ⟨(congrArg (fun n : Lifecycle.Opening => n.value.toNat) opening_eq).trans value.symm, ?_⟩
    rw [wireKey decoded, spend.nullifierIntegrity, authority, rho, psi, cm_eq]
    rfl

end ActionMatch

/-- Private openings imported across the cut must be explicitly certified;
if the positive origin is not in this boundary or subsequently opened
history, the accounting theorem supplies no value for it. -/
structure OpenedConsumption (keys : Occurrence → Hash32) (s : Spend) (n : Note) : Prop where
  matched : s.Matches n
  nullifier : s.nullifier = keys n.occurrence

/-- Derive the repeat-key implication from the original nullifier of each
row and a *single* authority family. This independent implication is reused
by the inventory proof together with the actual source freshness. -/
theorem OpenedConsumption.sameKey {keys} {a b : Spend} {n m : Note} {id : Occurrence}
    (first : OpenedConsumption keys a n) (second : OpenedConsumption keys b m)
    (left : a.consumed = some id) (right : b.consumed = some id) : a.key = b.key := by
  have consume (s : Spend) (n : Note) (ok : s.Matches n) (h : s.consumed = some id) : n.occurrence = id := by
    unfold Spend.consumed at h
    split at h
    · contradiction
    · exact Option.some.inj (ok.1.symm.trans h)
  have same := (consume a n first.matched left).trans (consume b m second.matched right).symm
  unfold Spend.key
  rw [first.matched.2.1, second.matched.2.1, first.nullifier, second.nullifier, same]

end Zcash.Chain.Historical.Monetary
