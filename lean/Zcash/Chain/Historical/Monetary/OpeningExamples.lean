module

import Zcash.Chain.Historical.Monetary.AuthorizedFamily
import Zcash.Chain.Historical.Monetary.OpeningMatch

namespace Zcash.Chain.Historical.Monetary.OpeningExamples

open Zcash.Types Zcash.Primitives Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement

private def registeredOutput (o : OutputWitness) : OutputWitness :=
  { o with noteRandomness := ⟨0, by decide⟩ }

private def selectedOutput (o : OutputWitness) : OutputWitness :=
  { o with noteRandomness := ⟨jubjubR, by decide⟩ }

private theorem representative_ne (o : OutputWitness) : selectedOutput o ≠ registeredOutput o := by
  intro same
  exact (by decide : jubjubR ≠ 0) (congrArg (fun w : OutputWitness => w.noteRandomness.val) same)

private theorem representative_match (o : OutputWitness) :
    SaplingAuthorityMatches (selectedOutput o) (registeredOutput o) := by
  have randomness : SaplingOpening.randomness (selectedOutput o).noteRandomness =
      SaplingOpening.randomness (registeredOutput o).noteRandomness := by
    change (jubjubR : Int) % (jubjubR : Int) = 0 % (jubjubR : Int)
    rw [Int.emod_self, Int.zero_emod]
  exact ⟨congrArg (SaplingOpening.Normalized.mk (SaplingOpening.outputMessage o)) randomness,
    SaplingOpening.commitment_of_randomness_eq _ randomness⟩

private abbrev NativeFamily (h : Branch.Interpreters) (p : Zcash.Pools.Orchard.Statement.Primitives)
    (e : Branch.Edge) (security : NativeOpeningSecurity h p e) :=
  AuthorizedFamily e Pallas.group p h.blake (NativeSaplingSite h e security) (NativeActionSite h e p security)

private abbrev afterCreator (prior : Branch.Path) (creator : Branch.Edge) : Branch.Path :=
  ⟨creator.after, creator :: prior.records⟩

private abbrev createdNote (site : SaplingOutputCoordinate) (w : SpendWitness) (o : OutputWitness) : Note :=
  ⟨⟨.sapling, site.block.block.hash, w.path.position.toNat⟩, site.cmu, o.value.toNat⟩

-- Conditional on the original authorized rows, not a stand-alone authenticated chain.
-- The creator uses jubjubR, while the registered Output and actual Spend use 0. Both
-- representatives are in range and name the same positive note at its original position.
example {h p} {creator spender : Branch.Edge} {prior : Branch.Path}
    {createSecurity : NativeOpeningSecurity h p creator} {spendSecurity : NativeOpeningSecurity h p spender}
    (create : NativeFamily h p creator createSecurity) (spend : NativeFamily h p spender spendSecurity)
    {k : Nat} {anchor : Hash32} {site : SaplingOutputCoordinate}
    {i : SpendInputs} {w : SpendWitness} {o : OutputWitness} {ws : SaplingAuthorization.Witnesses}
    {row : Spend} {authority : Occurrence → InitialWitness}
    (parentEq : creator.after = spender.before)
    (registered : (SaplingHistory.anchorValues (afterCreator prior creator).state.profile
      (Branch.occurrences (afterCreator prior creator)))[k]? = some anchor)
    (decoded : decodeBase anchor = some i.anchor)
    (origin : SaplingOutputAt h.sha h.blake ((Branch.occurrences (afterCreator prior creator)).take k)
      w.path.position.toNat w.oldCommitment.u site)
    (source : Branch.occurrence creator = site.block)
    (chosen : create.openings.sapling.selected site.ordinal = some ws)
    (atOutput : ws.outputs[site.index]? = some (selectedOutput o))
    (spent : SaplingSpendSource spend.openings.sapling row i w)
    (positive : w.value ≠ 0)
    (message : SaplingOpening.outputMessage o = SaplingOpening.spendMessage w)
    (rawSpend : w.noteRandomness.val = 0)
    (rowOrigin : row.origin = some (createdNote site w o).occurrence)
    (owner : authority (createdNote site w o).occurrence = .sapling (registeredOutput o) i w) :
    OpenedConsumption (fun id => (authority id).key p) row (createdNote site w o) ∧
      row.consumed = some (createdNote site w o).occurrence ∧
      ¬ ∃ j canonical, authority (createdNote site w o).occurrence = .sapling (selectedOutput o) j canonical := by
  obtain ⟨_, _, _, _, _, _, _, _, _, meaning, _, _, _⟩ := spent.selected
  have sameOpening : SaplingOpening.outputOpening (registeredOutput o) = SaplingOpening.spendOpening w := by
    simp only [SaplingOpening.outputOpening, SaplingOpening.spendOpening, SaplingOpening.randomness]
    change SaplingOpening.Normalized.mk (SaplingOpening.outputMessage o) (0 % (jubjubR : Int)) =
      SaplingOpening.Normalized.mk (SaplingOpening.spendMessage w) ((w.noteRandomness.val : Int) % (jubjubR : Int))
    simp only [message, rawSpend, Nat.cast_zero]
  have same : SaplingOpening.Agrees (registeredOutput o) w :=
    ⟨sameOpening, (SaplingOpening.commitmentsOfSameOpening (creator := registeredOutput o)
      (spender := w) sameOpening).trans (SaplingOpening.spendEquation meaning).symm⟩
  have matched := representative_match o
  have selectedAgrees : SaplingOpening.Agrees (selectedOutput o) w :=
    ⟨matched.opening.trans same.opening, matched.point.trans same.point⟩
  have certified : InitialOpening p (createdNote site w o) (.sapling (registeredOutput o) i w) :=
    .sapling rfl (origin.encoded.trans (congrArg (fun cm : Point => encodeBase cm.u) same.point.symm))
      rfl same rfl meaning
  have linked : SourceOpenedConsumption spend.openings (afterCreator prior creator) authority row (createdNote site w o) := by
    exact SourceOpenedConsumption.saplingOfCreator (parent := afterCreator prior creator)
      (family := spend.openings) (o := selectedOutput o) (registeredOutput := registeredOutput o)
      parentEq registered decoded origin spent create.openings.sapling source chosen atOutput rowOrigin owner certified matched
      (fun bad => bad.points selectedAgrees.point) (fun bad => bad.openings selectedAgrees.opening) rfl
  have nonzero : row.value ≠ 0 := by
    rw [spent.value]
    exact fun zero => positive (UInt64.toNat_inj.mp zero)
  refine ⟨linked.opened, by simp only [Spend.consumed, nonzero, ite_false, rowOrigin], ?_⟩
  rintro ⟨j, canonical, rawOwner⟩
  exact representative_ne o (InitialWitness.sapling.inj (rawOwner.symm.trans owner)).1

end Zcash.Chain.Historical.Monetary.OpeningExamples
