module

public import Zcash.Chain.Historical.Monetary.OpeningStep

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement (GroupOps Primitives AuxiliaryInputs)
open ActionAuthorization (Pool Plan)
open SaplingAuthorization (Witnesses)

/-- Pick exactly one extraction return per original proof occurrence. A split
between native and local lanes changes the way `valid` is proved, not how
rows are selected or counted. -/
structure ActionFamily (e : Branch.Edge) (g : GroupOps) (p : Primitives) (hash : Blake2b256.Interpretation) where
  selected : Pool → Nat → Option (ActionAuthorization.Occurrence × Plan × List AuxiliaryInputs)
  valid : ∀ {pool ordinal tx}, e.result.commitments.projection.block.transactions[ordinal]? = some tx →
    match pool.projected tx, selected pool ordinal with
    | none, none => True
    | some bundle, some (src, plan, ws) => ActionOpened g p hash e pool ordinal tx bundle src plan ws
    | _, _ => False

structure SaplingFamily (e : Branch.Edge) where
  selected : Nat → Option Witnesses
  valid : ∀ {ordinal tx}, e.result.commitments.projection.block.transactions[ordinal]? = some tx →
    match semanticHasSaplingBundle tx, selected ordinal with
    | false, none => True
    | true, some ws => SaplingOpened e ordinal tx ws
    | _, _ => False

/-- Extraction is required only for a present original component. The
selection is made once and then reused by every occurrence consumer. -/
noncomputable def ActionFamily.ofOpenings {e g p hash}
    (select : ∀ (pool : Pool) ordinal tx bundle,
      e.result.commitments.projection.block.transactions[ordinal]? = some tx → pool.projected tx = some bundle →
      ∃ source plan ws, ActionOpened g p hash e pool ordinal tx bundle source plan ws) : ActionFamily e g p hash := by
  classical
  let get := fun (pool : Pool) (ordinal : Nat) =>
    if h : ∃ tx bundle, e.result.commitments.projection.block.transactions[ordinal]? = some tx ∧
        pool.projected tx = some bundle then
      let tx := h.choose
      let b := h.choose_spec.choose
      let openSite := select pool ordinal tx b h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
      some (openSite.choose, openSite.choose_spec.choose, openSite.choose_spec.choose_spec.choose)
    else none
  refine ⟨get, ?_⟩
  intro pool ordinal tx hit
  cases found : pool.projected tx with
  | none =>
    have absent : ¬ ∃ actual bundle, e.result.commitments.projection.block.transactions[ordinal]? = some actual ∧
        pool.projected actual = some bundle := by
      rintro ⟨actual, bundle, selected, h⟩
      cases Option.some.inj (selected.symm.trans hit)
      rw [found] at h
      contradiction
    simp only [get, dite_eq_right absent]
  | some bundle =>
    have present : ∃ actual bundle, e.result.commitments.projection.block.transactions[ordinal]? = some actual ∧
        pool.projected actual = some bundle := ⟨tx, bundle, hit, found⟩
    simp only [get, dite_eq_left present]
    have same := Option.some.inj (present.choose_spec.choose_spec.1.symm.trans hit)
    have selected : pool.projected tx = some present.choose_spec.choose := by
      rw [← same]
      exact present.choose_spec.choose_spec.2
    have sameBundle := Option.some.inj (selected.symm.trans found)
    exact same ▸ sameBundle ▸ (select pool ordinal present.choose present.choose_spec.choose
      present.choose_spec.choose_spec.1 present.choose_spec.choose_spec.2).choose_spec.choose_spec.choose_spec

noncomputable def SaplingFamily.ofOpenings {e}
    (select : ∀ ordinal tx, e.result.commitments.projection.block.transactions[ordinal]? = some tx →
      semanticHasSaplingBundle tx = true → ∃ ws, SaplingOpened e ordinal tx ws) : SaplingFamily e := by
  classical
  let get := fun ordinal =>
    if h : ∃ tx, e.result.commitments.projection.block.transactions[ordinal]? = some tx ∧
        semanticHasSaplingBundle tx = true then
      some (select ordinal h.choose h.choose_spec.1 h.choose_spec.2).choose
    else none
  refine ⟨get, ?_⟩
  intro ordinal tx hit
  cases found : semanticHasSaplingBundle tx with
  | false =>
    have absent : ¬ ∃ actual, e.result.commitments.projection.block.transactions[ordinal]? = some actual ∧
        semanticHasSaplingBundle actual = true := by
      rintro ⟨actual, selected, h⟩
      cases Option.some.inj (selected.symm.trans hit)
      rw [found] at h
      contradiction
    simp only [get, dite_eq_right absent]
  | true =>
    have present : ∃ actual, e.result.commitments.projection.block.transactions[ordinal]? = some actual ∧
        semanticHasSaplingBundle actual = true := ⟨tx, hit, found⟩
    simp only [get, dite_eq_left present]
    have same := Option.some.inj (present.choose_spec.1.symm.trans hit)
    exact same ▸ (select ordinal present.choose present.choose_spec.1 present.choose_spec.2).choose_spec

structure BlockOpenings (e : Branch.Edge) (g : GroupOps) (p : Primitives) (hash : Blake2b256.Interpretation) where
  sapling : SaplingFamily e
  actions : ActionFamily e g p hash

def ActionFamily.values {e g p hash} (family : ActionFamily e g p hash) (pool : Pool) (ordinal : Nat) : PoolValues :=
  match e.result.commitments.projection.block.transactions[ordinal]?.bind pool.projected, family.selected pool ordinal with
  | some bundle, some (_, _, ws) => actionValues bundle ws
  | _, _ => PoolValues.empty

def SaplingFamily.values {e} (family : SaplingFamily e) (ordinal : Nat) : PoolValues :=
  match e.result.commitments.projection.block.transactions[ordinal]?, family.selected ordinal with
  | some tx, some ws => saplingValues tx ws
  | _, _ => PoolValues.empty

def BlockOpenings.values {e g p hash} (family : BlockOpenings e g p hash) : ShieldedPool → Nat → PoolValues
  | .sapling => family.sapling.values
  | .orchard => family.actions.values .orchard
  | .ironwood => family.actions.values .ironwood

def BlockOpenings.rows {e g p hash} (family : BlockOpenings e g p hash) (pool : ShieldedPool) : PoolValues :=
  PoolValues.concat (rowsFrom (family.values pool) 0 e.result.commitments.projection.block.transactions)

theorem ActionFamily.readback {e g p hash} (family : ActionFamily e g p hash) (pool : Pool) {i tx}
    (hit : e.result.commitments.projection.block.transactions[i]? = some tx) :
    (family.values pool i).Readback (PoolInputKeys (actionPool pool) tx) (PoolOutputKeys (actionPool pool) tx)
      (PoolNetValue (actionPool pool) tx) := by
  have valid := family.valid (pool := pool) hit
  cases bundle : pool.projected tx <;> cases opening : family.selected pool i <;> simp only [bundle, opening] at valid
  · simpa [values, hit, bundle, opening] using emptyActionValues pool bundle
  · rcases ‹ActionAuthorization.Occurrence × Plan × List AuxiliaryInputs› with ⟨_, _, _⟩
    have read := valid.values
    cases pool <;>
      simpa [values, hit, bundle, opening, actionPool, PoolInputKeys, PoolOutputKeys, PoolNetValue, actionKeys,
        Lifecycle.publicNet, Zcash.Pools.Orchard.Historical.balance] using read

theorem SaplingFamily.readback {e} (family : SaplingFamily e) {i tx consensus era height time}
    (hit : e.result.commitments.projection.block.transactions[i]? = some tx)
    (admission : SourceTransaction consensus era height time tx) :
    (family.values i).Readback (PoolInputKeys .sapling tx) (PoolOutputKeys .sapling tx) (PoolNetValue .sapling tx) := by
  have valid := family.valid hit
  cases present : semanticHasSaplingBundle tx <;> cases chosen : family.selected i <;> simp only [present, chosen] at valid
  · simpa [values, hit, chosen] using emptySaplingValues admission present
  · simpa [values, hit, chosen, PoolInputKeys, PoolOutputKeys, PoolNetValue] using valid.values

/-- Monetary arithmetic takes the exact finite original projection. The
proof for an absent bundle uses its source empty-balance rule, not extraction. -/
theorem BlockOpenings.readback {e g p hash} (family : BlockOpenings e g p hash)
    (transactions : ∀ tx ∈ e.result.commitments.projection.block.transactions,
      SourceTransaction e.before.profile.consensus e.result.prepared.era (e.before.height + 1)
        e.result.commitments.projection.block.time tx) (pool : ShieldedPool) :
    (family.rows pool).Readback (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool))
      (e.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool))
      (e.result.commitments.projection.block.transactions.map (PoolNetValue pool)).sum := by
  apply blockValues_readback
  intro i tx hit
  cases pool
  · exact family.sapling.readback hit (transactions tx (List.mem_of_getElem? hit))
  · exact family.actions.readback .orchard hit
  · exact family.actions.readback .ironwood hit

end Zcash.Chain.Historical.Monetary
