module

public import Zcash.Experimental.NU8.Monetary.TransparentValue
public import Zcash.Chain.Historical.Monetary.Cut

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain.Historical.Monetary (Inventory ShieldedPool)

/-- Actual typed/physical assets and the three conditional opened inventories.
Sprout is an inherited, frozen, unopened reservoir. The two lockboxes and
stored NSM reserve are independent coordinates of the installed state. -/
def assetValue (s : Acceptance.State) (live : Inventory) : Int :=
  typedCoinValue s + s.sprout.valueBalance + live.value .sapling + live.value .orchard +
    live.value .ironwood + s.deferredValueBalance + s.fdldf + s.nsmValueBalance

/-- The selected public ledger, inclusive of both lockboxes and stored reserve. -/
def ledgerValue (s : Acceptance.State) : Int := s.balances.issued + s.nsmValueBalance

/-- Public-versus-opened discrepancies can have either sign at the cut. -/
def ledgerDeficit (s : Acceptance.State) (live : Inventory) : Int := ledgerValue s - assetValue s live

/-- No public/hidden equality is presumed at an arbitrary certified cut.
The transparent discrepancy explicitly accounts for newly skipped outputs. -/
structure Agreement (cut : Acceptance.State) (initial : Inventory) (tip : Acceptance.State)
    (live : Inventory) (skipped : Int) : Prop where
  transparent : typedCoinValue tip + skipped - typedCoinValue cut =
    tip.transparentValueBalance - cut.transparentValueBalance
  sapling : (live.value .sapling : Int) - initial.value .sapling =
    tip.sapling.valueBalance - cut.sapling.valueBalance
  orchard : (live.value .orchard : Int) - initial.value .orchard =
    tip.orchard.valueBalance - cut.orchard.valueBalance
  ironwood : (live.value .ironwood : Int) - initial.value .ironwood =
    tip.ironwood.valueBalance - cut.ironwood.valueBalance
  sprout : tip.sprout.valueBalance = cut.sprout.valueBalance

protected theorem Agreement.refl (s : Acceptance.State) (i : Inventory) : Agreement s i s i 0 := by
  constructor <;> simp

theorem Agreement.add {cut parent tip initial before live skipped burn}
    (earlier : Agreement cut initial parent before skipped)
    (later : Agreement parent before tip live burn) : Agreement cut initial tip live (skipped + burn) := by
  obtain ⟨t,s,o,i,z⟩ := earlier
  obtain ⟨t',s',o',i',z'⟩ := later
  exact ⟨by omega,by omega,by omega,by omega,z'.trans z⟩

theorem Agreement.deficit {cut initial tip live skipped} (h : Agreement cut initial tip live skipped) :
    ledgerDeficit tip live = ledgerDeficit cut initial + skipped := by
  obtain ⟨t,s,o,i,z⟩ := h
  simp only [ledgerDeficit, ledgerValue, assetValue, Acceptance.State.balances, Fees.Balances.issued,
    Zcash.Accounting.PoolEffects.Deltas.total]
  omega

end Zcash.Experimental.NU8.Monetary
