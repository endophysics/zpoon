module

public import Zcash.Experimental.NU8.Fees.BatchProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Network.Historical Zcash.Transaction.V7 Zcash.Accounting.PoolEffects
open Zcash.Validation.Historical

private theorem funded_release (b x : Int) (before : 0 ≤ b)
    (after : 0 ≤ b + (Flow.ofBalance x).delta) :
    0 ≤ (Flow.ofBalance x).release ∧ (Flow.ofBalance x).release ≤ b ∧
    0 ≤ (Flow.ofBalance x).deposit := by
  rw [Flow.ofBalance_delta] at after
  simp only [Flow.ofBalance, Int.max_def]
  split <;> split <;> omega

/-- On the transparent-free ordinary V7 readback domain, each net release is
funded by a distinct nonnegative parent coordinate. Together they consume at
most issued supply. Fees and removal cannot increase total deposits. Neither
gross check, an ordered map prefix nor cryptographic validity is assumed. -/
theorem ordinary_gross_of_funded {co : Consensus} {height : Nat} {x : Input}
    {v : Envelope.View} {p : Shielded.Projection} {e : Option Coinbase.View} {b : Balances}
    (wire : Readback co height x (.modern v p e)) (ordinary : isCB7 v = false)
    (parent : IssuedRange co b) (after : InRange co (b.physical.add (flows7 p).deltas)) :
    SourceMoney co (gross Flow.release (.modern v p e)) ∧
    SourceMoney co (gross Flow.deposit (.modern v p e)) := by
  obtain ⟨_,decl,_,bound,_⟩ := wire
  have net := ordinary7 decl bound ordinary
  have paid := decl.paid ordinary
  have removed := decl.removal
  obtain ⟨⟨t,z,s,o,i⟩,d,f,total⟩ := parent
  obtain ⟨_,_,sa,oa,ia⟩ := after
  have sr := funded_release b.physical.sapling (ownedBalance p.sapling) s.1 sa.1
  have orc := funded_release b.physical.orchard (ownedBalance p.orchard) o.1 oa.1
  have ir := funded_release b.physical.ironwood (ownedBalance p.ironwood) i.1 ia.1
  have empty : Flow.ofBalance 0 = ⟨0,0⟩ := by decide
  simp only [SourceMoney, Balances.issued, gross, Detail.flows, flows7, Contributions.deltas,
    Coordinates.map, Deltas.total, Flow.delta, empty] at t z d f total net ⊢
  omega

end Zcash.Experimental.NU8.Fees
