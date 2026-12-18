module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.Scope
public import Zcash.Experimental.NU8.Coins.CompositionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization
open Zcash.Network.Historical Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

theorem normalize_at {q : Coins.Request} {j : Nat} {x}
    (input : q.transactions[j]? = some x) :
    (normalize q).transactions[j]? = some {x with selection := .all} := by
  simp [normalize, input]

theorem submit_iff (p q out) : (submit p q).2 = .ok out ↔
    q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Registered ∧
    Coins.Component p (normalize q) out := by
  rw [← Coins.submit_iff]
  unfold submit
  split
  · rename_i h; simp only [h.1, h.2, true_and]
  · rename_i h; simp only [reduceCtorEq, ← and_assoc, h, false_and]

theorem retained (p q) : (submit p q).1 = q.parent := by unfold submit; split <;> rfl

/-- The cut and supplied state are not an ancestry proof. Both authorization
consumers can recover source, resolution, accounting and signing at this very
index, including the rest of the batch and the retained parent. -/
structure Bound (p : Profile) (q : Coins.Request) (out : Coins.Proposal) (j : Nat)
    (x : Coins.Occurrence) (r : Coins.Resolved) (v : Joined) (roots : Result) (s : Computed) : Prop where
  component : Coins.Component p (normalize q) out
  epoch : q.parameters.epoch = Zcash.Network.NU8.branchId.toNat
  registered : Registered
  active : Zip219.Applies p q.parent.economics.cut.candidate
  selected : Fees.Selected p q.parent.economics.cut
  input : q.transactions[j]? = some x
  row : out.rows[j]? = some r
  body : r.frame.body = .modern v roots
  signed : out.signatures[j]? = some (some s)
  view : s.view = v
  computation : Computation Model.hash (Coins.signingQuery q.parameters r) s
  selection : r.frame.request.selection = .all
  source : r.frame.request.source = x.source
  ordinal : r.frame.request.ordinal = j
  original : Coins.Original q.parameters {x with selection := .all} r.frame
  branch : v.envelope.header.branch = Zcash.Network.NU8.branchId.toNat
  identity : r.frame.txid = Coins.digestPoint s.result.txid
  accounting : ∃ e, out.economics.rows[j]? = some e ∧ e.resolved = r ∧
    Coins.EconomicReadback p.consensus r e.detail e.flows ∧ e.flows.transparent = r.flow ∧
    Fees.delta v.envelope 0 = r.flow.release - r.flow.deposit
  eligible : ∃ sites, Eligible v j (Coins.signingCoins r) .all sites ∧
    s.result.signatures = sites.map (fun site => Model.hash
      (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
      (Meaning.preimage Model.hash s.result.txid (Coins.signingCoins r) site))

theorem bound {p q out} {j : Nat} {x r v roots}
    (ok : (submit p q).2 = .ok out) (input : q.transactions[j]? = some x)
    (row : out.rows[j]? = some r) (body : r.frame.body = .modern v roots) :
    ∃ s, Bound p q out j x r v roots s := by
  obtain ⟨epoch, registry, done⟩ := (submit_iff ..).mp ok
  have success := (Coins.submit_iff ..).mpr done
  obtain ⟨index, original, s, e, signed, economic, same, read, flow, delta, view,
    _, identity, computation, _, _, sites, eligible, messages⟩ :=
    Coins.submit_modern success (normalize_at input) row body
  have selection : r.frame.request.selection = .all := by rw [original.request]
  have ordinal : x.ordinal = j := index
  rw [view, selection] at eligible
  refine ⟨s, done, epoch, registry, done.1.2.2.mp rfl, done.2.1, input, row, body, signed,
    view, computation, selection, ?_, ?_, original, (original.modern_epoch body).2.trans epoch,
    identity, ⟨e, economic, same, read, flow, delta⟩, sites, ?_, messages⟩
  · rw [original.request]
  · rw [original.request]; exact ordinal
  · rw [← ordinal]; exact eligible

end Zcash.Experimental.NU8.Authorization
