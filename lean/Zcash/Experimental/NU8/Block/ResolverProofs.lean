module

public import Zcash.Experimental.NU8.Block.Resolver
public import Zcash.Experimental.NU8.Authorization.ScopeProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Resolver
open Zcash.Experimental.NU8
open Zcash.Network.Historical

attribute [local simp] bind pure throw Except.bind Except.pure Functor.map Except.map

private theorem inspect_sound {p i r} (h : inspect p i r = .ok ()) :
    capable r = true ∧ r.ordinal = i ∧
      ∃ f, Coins.readFrame p (occurrence r) = .ok f ∧ f.txid = r.txid ∧ sameRoots r f = true := by
  cases cap : capable r with
  | false => simp [inspect, cap] at h
  | true =>
    by_cases ord : r.ordinal = i
    · cases read : Coins.readFrame p (occurrence r) with
      | error e => simp [inspect, cap, ord, read, Except.mapError] at h
      | ok f =>
        by_cases id : f.txid = r.txid
        · cases root : sameRoots r f with
          | false => simp [inspect, cap, ord, read, id, root, Except.mapError] at h
          | true => exact ⟨rfl, ord, f, rfl, id, root⟩
        · simp [inspect, cap, ord, read, id, Except.mapError] at h
    · simp [inspect, cap, ord] at h

theorem inspectRows_index {p i rs} (h : inspectRows p i rs = .ok ())
    {j r} (hitRow : rs[j]? = some r) :
    capable r = true ∧ r.ordinal = i + j ∧
      ∃ f, Coins.readFrame p (occurrence r) = .ok f ∧ f.txid = r.txid ∧ sameRoots r f = true := by
  induction rs generalizing i j with
  | nil => simp at hitRow
  | cons x xs ih =>
    cases first : inspect p i x with
    | error e => simp [inspectRows, first, Except.bind] at h
    | ok u =>
      cases u
      have rest : inspectRows p (i + 1) xs = .ok () := by
        simpa [inspectRows, first, Except.bind] using h
      cases j with
      | zero =>
        simp at hitRow
        subst r
        simpa using inspect_sound first
      | succ j =>
        have hit : xs[j]? = some r := by simpa using hitRow
        obtain ⟨cap, ord, f, read, id, roots⟩ := ih rest hit
        exact ⟨cap, by omega, f, read, id, roots⟩

theorem request_sound {b ctx parent funding job budget q}
    (ok : request b ctx parent funding job budget = .ok q) :
    ctx.mode = .historyAuthorization ∧ parent.economics.cut = ctx.cut ∧
    b.view.header.parentHash.toWireBytes = ctx.cut.parentId ∧
    q.parent = parent ∧ q.parameters = ⟨ctx.epoch, job, budget⟩ ∧ q.funding = funding ∧
    q.transactions = manifest b ∧ inspectRows q.parameters 0 b.rows = .ok () := by
  unfold request at ok
  split at ok
  · simp at ok
  · rename_i cond
    have good : ctx.mode = .historyAuthorization ∧ parent.economics.cut = ctx.cut ∧
        b.view.header.parentHash.toWireBytes = ctx.cut.parentId := by simpa [not_or] using cond
    obtain ⟨mode,cut,header⟩ := good
    cases check : inspectRows ⟨ctx.epoch, job, budget⟩ 0 b.rows with
    | error e => simp [check, Except.bind] at ok
    | ok u =>
      cases u
      simp [check, Except.bind, Except.pure] at ok
      subst q
      exact ⟨mode,cut,header,rfl,rfl,rfl,rfl,check⟩

/-- The block row and resolver frame are associated by an actual computation
on that row's original cursor and by its original index, not by a hash lookup. -/
theorem request_index {b ctx parent funding job budget q j r}
    (ok : request b ctx parent funding job budget = .ok q) (hitRow : b.rows[j]? = some r) :
    q.transactions[j]? = some (occurrence r) ∧ r.ordinal = j ∧ capable r = true ∧
    ∃ f, Coins.Original q.parameters (occurrence r) f ∧ f.txid = r.txid ∧ sameRoots r f = true := by
  obtain ⟨_,_,_,_,_,_,manifestEq, checked⟩ := request_sound ok
  obtain ⟨cap,ord,f,read,id,roots⟩ := inspectRows_index checked hitRow
  refine ⟨?_, by simpa using ord, cap, f, (Coins.readFrame_iff ..).mp read, id, roots⟩
  simp [manifestEq, manifest, hitRow]

theorem normalized_manifest {b ctx parent funding job budget q}
    (ok : request b ctx parent funding job budget = .ok q) :
    (Authorization.normalize q).transactions = manifest b := by
  have eq := (request_sound ok).2.2.2.2.2.2.1
  simp [Authorization.normalize, eq, manifest, occurrence, List.map_map]

/-- Every resolver row corresponds to one manifest entry and vice versa,
including repeated identical byte strings at different indices. -/
theorem coverage {p b ctx parent funding job budget q out}
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out) :
    out.rows.map (fun r => r.frame.request) = manifest b ∧
    out.rows.length = b.rows.length := by
  have component := (Authorization.submit_iff ..).mp ok |>.2.2
  obtain ⟨_,_,_,_,_,_,_,walked,_,_⟩ := component
  have aligned := walked.coverage.1
  rw [normalized_manifest made] at aligned
  refine ⟨aligned, ?_⟩
  have lengths := congrArg List.length aligned
  simpa [manifest] using lengths

theorem resolved_index {p b ctx parent funding job budget q out j r}
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out)
    (hitRow : b.rows[j]? = some r) :
    ∃ resolved, out.rows[j]? = some resolved ∧
      resolved.frame.request = occurrence r ∧ resolved.frame.txid = r.txid ∧
      Coins.Original q.parameters (occurrence r) resolved.frame ∧ r.ordinal = j ∧
      sameRoots r resolved.frame = true ∧ Coins.Aligned resolved.frame.inputs resolved.spent := by
  obtain ⟨input,ord,_,f,original,id,roots⟩ := request_index made hitRow
  have component := (Authorization.submit_iff ..).mp ok |>.2.2
  obtain ⟨_,_,_,_,_,_,_,walked,_,_⟩ := component
  have normalized : (Authorization.normalize q).transactions[j]? = some (occurrence r) := by
    simpa [occurrence] using Authorization.normalize_at input
  obtain ⟨resolved,row,_,src,aligned,_⟩ := walked.coverage.2 j (occurrence r) normalized
  have same : resolved.frame = f := by
    have a := (Coins.readFrame_iff ..).mpr src
    have b := (Coins.readFrame_iff ..).mpr original
    exact Except.ok.inj (a.symm.trans b)
  exact ⟨resolved,row,src.request,by simpa [same] using id,src,ord,by simpa [same] using roots,aligned⟩

/-- A modern signing certificate is lifted with the full original occurrence,
not just its TxID; existing accounting and signing premises remain intact. -/
theorem bound_index {p b ctx parent funding job budget q out j r resolved v roots}
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out)
    (hitRow : b.rows[j]? = some r) (row : out.rows[j]? = some resolved)
    (body : resolved.frame.body = .modern v roots) :
    resolved.frame.request = occurrence r ∧ resolved.frame.txid = r.txid ∧
    ∃ s, Authorization.Bound p q out j (occurrence r) resolved v roots s := by
  obtain ⟨other,hit,req,id,_,_,_,_⟩ := resolved_index made ok hitRow
  rw [row] at hit
  cases Option.some.inj hit
  exact ⟨req,id,Authorization.bound ok (request_index made hitRow).1 row body⟩

/-- V5/V6 retain their own legacy economic owner; they are not sent to
the V7-only authorization scheduler. -/
theorem resolved_legacy {p b ctx parent funding job budget q out} {j : Nat}
    {r : Row} {resolved : Coins.Resolved} {legacy : Fees.LegacyBody}
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out)
    (hitRow : b.rows[j]? = some r) (row : out.rows[j]? = some resolved)
    (body : resolved.frame.body = .old legacy) :
    Fees.LegacyExact r.source legacy ∧ Coins.Aligned resolved.frame.inputs resolved.spent ∧
    ∃ e l, out.economics.rows[j]? = some e ∧ e.resolved = resolved ∧ e.detail = .old l ∧
      Coins.PreviousCoins resolved.spent (Coins.previous resolved.spent) ∧
      Fees.LegacyAmounts p.consensus legacy (Coins.previous resolved.spent) l.fee ∧
      e.flows.transparent = resolved.flow := by
  have input := (request_index made hitRow).1
  have normalized : (Authorization.normalize q).transactions[j]? = some (occurrence r) := by
    simpa [occurrence] using Authorization.normalize_at input
  have submitted := (Coins.submit_iff ..).mpr ((Authorization.submit_iff ..).mp ok).2.2
  obtain ⟨_,exactSource,aligned,rest⟩ := Coins.submit_legacy submitted normalized row body
  exact ⟨exactSource,aligned,rest⟩

theorem resolved_modern_roots {p b ctx parent funding job budget q out} {j : Nat}
    {r : Row} {resolved : Coins.Resolved} {v bv : Zcash.Transaction.Digest.V7.Joined}
    {roots broots : Zcash.Transaction.Digest.V7.Result}
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out)
    (hitRow : b.rows[j]? = some r) (row : out.rows[j]? = some resolved)
    (blockBody : r.body = .v7 bv broots) (body : resolved.frame.body = .modern v roots) :
    broots.auth = roots.auth ∧ resolved.frame.txid = r.txid := by
  obtain ⟨other,hit,_,id,_,_,same,_⟩ := resolved_index made ok hitRow
  rw [row] at hit
  cases Option.some.inj hit
  exact ⟨by simpa [sameRoots, blockBody, body] using same, id⟩

theorem submit_success {p b ctx parent funding job budget out}
    (ok : (submit p b ctx parent funding job budget).2 = .ok (.ok out)) :
    ∃ q, request b ctx parent funding job budget = .ok q ∧
      (Authorization.submit p q).2 = .ok out ∧ q.parent = parent := by
  unfold submit at ok
  cases made : request b ctx parent funding job budget with
  | error e => simp [made] at ok
  | ok q =>
    have accepted : (Authorization.submit p q).2 = .ok out := by
      simpa [made] using ok
    exact ⟨q,rfl,accepted,(request_sound made).2.2.2.1⟩

theorem retained (p b ctx parent funding job budget) :
    (submit p b ctx parent funding job budget).1 = parent := by
  unfold submit
  split <;> rfl

end Zcash.Experimental.NU8.Block.Resolver
