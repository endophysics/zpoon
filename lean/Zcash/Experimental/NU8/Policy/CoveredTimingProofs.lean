module

public import Zcash.Experimental.NU8.Policy.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Experimental.NU8.Authorization
open Zcash.Transaction.V7 Zcash.Transaction.Digest.V7

private theorem coveredRow {α : Type} (out : Coins.Proposal)
    (jobsFor : Coins.Resolved → Option Computed → List α) {work : α}
    (member : work ∈ ((out.rows.zip out.signatures).map fun (r, s) => jobsFor r s).flatten) :
    ∃ (i : Nat) (row : Coins.Resolved) (signed : Option Computed),
      out.rows[i]? = some row ∧ work ∈ jobsFor row signed := by
  simp only [List.mem_flatten, List.mem_map] at member
  obtain ⟨group, ⟨⟨row, signed⟩, pair, rfl⟩, work⟩ := member
  obtain ⟨i, hi, pairEq⟩ := List.mem_iff_getElem.mp pair
  have atRow : out.rows[i]? = some row := by
    have h := List.getElem?_eq_some_iff.mpr ⟨hi, pairEq⟩
    simp only [List.zip, List.getElem?_zipWith] at h
    cases a : out.rows[i]? <;> cases b : out.signatures[i]? <;> simp_all
  exact ⟨i, row, signed, atRow, work⟩

private theorem Completed.rowTiming {sha q build a p result}
    (done : Completed sha q build a p result) {i : Nat} {row : Coins.Resolved}
    (atRow : p.proposal.rows[i]? = some row) {v : Joined} {roots : Result}
    (body : row.frame.body = .modern v roots) :
    ∃ (raw : Block.Wire.Tx) (original : Joined),
      p.block.view.transactions[i]? = some raw ∧
      p.flight.transactions[i]? = some (.v7 original) ∧ Origin raw (.v7 original) ∧
      Eligible p.flight.context.height p.flight.context.time (.v7 original) ∧
      row.frame.request = ⟨i, raw.source, .all⟩ ∧
      Coins.Original p.request.parameters ⟨i, raw.source, .all⟩ row.frame ∧
      Coins.Aligned row.frame.inputs row.spent ∧
      original.envelope = v.envelope ∧ original.transparent = v.transparent := by
  have count := Block.Resolver.original_count done.prepared.bindings.1.toInventory
    done.prepared.requested done.prepared.submitted
  have bound : i < p.block.view.transactions.length := by
    rw [← count]; exact (List.getElem?_eq_some_iff.mp atRow).1
  let raw := p.block.view.transactions[i]
  have hit : p.block.view.transactions[i]? = some raw := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
  obtain ⟨_, tx, blockRow, resolved, atTx, origin, _, eligible, _, atResolved,
    ord, source, req, _, original, _, aligned⟩ := done.prepared.original hit
  have eq : resolved = row := Option.some.inj (atResolved.symm.trans atRow)
  subst resolved
  have original' : Coins.Original p.request.parameters ⟨i, raw.source, .all⟩ row.frame := by
    simpa [Block.Resolver.occurrence, ord, source] using original
  have agreement := charge_row done.resource atTx atRow
  cases tx with
  | old old => simp [rowAgrees, body] at agreement
  | v7 original =>
    simp only [rowAgrees, body, Bool.and_eq_true, decide_eq_true_eq] at agreement
    exact ⟨raw, original, hit, atTx, origin, eligible, req, original', aligned,
      agreement.1.2.1.1, agreement.1.2.1.2.1⟩

/-- The legacy record's CLTV context is selected from the same original
occurrence and eligible transaction as policy preflight. -/
theorem Completed.legacyCoveredTiming {sha q build a p result}
    (done : Completed sha q build a p result) {record : Legacy.Record}
    (covered : record ∈ a.legacy.records) :
    ∃ (i : Nat) (raw : Block.Wire.Tx) (original : Joined) (row : Coins.Resolved)
      (v : Joined) (roots : Result) (t : Transparent.Owned) (site : Transparent.Site),
      p.block.view.transactions[i]? = some raw ∧
      p.flight.transactions[i]? = some (.v7 original) ∧ Origin raw (.v7 original) ∧
      Eligible p.flight.context.height p.flight.context.time (.v7 original) ∧
      p.proposal.rows[i]? = some row ∧ row.frame.request = ⟨i, raw.source, .all⟩ ∧
      Coins.Original p.request.parameters ⟨i, raw.source, .all⟩ row.frame ∧
      Coins.Aligned row.frame.inputs row.spent ∧
      row.frame.body = .modern v roots ∧ original.transparent = some t ∧
      record.input ∈ Legacy.jobs p.proposal ∧ site ∈ Transparent.sites t .legacy ∧
      t.body.effects.inputs[site.index]? = some site.input ∧
      record.input.occurrence = i ∧ record.input.context.inputIndex = site.index ∧
      record.input.context.sequence = site.input.data.sequence.toNat ∧
      record.input.context.lockTime = txLockTime (.v7 original) := by
  have order := ((Legacy.check_iff ..).mp done.legacy).order
  have membership : record.input ∈ Legacy.jobs p.proposal := by
    rw [← order]; exact List.mem_map.mpr ⟨record, covered, rfl⟩
  obtain ⟨i, row, signed, atRow, work⟩ := coveredRow p.proposal Legacy.jobsFor membership
  cases body : row.frame.body with
  | old old => simp [Legacy.jobsFor, body] at work
  | modern v roots =>
    cases hs : signed with
    | none => simp [Legacy.jobsFor, body, hs] at work
    | some signed =>
      cases ht : v.transparent with
      | none => simp [Legacy.jobsFor, body, hs, ht] at work
      | some t =>
        rw [hs] at work
        obtain ⟨site, coin, message, member, job⟩ := legacy_jobsFor_site row signed v roots t body ht record.input work
        obtain ⟨raw, original, hit, atTx, origin, eligible, req, source, aligned, _, transparent⟩ := done.rowTiming atRow body
        have present : original.transparent = some t := transparent.trans ht
        refine ⟨i, raw, original, row, v, roots, t, site, hit, atTx, origin, eligible, atRow, req,
          source, aligned, body, present, membership, member, transparent_site_index t .legacy site member, ?_, ?_, ?_, ?_⟩
        all_goals simp [job, Legacy.job, req, txLockTime, present]

/-- The PQ record uses the PQ input vector at the same original occurrence;
legacy inputs do not alter its kind-specific index. -/
theorem Completed.pqCoveredTiming {sha q build a p result}
    (done : Completed sha q build a p result) {record : PQ.Record}
    (covered : record ∈ a.pq.records) :
    ∃ (i : Nat) (raw : Block.Wire.Tx) (original : Joined) (row : Coins.Resolved)
      (v : Joined) (roots : Result) (t : Transparent.Owned) (site : Transparent.Site),
      p.block.view.transactions[i]? = some raw ∧
      p.flight.transactions[i]? = some (.v7 original) ∧ Origin raw (.v7 original) ∧
      Eligible p.flight.context.height p.flight.context.time (.v7 original) ∧
      p.proposal.rows[i]? = some row ∧ row.frame.request = ⟨i, raw.source, .all⟩ ∧
      Coins.Original p.request.parameters ⟨i, raw.source, .all⟩ row.frame ∧
      Coins.Aligned row.frame.inputs row.spent ∧
      row.frame.body = .modern v roots ∧ original.transparent = some t ∧
      record.input ∈ PQ.jobs p.proposal ∧ site ∈ Transparent.sites t .pq ∧
      t.body.effects.pqInputs[site.index]? = some site.input ∧
      record.input.occurrence = i ∧ record.input.index = site.index ∧
      record.input.sequence = site.input.data.sequence.toNat ∧
      record.input.lockTime = txLockTime (.v7 original) := by
  have order := ((PQ.check_iff ..).mp done.pq).order
  have membership : record.input ∈ PQ.jobs p.proposal := by
    rw [← order]; exact List.mem_map.mpr ⟨record, covered, rfl⟩
  obtain ⟨i, row, signed, atRow, work⟩ := coveredRow p.proposal PQ.jobsFor membership
  cases body : row.frame.body with
  | old old => simp [PQ.jobsFor, body] at work
  | modern v roots =>
    cases hs : signed with
    | none => simp [PQ.jobsFor, body, hs] at work
    | some signed =>
      cases ht : v.transparent with
      | none => simp [PQ.jobsFor, body, hs, ht] at work
      | some t =>
        rw [hs] at work
        obtain ⟨site, coin, message, member, job⟩ := pq_jobsFor_site row signed v roots t body ht record.input work
        obtain ⟨raw, original, hit, atTx, origin, eligible, req, source, aligned, _, transparent⟩ := done.rowTiming atRow body
        have present : original.transparent = some t := transparent.trans ht
        refine ⟨i, raw, original, row, v, roots, t, site, hit, atTx, origin, eligible, atRow, req,
          source, aligned, body, present, membership, member, transparent_site_index t .pq site member, ?_, ?_, ?_, ?_⟩
        all_goals simp [job, PQ.job, req, txLockTime, present]

end Zcash.Experimental.NU8.Policy
