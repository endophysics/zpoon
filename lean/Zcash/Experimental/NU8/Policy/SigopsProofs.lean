module

public import Zcash.Experimental.NU8.Policy.SigopsExec
public import Zcash.Experimental.NU8.Authorization.PQ.Proofs
public import Zcash.Pools.Transparent.Script.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8.Authorization

/-- The executable count is backed by the historical instruction grammar. -/
theorem legacyCounts_spec (ss : List ByteArray) :
    LegacyCounts ss (ss.map (count .legacy)) := by
  induction ss with
  | nil => exact .nil
  | cons s ss ih => exact .cons (count_spec .legacy s) ih

theorem legacyCounts_unique {ss : List ByteArray} {ns : List Nat}
    (h : LegacyCounts ss ns) : ns = ss.map (count .legacy) := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨((count_iff .legacy _ _).2 head).symm, ih⟩

theorem staticLegacy_iff (xs : List Tx) (n : Nat) :
    staticLegacy xs = n ↔ StaticRows xs n := by
  constructor
  · intro eq
    subst n
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      change StaticRows (x :: xs) (legacyCount x + staticLegacy xs)
      exact .cons ⟨_, _, legacyCounts_spec _, legacyCounts_spec _, rfl⟩ ih
  · intro h
    induction h with
    | nil => rfl
    | @cons x xs n rest row _ ih =>
      obtain ⟨ins, outs, hi, ho, hn⟩ := row
      rw [legacyCounts_unique hi, legacyCounts_unique ho] at hn
      simp only [staticLegacy, List.map_cons, List.sum_cons]
      rw [← ih, hn]
      rfl

theorem redeemCounts_spec (ss : List (ByteArray × ByteArray)) :
    RedeemCounts ss (ss.map (fun p => p2sh p.1 p.2)) := by
  induction ss with
  | nil => exact .nil
  | cons s ss ih => exact .cons (p2sh_spec s.1 s.2) ih

private theorem spendRedeems_spec (inputs : List (Zcash.Types.OutPoint × ByteArray))
    (coins : List Coins.Coin) :
    SpendRedeems inputs coins
      (((inputs.zip coins).map fun (input, coin) =>
        match coin.payload with
        | .legacy o => ((p2sh input.2 o.scriptPubKey).map Redeem.count).getD 0
        | .pq _ => 0).sum) := by
  induction inputs generalizing coins with
  | nil => simp [SpendRedeems.noInputs]
  | cons input inputs ih =>
    cases coins with
    | nil => simp [SpendRedeems.noCoins]
    | cons coin coins =>
      cases payload : coin.payload with
      | legacy o =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, payload]
        exact .legacy payload (p2sh_spec _ _) (ih coins)
      | pq o =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, payload, Nat.zero_add]
        exact .pq payload (ih coins)

theorem p2shRow_spec (r : Coins.Resolved) :
    P2SHRow (scripts (Tx.ofFrame r.frame)) r.spent (p2shRow r) := by
  by_cases h : (scripts (Tx.ofFrame r.frame)).coinbase = true
  · simp [P2SHRow, p2shRow, h]
  · simp only [P2SHRow, p2shRow, h]
    exact spendRedeems_spec (scripts (Tx.ofFrame r.frame)).inputs r.spent

/-- A successful interval check establishes an ordered, disjoint payload cover. -/
theorem intervals_within (source : Cursor) (lo : Nat) (rs : List PQ.Record)
    (ok : intervals source lo rs = true) :
    PQ.Within lo source.limit (rs.map PQ.Record.resource) := by
  induction rs generalizing lo with
  | nil =>
    simp [intervals] at ok
    exact .nil ok
  | cons r rs ih =>
    simp only [intervals, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .cons ok.1.1 ok.1.2.1 (ih _ ok.2)

theorem intervals_original (source : Cursor) (lo : Nat) (rs : List PQ.Record)
    (ok : intervals source lo rs = true) :
    ∀ r ∈ rs, r.input.script = r.input.span.extract source.bytes := by
  induction rs generalizing lo with
  | nil => simp
  | cons r rs ih =>
    simp only [intervals, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro x member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact ok.1.2.2.2
    · exact ih _ ok.2 x member

theorem intervals_covered (source : Cursor) (lo : Nat) (rs : List PQ.Record)
    (ok : intervals source lo rs = true) :
    (rs.map (fun r => r.input.span.length)).sum ≤ source.limit - lo := by
  induction rs generalizing lo with
  | nil => simp
  | cons r rs ih =>
    simp only [intervals, Bool.and_eq_true, decide_eq_true_eq] at ok
    have tail := ih r.input.span.stop ok.2
    simp only [List.map_cons, List.sum_cons]
    change r.input.span.stop - r.input.span.start +
      (rs.map (fun r => r.input.span.length)).sum ≤ source.limit - lo
    omega

/-- Recovery includes the ordered inventory, exact PQ jobs, original byte
interval and every reported component, rather than only the total. -/
theorem charge_recover {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges}
    (ok : charge source xs out records = .ok c) :
    rowsAgree source xs out.rows = true ∧ PQ.supported out = true ∧
    records.map PQ.Record.input = PQ.jobs out ∧ source.Valid ∧
    intervals source source.position records = true ∧
    c = ⟨staticLegacy xs, (out.rows.map p2shRow).sum,
      (records.map fun r => r.resource.sigops).sum,
      (records.map fun r => r.resource.dynamic).sum,
      (records.map fun r => r.input.span.length).sum⟩ ∧ c.total ≤ 20000 := by
  simp only [charge, Bool.or_eq_true, bne_iff_ne,
    bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

theorem charge_row {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges} {i : Nat} {x : Tx} {r : Coins.Resolved}
    (charged : charge source xs out records = .ok c)
    (atTx : xs[i]? = some x) (atRow : out.rows[i]? = some r) :
    rowAgrees source i x r = true := by
  have all := (charge_recover charged).1
  simp only [rowsAgree, Bool.and_eq_true, decide_eq_true_eq] at all
  have atPair : ((xs.zip out.rows).zipIdx)[i]? = some ((x, r), i) := by
    simp [List.getElem?_zipIdx, List.zip, List.getElem?_zipWith, atTx, atRow]
  exact List.all_eq_true.mp all.2 _ (List.mem_of_getElem? atPair)

theorem charge_row_binding {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges} {i : Nat} {x : Tx} {r : Coins.Resolved}
    (charged : charge source xs out records = .ok c)
    (atTx : xs[i]? = some x) (atRow : out.rows[i]? = some r) :
    scripts x = scripts (Tx.ofFrame r.frame) ∧ r.frame.request.ordinal = i ∧
    r.frame.request.source.bytes = source.bytes ∧ r.frame.request.source.Valid ∧
    source.position ≤ r.frame.request.source.position ∧
    r.frame.request.source.limit ≤ source.limit ∧
    r.spent.map Coins.Coin.point =
      (if (scripts x).coinbase then [] else (scripts x).inputs.map Prod.fst ++ (scripts x).pqInputs) := by
  have row := charge_row charged atTx atRow
  simp only [rowAgrees, Bool.and_eq_true, decide_eq_true_eq] at row
  exact row.1.1

theorem charge_row_count {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges}
    (charged : charge source xs out records = .ok c) :
    xs.length = out.rows.length := by
  have all := (charge_recover charged).1
  simp only [rowsAgree, Bool.and_eq_true, decide_eq_true_eq] at all
  exact all.1

theorem charge_static {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges}
    (charged : charge source xs out records = .ok c) :
    StaticRows xs c.legacy := by
  have recovered := charge_recover charged
  rw [recovered.2.2.2.2.2.1]
  exact (staticLegacy_iff xs _).1 rfl

theorem charge_within {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges}
    (charged : charge source xs out records = .ok c) :
    PQ.Within source.position source.limit (records.map PQ.Record.resource) ∧
    ∀ r ∈ records, r.input.script = r.input.span.extract source.bytes := by
  have contained := (charge_recover charged).2.2.2.2.1
  exact ⟨intervals_within _ _ _ contained, intervals_original _ _ _ contained⟩

theorem charge_complete {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record}
    (rows : rowsAgree source xs out.rows = true) (supported : PQ.supported out = true)
    (order : records.map PQ.Record.input = PQ.jobs out) (valid : source.Valid)
    (contained : intervals source source.position records = true)
    (limit : staticLegacy xs + (out.rows.map p2shRow).sum +
      (records.map fun r => r.resource.sigops).sum ≤ 20000) :
    charge source xs out records = .ok
      ⟨staticLegacy xs, (out.rows.map p2shRow).sum,
        (records.map fun r => r.resource.sigops).sum,
        (records.map fun r => r.resource.dynamic).sum,
        (records.map fun r => r.input.span.length).sum⟩ := by
  simp [charge, rows, supported, order, valid, contained, Charges.total, limit, pure, Except.pure]

private theorem records_cost (rs : List PQ.Record)
    (cost : ∀ r ∈ rs, r.resource.dynamic ≤ r.input.span.length / 7812) :
    (rs.map (fun r => r.resource.dynamic)).sum * 7812 ≤
      (rs.map (fun r => r.input.span.length)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head := (Nat.le_div_iff_mul_le (by decide : 0 < 7812)).mp (cost r (by simp))
    have tail := ih (by intro x mem; exact cost x (by simp [mem]))
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add head tail

theorem charge_covered_bound {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges}
    (charged : charge source xs out records = .ok c) :
    c.covered ≤ source.limit - source.position := by
  have recovered := charge_recover charged
  have bounded := intervals_covered source source.position records recovered.2.2.2.2.1
  rw [recovered.2.2.2.2.2.1]
  exact bounded

theorem charge_dynamic_covered {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges} {p q b t}
    (charged : charge source xs out records = .ok c)
    (executed : (PQ.check p q b t).2 = .ok ⟨out, records⟩) :
    c.dynamic ≤ c.covered / 7812 := by
  have authorized := (PQ.check_iff ..).mp executed
  have cost : ∀ r ∈ records, r.resource.dynamic ≤ r.input.span.length / 7812 := by
    intro r member
    exact (authorized.execution r member).cost.1
  have bound := records_cost records cost
  have recovered := charge_recover charged
  rw [recovered.2.2.2.2.2.1]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 7812)).mpr bound

/-- Only successful authorization establishes the dynamic cost of the same
records. The coverage interval is checked by the resource consumer itself. -/
theorem charge_dynamic_bound {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges} {p q b t}
    (charged : charge source xs out records = .ok c)
    (executed : (PQ.check p q b t).2 = .ok ⟨out, records⟩) :
    c.dynamic ≤ (source.limit - source.position) / 7812 := by
  have recovered := charge_recover charged
  have within := intervals_within source source.position records recovered.2.2.2.2.1
  have bound := PQ.interval_cost executed within
  rw [recovered.2.2.2.2.2.1]
  simpa [PQ.Coverage.resources, List.map_map, Function.comp_def] using bound

theorem charge_dynamic_256 {source : Cursor} {xs : List Tx} {out : Coins.Proposal}
    {records : List PQ.Record} {c : Charges} {p q b t}
    (charged : charge source xs out records = .ok c)
    (executed : (PQ.check p q b t).2 = .ok ⟨out, records⟩)
    (size : source.limit - source.position ≤ 2000000) :
    c.dynamic ≤ 256 := by
  have bound := charge_dynamic_bound charged executed
  omega

end Zcash.Experimental.NU8.Policy
