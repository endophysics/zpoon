module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.LegacyReplayProofs
public import Zcash.Transaction.V7.Envelope.LayoutProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Transaction.V7 Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256
open Zcash.Network.Historical Zcash.Pools.Transparent.Script

private theorem signing_at {v coins sites rows} (signed : SigningRows v coins sites rows)
    {i : Nat} {s} (found : sites[i]? = some s) :
    ∃ bytes, rows[i]? = some ⟨s, bytes⟩ ∧ s.info = ByteArray.mk #[0] ∧
      ContextBytes v coins s bytes := by
  induction signed generalizing i with
  | nil => simp at found
  | cons info context _ ih =>
    cases i with
    | zero => simp at found; subst s; exact ⟨_, rfl, info, context⟩
    | succ i => exact ih found

private theorem site_at (t : Transparent.Owned)
    (body : Transparent.BodySpec t.owner.effectCursor t.owner.authCursor t.body)
    {i : Nat} {input} (atInput : t.body.effects.inputs[i]? = some input) :
    ∃ record, (Transparent.sites t .legacy)[i]? = some ⟨t.owner, .legacy, i, input, record⟩ := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atInput
  have h := Transparent.body_auth_lengths body
  cases ha : t.body.auth with
  | none => rw [ha] at h; rw [h.1] at hi; omega
  | some a =>
    rw [ha] at h
    have bound : i < a.legacy.length := h.1.symm ▸ hi
    refine ⟨a.legacy[i], List.getElem?_eq_some_iff.mpr ⟨?_, ?_⟩⟩
    · simpa [Transparent.sites, ha, Nat.lt_min] using And.intro hi bound
    · simp [Transparent.sites, ha]

private theorem inventory_at {v : Joined} {t} {i : Nat} {site} (present : v.transparent = some t)
    (atSite : (Transparent.sites t .legacy)[i]? = some site) :
    (inventory v)[i]? = some (transparentSite site) := by
  have lt := (List.getElem?_eq_some_iff.mp atSite).choose
  simp only [inventory, present, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simpa using lt)]
  simp [atSite]

private theorem source_fields {p q out j x r v roots s} (h : Bound p q out j x r v roots s)
    {t} (present : v.transparent = some t) :
    t.owner.envelope.cursor = x.source ∧ t.owner.key = ⟨0, 0⟩ ∧
    Transparent.BodySpec t.owner.effectCursor t.owner.authCursor t.body := by
  have src := h.computation.ready.original
  rw [h.view] at src
  have select := src.transparentSelection
  rw [present] at select
  obtain ⟨owner, body⟩ := select
  obtain ⟨_, wire, _⟩ := src.envelope
  have lookup : Envelope.lookup v.envelope.effects 0 = some (t.owner.effect.1, t.owner.effect.2) := owner.2.2.1
  have mem := Envelope.lookup_mem lookup
  have key := wire.join_variant (k := t.owner.key)
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,mem.1,rfl⟩)))))
  have id : t.owner.key.typeId = 0 := mem.2
  rw [id, owner.1] at key
  refine ⟨?_, ?_, body⟩
  · rw [owner.2.1, wire.1]; exact h.source
  · change Envelope.Key.mk t.owner.key.typeId t.owner.key.variant = _
    rw [id, Option.some.inj key.symm]

/-- The selected message is a model hash of the complete resolved projections,
including PQ. The context names the *outer* spent output, also for P2SH. -/
def message (r : Coins.Resolved) (s : Computed) (site : Transparent.Site)
    (bytes : ByteArray) : Digest :=
  Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
    (Meaning.preimage Model.hash s.result.txid (Coins.signingCoins r) ⟨transparentSite site, bytes⟩)

def OriginalJob (j i : Nat) (x : Coins.Occurrence) (r : Coins.Resolved) (s : Computed)
    (v : Joined) (t : Transparent.Owned) (input : Transparent.InputView) (work : Job) : Prop :=
  ∃ record coin bytes,
    let site : Transparent.Site := ⟨t.owner, .legacy, i, input, record⟩
    (Transparent.sites t .legacy)[i]? = some site ∧
    t.owner.envelope.cursor = x.source ∧ t.owner.key = ⟨0, 0⟩ ∧
    record.info.extract x.source.bytes = ByteArray.mk #[0] ∧
    (Coins.signingCoins r).legacy[i]? = some coin ∧ coin.outpoint = input.data.previousOutput ∧
    ContextBytes v (Coins.signingCoins r) (transparentSite site) bytes ∧
    work = job j t site coin (message r s site bytes)

private theorem job_at {p q out j x r v roots s} (h : Bound p q out j x r v roots s)
    {t} (present : v.transparent = some t) {i : Nat} {input}
    (atInput : t.body.effects.inputs[i]? = some input) :
    ∃ work, (jobsFor r (some s))[i]? = some work ∧ OriginalJob j i x r s v t input work := by
  obtain ⟨cursor, key, body⟩ := source_fields h present
  obtain ⟨record, hs⟩ := site_at t body atInput
  let site : Transparent.Site := ⟨t.owner, .legacy, i, input, record⟩
  obtain ⟨rows, ⟨matched, sites, chosen, signed⟩, signatures⟩ := h.eligible
  change sites = inventory v at chosen
  subst sites
  obtain ⟨bytes, row, info, ctx⟩ := signing_at signed (inventory_at present hs)
  have fields := ctx
  simp only [ContextBytes, transparentSite] at fields
  obtain ⟨_, _, coin, _, hc, _⟩ := fields
  have hi : (inputLists v).1[i]? = some input := by simp [inputLists, present, atInput]
  have digest : s.result.signatures[i]? = some (message r s site bytes) := by
    rw [signatures, List.getElem?_map, row]; rfl
  refine ⟨job j t site coin (message r s site bytes), ?_, record, coin, bytes,
    hs, cursor, key, ?_, hc, matched.legacy_at hc hi, ctx, rfl⟩
  · simp [jobsFor, h.body, present, List.zip, List.getElem?_zipWith, hs, hc, digest, h.ordinal, site]
  · change record.info.extract t.owner.envelope.cursor.bytes = _ at info
    rwa [cursor] at info

private theorem job_count {p q out j x r v roots s} (h : Bound p q out j x r v roots s)
    {t} (present : v.transparent = some t) :
    (jobsFor r (some s)).length = t.body.effects.inputs.length := by
  apply Nat.le_antisymm
  · have size := Transparent.sites_length t (source_fields h present).2.2 .legacy
    simp only [jobsFor, h.body, present, List.length_map, List.length_zip, size]
    exact Nat.min_le_left ..
  · apply Nat.le_of_not_gt
    intro lt
    obtain ⟨_, found, _⟩ := job_at h present (List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩)
    simp at found

/-- The number of groups is the number of source occurrences. An old body or
absent transparent bundle contributes the empty group, not a missing row. -/
theorem Authorized.groups_exact {p q t c} (ok : Authorized p q t c) :
    (groups c.proposal).length = q.transactions.length ∧
    (∀ (j : Nat) r, c.proposal.rows[j]? = some r →
      ∃ s, c.proposal.signatures[j]? = some s ∧ (groups c.proposal)[j]? = some (jobsFor r s)) ∧
    c.legacy.map Record.input = (groups c.proposal).flatten := by
  obtain ⟨_,_,_,_,_,_,_,walked,signed,_⟩ := ok.resolved
  have len := congrArg List.length walked.coverage.1
  simp [normalize] at len
  have same : c.proposal.rows.length = c.proposal.signatures.length := by
    generalize c.proposal.rows = rs, c.proposal.signatures = ss at signed ⊢
    induction signed with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  refine ⟨by simp [groups, ← same, len], ?_, ok.order⟩
  intro j r atRow
  obtain ⟨s, atSign, _⟩ := signed.index atRow
  exact ⟨s, atSign, by simp [groups, List.zip, List.getElem?_zipWith, atRow, atSign]⟩

private theorem flatten_at {α : Type} {xs : List (List α)} {j i : Nat} {group x}
    (row : xs[j]? = some group) (found : group[i]? = some x) :
    xs.flatten[(xs.take j).flatten.length + i]? = some x := by
  induction xs generalizing j with
  | nil => simp at row
  | cons head tail ih =>
    cases j with
    | zero =>
      simp at row; subst group
      simpa using (List.getElem?_append_left (l₂ := tail.flatten)
        (List.getElem?_eq_some_iff.mp found).choose).trans found
    | succ j =>
      simp only [List.flatten_cons, List.take_succ_cons, List.length_append, Nat.add_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih row

def offset (out : Coins.Proposal) (j : Nat) := ((groups out).take j).flatten.length

theorem Authorized.row {p q t c} (ok : Authorized p q t c)
    {j : Nat} {x} (original : q.transactions[j]? = some x) :
    ∃ r, c.proposal.rows[j]? = some r ∧ Coins.Original q.parameters {x with selection := .all} r.frame ∧
      Coins.Aligned r.frame.inputs r.spent := by
  obtain ⟨_,_,_,_,_,_,_,walked,_⟩ := ok.resolved
  obtain ⟨r, row, _, source, aligned, _⟩ := walked.coverage.2 _ _ (normalize_at original)
  exact ⟨r, row, source, aligned⟩

theorem Authorized.empty {p q t c} (ok : Authorized p q t c) :
    c.legacy = [] ↔ ∀ group ∈ groups c.proposal, group = [] := by
  have order := ok.groups_exact.2.2
  rw [← List.map_eq_nil_iff (f := Record.input), order, List.flatten_eq_nil_iff]

theorem OriginalJob.operands {j i x r s v bundle input} {record : Record}
    (origin : OriginalJob j i x r s v bundle input record.input)
    {site ops stack l}
    (visit : VM.EvaluationSigning record.input.context record.input.unlock record.input.lock
      record.events site ops stack) (layout : VM.Layout site ops stack (.ok l)) :
    ∀ sig ∈ l.signatures, sig.size = 0 ∨ sig[sig.size - 1]?.getD 0 = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,work⟩ := origin
  exact VM.evaluation_signing_layout visit (by rw [work]; rfl) layout

/-- Every input, even with no events, has its own record at the exact
flattened offset. The same row supplies the economic readback in `Bound`. -/
theorem every_input {p q t c} (ok : (check p q t).2 = .ok c)
    {j : Nat} {x r v roots bundle} (original : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) :
    ∃ s group, Bound p q c.proposal j x r v roots s ∧ (groups c.proposal)[j]? = some group ∧
      group.length = bundle.body.effects.inputs.length ∧
      ∀ (i : Nat) input, bundle.body.effects.inputs[i]? = some input →
        ∃ record, c.legacy[offset c.proposal j + i]? = some record ∧
          OriginalJob j i x r s v bundle input record.input ∧ Execution record (.ok ()) := by
  have a := (check_iff ..).mp ok
  have submitted := (Authorization.submit_iff p q c.proposal).mpr ⟨a.epoch, a.registered, a.resolved⟩
  obtain ⟨s, h⟩ := bound submitted original row modern
  obtain ⟨other, atSign, atGroup⟩ := a.groups_exact.2.1 j r row
  have eq := Option.some.inj (atSign.symm.trans h.signed)
  subst other
  refine ⟨s, _, h, atGroup, job_count h present, ?_⟩
  intro i input atInput
  obtain ⟨work, found, source⟩ := job_at h present atInput
  have atWork := flatten_at atGroup found
  rw [← a.groups_exact.2.2, List.getElem?_map] at atWork
  obtain ⟨record, atRecord, rfl⟩ := Option.map_eq_some_iff.mp atWork
  exact ⟨record, atRecord, source, a.execution _ (List.mem_of_getElem? atRecord)⟩

/-- Primitive truth joins the selected job to actual verification, rather
than using a claim about a supplied signature or the script's final value. -/
theorem OriginalJob.verification {j i x r s v bundle input} {record : Record} {result}
    (origin : OriginalJob j i x r s v bundle input record.input)
    (execution : Execution record result) {primitives : VM.Primitives}
    (truth : ∀ e ∈ record.events, VM.Meaning primitives e)
    {before after trial digest b}
    (event : record.events = before ++ VM.Event.verify trial digest b :: after) :
    digest = record.input.message.val ∧ VM.VerifyOrigin (.verify trial digest b) ∧
    b = primitives.verify trial.candidate.key trial.der record.input.message.val ∧
    ∃ k, Consumed (program record.input) before (.verify trial k) ∧ VM.Runs (k b) after result := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,work⟩ := origin
  have v7 : record.input.context.requireAll = true := by rw [work]; rfl
  obtain ⟨same, source, rest⟩ := execution.trial v7 event
  have meaning : b = primitives.verify trial.candidate.key trial.der digest :=
    truth (.verify trial digest b) (by simp [event])
  exact ⟨same, source, same ▸ meaning, rest⟩

end Zcash.Experimental.NU8.Authorization.Legacy
