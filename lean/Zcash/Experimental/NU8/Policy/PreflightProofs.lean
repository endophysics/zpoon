module

public import Zcash.Experimental.NU8.Policy.Preflight
public import Zcash.Experimental.NU8.Policy.SelectionProofs
public import Zcash.Experimental.NU8.Policy.AdmissionProofs
public import Zcash.Experimental.NU8.Policy.LimitsProofs
public import Zcash.Experimental.NU8.Block.ProjectionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Policy
open Zcash.Transaction Zcash.Validation.Historical Zcash.Transaction.V7.Shielded.Laws

private theorem format_iff (c t) : checkFormat c t = .ok () ↔ Format c t := by
  cases t with
  | old v => cases v <;> simp only [checkFormat, Format, guard_ok, reduceCtorEq, and_true]
  | v7 v => simp only [checkFormat, Format, guard_ok, checkEnvelope_iff]

private theorem unit_exists (p : Unit → Prop) : (∃ x, p x) ↔ p () :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(),h⟩⟩

private theorem all_iff {α ε : Type} (f : α → Except ε Unit) (xs : List α) :
    inspectAll f xs = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [inspectAll]
  | cons a xs ih => simp only [inspectAll, bind_ok, unit_exists, ih, List.forall_mem_cons]

private theorem formats_iff (c) (xs : List Block.Wire.Tx) :
    inspectAll (inspectFormat c) xs.zipIdx = .ok () ↔ ∀ t ∈ xs, Format c t := by
  simp only [all_iff, Prod.forall, inspectFormat, map_ok, format_iff]
  constructor
  · intro h t ht
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp ht
    exact h t i (by simp [List.mem_zipIdx_iff_getElem?, hit])
  · intro h t i hit
    exact h t (List.mem_of_getElem? (by simpa [List.mem_zipIdx_iff_getElem?] using hit))

private theorem fmap_ok {α β ε : Type} (x : Except ε α) (f : α → β) (y : β) :
    f <$> x = .ok y ↔ ∃ z, x = .ok z ∧ f z = y := by
  cases x <;> simp [Functor.map, Except.map]

private theorem project_zipIdx (xs : List Block.Item) (start : Nat) (ts : List Tx) :
    (xs.zipIdx start).mapM projectTransaction = .ok ts ↔ xs.mapM project = .ok ts := by
  induction xs generalizing start ts with
  | nil => simp [List.zipIdx_nil, List.mapM_nil, pure_ok]
  | cons x xs ih =>
    simp [List.zipIdx_cons, List.mapM_cons, projectTransaction, bind_ok, map_ok, fmap_ok, ih]

private theorem prepare_zipIdx (xs : List (Block.Wire.Tx × Nat)) (budget : Nat) (items : List Block.Item) :
    xs.mapM (prepareTransaction budget) = .ok items ↔ xs.mapM (Block.prepare budget) = .ok items := by
  induction xs generalizing items with
  | nil => simp [List.mapM_nil, pure_ok]
  | cons x xs ih =>
    simp [List.mapM_cons, prepareTransaction, bind_ok, map_ok, fmap_ok, ih]

private theorem inspect_iff (c) (xs : List Tx) : inspectAll (inspectTransaction c) xs.zipIdx = .ok () ↔
    ∀ (i : Nat) t, xs[i]? = some t → Admitted c i t ∧ Eligible c.height c.time t := by
  simp only [all_iff, Prod.forall, inspectTransaction, map_ok, inspectTx, bind_ok, unit_exists, admit_iff, timing_iff]
  constructor
  · intro h i t hit
    exact h t i (by simp [List.mem_zipIdx_iff_getElem?, hit])
  · intro h t i hit
    exact h i t (by simpa [List.mem_zipIdx_iff_getElem?] using hit)

theorem thrown {ε α β : Type} (e : ε) (k : α → Except ε β) :
    ((throw e : Except ε α) >>= k) = .error e := rfl

theorem reject_iff {ε α : Type} (p : Prop) [Decidable p] (e : ε) (x : Except ε α) (a : α) :
    (if p then .error e else x) = .ok a ↔ ¬p ∧ x = .ok a := by
  by_cases h : p <;> simp [h]

/-- The extra domain is precisely the existing bounded work plan and its
modern projections. In particular no availability of primitive answers is
required to *construct* this flight. -/
structure Ready (d : Deployment) (q : Block.Input) (f : Flight) : Prop where
  plan : Block.preflight q = .ok f.plan
  rows : f.plan.items.mapM project = .ok f.transactions
  legacy : f.legacy = staticLegacy f.transactions
  cheap : f.legacy ≤ f.context.maxSigops
  policy : Conditions d q.cursor f.plan.view f.context f.transactions

theorem preflight_iff (d q f) : preflight d q = .ok f ↔ Ready d q f := by
  simp only [preflight, thrown, reject_iff, bind_ok, map_ok, pure_ok, Nat.not_lt, select_iff,
    inspect_iff, checkLimits_iff, formats_iff, project_zipIdx, prepare_zipIdx, unit_exists]
  constructor
  · rintro ⟨size, v, wire, c, selected, ne, pad, fmt, items, planned, xs, proj, eligible,
      within, cost, rfl⟩
    have hp : Block.preflight q = .ok ⟨v, items⟩ := by
      simp only [Block.preflight, thrown, reject_iff, bind_ok, map_ok, pure_ok, Nat.not_lt]
      exact ⟨size, v, wire, ne, pad, items, planned, rfl⟩
    have p := Block.preflight_sound hp
    exact ⟨hp, proj, rfl, cost, selected, p.wire, size, p.nonempty,
      (Block.traversal proj).1.trans p.length, fmt, eligible, within⟩
  · rintro ⟨hp, proj, rfl', cost, selected, _, size, _, _, fmt, eligible, within⟩
    simp only [Block.preflight, thrown, reject_iff, bind_ok, map_ok, pure_ok, Nat.not_lt] at hp
    obtain ⟨_, v, wire, ne, pad, items, planned, eq⟩ := hp
    cases f with
    | mk c plan xs n =>
      change _ = plan at eq
      subst plan
      change n = staticLegacy xs at rfl'
      subst n
      exact ⟨size, v, wire, c, selected, ne, pad, fmt, items, planned, xs, proj,
        eligible, within, cost, rfl⟩

/-- Source correspondence independent of a projected transaction identifier.
`Digest.V7.Source` includes the actual auth and effect owners, companions,
coinbase and typed transparent selection at the restricted cursor. -/
inductive Origin : Block.Wire.Tx → Tx → Prop where
  | v5 (v : V5.View) : Origin (.old (.v5 v)) (.old (.v5 (V5Projection.fields v)))
  | v6 (v : V6.View) : Origin (.old (.v6 v)) (.old (.v6 (V6Projection.fields v)))
  | v7 {v w} : Digest.V7.Source (Block.Wire.Tx.v7 v).source w →
      w.envelope = { v with cursor := (Block.Wire.Tx.v7 v).source } → Origin (.v7 v) (.v7 w)

private theorem origin {tx i budget item t}
    (wire : Block.Wire.TxSpec tx.cursor tx tx.next)
    (prepared : Block.prepare budget (tx,i) = .ok item) (projected : project item = .ok t) :
    Origin tx t := by
  cases tx with
  | old v =>
    simp only [Block.prepare, bind_ok, map_ok] at prepared
    obtain ⟨p, done, result⟩ := prepared
    have eq := MixedBlockProjection.planTransaction_view done
    subst v
    cases p with
    | preV5 view _ _ =>
      by_cases fit : view.span.length ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes
      · simp only [fit, ↓reduceIte, pure_ok] at result
        subst item
        contradiction
      · simp [fit, throw, throwThe, MonadExceptOf.throw] at result
    | v5 x _ =>
      simp only [pure_ok] at result
      subst item
      cases projected
      exact Origin.v5 x
    | v6 x _ =>
      simp only [pure_ok] at result
      subst item
      cases projected
      exact Origin.v6 x
  | v7 v =>
    simp only [Block.prepare, bind_ok, map_ok, Digest.V7.decode_iff, pure_ok] at prepared
    obtain ⟨w, ⟨source, _⟩, rfl⟩ := prepared
    cases projected
    obtain ⟨_, spec, _⟩ := source.envelope
    have a := (V7.Envelope.decodePrefix_iff ..).mpr spec
    have b := (V7.Envelope.decodePrefix_iff ..).mpr (Block.Wire.TxSpec.v7_restrict_exact wire)
    exact .v7 source (Prod.mk.inj (Except.ok.inj (a.symm.trans b))).1

theorem Ready.original {d q f} (ready : Ready d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw) :
    Format f.context raw ∧ raw.source = ⟨q.cursor.bytes, raw.span.start, raw.span.stop⟩ ∧
    raw.span.length ≤ q.cursor.remaining ∧ q.cursor.remaining ≤ 2_000_000 ∧
    ∃ t, f.transactions[i]? = some t ∧ Origin raw t ∧ Admitted f.context i t ∧
      Eligible f.context.height f.context.time t := by
  have p := ready.policy
  obtain ⟨wire, _, _, ⟨lo, hi⟩, source⟩ := Block.Wire.ViewWireSpec.transaction_at p.wire hit
  rw [p.wire.2.1] at lo
  rw [p.wire.2.2.1] at hi
  obtain ⟨item, atItem, ok⟩ := (Block.preflight_sound ready.plan).every i raw hit
  obtain ⟨t, atTx, mapped⟩ := (Block.traversal ready.rows).2 i item atItem
  exact ⟨p.formats _ (List.mem_of_getElem? hit), source,
    Nat.le_trans (Nat.sub_le_sub_right hi _) (Nat.sub_le_sub_left lo _), p.bytes,
    t, atTx, origin wire ok mapped, p.every i t atTx⟩

theorem Ready.partition {d q f} (ready : Ready d q f) :
    Zcash.Block.Framing.Covers q.cursor.position
      (f.plan.view.header.span :: f.plan.view.countSpan ::
        f.plan.view.transactions.map Block.Wire.Tx.span) q.cursor.limit := by
  have h := ready.policy.wire
  simpa only [h.2.1, h.2.2.1] using Block.Wire.ViewWireSpec.coverage h

theorem Ready.coinbase {d q f} (ready : Ready d q f) :
    (∃ head, f.transactions[0]? = some head ∧ head.coinbase = true) ∧
    ∀ (i : Nat) t, f.transactions[i]? = some t → (t.coinbase = true ↔ i = 0) := by
  have every : ∀ (i : Nat) t, f.transactions[i]? = some t → (t.coinbase = true ↔ i = 0) := by
    intro i t hit
    have h := (ready.policy.every i t hit).1
    have eq : t.coinbase = (i == 0) := by
      cases t with
      | old b => exact h.1
      | v7 v => exact admitted_v7_coinbase_ordinal h
    rw [eq, beq_iff_eq]
  have pos : 0 < f.transactions.length := by
    rw [ready.policy.lengths]
    exact Nat.pos_of_ne_zero (fun h => ready.policy.nonempty (List.length_eq_zero_iff.mp h))
  have first := List.getElem?_eq_getElem pos
  exact ⟨⟨_, first, (every 0 _ first).mpr rfl⟩, every⟩

/-- Absence follows from the actual allowed constructors before applying the
aggregate zero guard. Even a synthetic V5 DTO cannot introduce a JoinSplit. -/
theorem Ready.no_joinsplits {d q f} (ready : Ready d q f) :
    (counts f.transactions).joinSplits = 0 := by
  apply counts_no_joinsplits
  intro b mem
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
  have bound := List.getElem?_eq_some_iff.mp hit |>.choose
  rw [ready.policy.lengths] at bound
  obtain ⟨t, atT, fromRaw, _⟩ := (ready.original (List.getElem?_eq_getElem bound)).2.2.2.2
  have eq := Option.some.inj (atT.symm.trans hit)
  subst t
  generalize f.plan.view.transactions[i] = raw at fromRaw
  cases fromRaw
  rfl

end Zcash.Experimental.NU8.Policy
