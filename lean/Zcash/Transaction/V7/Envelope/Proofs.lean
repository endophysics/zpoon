module

public import Zcash.Transaction.V7.Envelope.Basics
public import Zcash.Transaction.V7.Envelope.Exec
public import Zcash.Transaction.V7.Envelope.MapProofs

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

private theorem bind_ok {α β} (act : Except Error α) (next : α → Except Error β) (y : β) :
    (act >>= next) = .ok y ↔ ∃ x, act = .ok x ∧ next x = .ok y := by
  cases act <;> simp [bind, Except.bind]

private theorem map_ok {α} (act : Except DecodeError α) (f : DecodeError → Error) (x : α) :
    act.mapError f = .ok x ↔ act = .ok x := by
  cases act <;> simp [Except.mapError]

private theorem guard_ok {α} (p : Prop) [Decidable p] (act : Except Error α) (e : Error) (x : α) :
    (if p then act else .error e) = .ok x ↔ p ∧ act = .ok x := by
  by_cases h : p <;> simp [h]

private theorem pure_ok {α} (x y : α) : (pure x : Except Error α) = .ok y ↔ x = y := by
  simp [pure, Except.pure]

theorem readHeader_iff (c : Cursor) (h : Header) (n : Cursor) :
    readHeader c = .ok (h,n) ↔ HeaderSpec c h n := by
  simp only [readHeader, bind_ok, Prod.exists, map_ok, guard_ok, pure_ok, Prod.mk.injEq, readLE_iff]
  constructor
  · rintro ⟨_, a, w, _, b, g, sel, _, d, branch, _, _, expiry, rfl, rfl⟩
    exact ⟨a, b, d, w, g, sel, branch, expiry⟩
  · rintro ⟨a, b, d, w, g, sel, branch, expiry⟩
    exact ⟨_, a, w, _, b, g, sel, _, d, branch, _, n, expiry, rfl, rfl⟩

private theorem readRecord_iff {α} (reader : Cursor → Except Error (α × Cursor))
    (body : Cursor → α → Cursor → Prop) (law : ∀ c v n, reader c = .ok (v,n) ↔ body c v n)
    (c : Cursor) (l : Located α) (n : Cursor) :
    readRecord reader c = .ok (l,n) ↔ RecordSpec body c l n := by
  simp only [readRecord, bind_ok, Prod.exists, map_ok, pure_ok, Prod.mk.injEq, readCompactSize64_iff, law]
  constructor
  · rintro ⟨_, a, t, _, b, v, _, _, bodySpec, rfl, rfl⟩
    exact ⟨rfl, a, b, t, v, bodySpec⟩
  · rintro ⟨start, a, b, t, v, bodySpec⟩
    exact ⟨_, a, t, _, b, v, _, n, bodySpec, by rw [← start], rfl⟩

theorem readDelta_iff (c : Cursor) (l : Located Int) (n : Cursor) :
    readDelta c = .ok (l,n) ↔ DeltaSpec c l n := by
  apply readRecord_iff _ I64Spec
  intro a i b
  simp only [map_ok, readI64_iff]

theorem readBundle_iff (c : Cursor) (l : Located Span) (n : Cursor) :
    readBundle c = .ok (l,n) ↔ BundleSpec c l n := by
  apply readRecord_iff _ VarBytesSpec
  intro a i b
  simp only [readPayload, bind_ok, Prod.exists, map_ok, readCompactSize64_iff, readBytes_iff, VarBytesSpec]

private theorem readMap_iff {α} {minWidth : Nat} {read : Cursor → Except Error (α × Cursor)}
    {element : Cursor → α → Cursor → Prop}
    (law : ∀ c l n, read c = .ok (l,n) ↔ element c l n)
    (pos : 0 < minWidth) (bound : ElementMinimum minWidth element)
    (cap : Nat) (c : Cursor) (xs : List α) (n : Cursor) :
    readMap minWidth cap read c = .ok (xs,n) ↔ CountedSpec element c xs n ∧ xs.length ≤ cap := by
  simp only [readMap, bind_ok, Prod.exists, map_ok, readCompactSize64_iff]
  constructor
  · rintro ⟨count, a, size, steps⟩
    obtain ⟨s, fits⟩ := readCountedBody_sound _ _ _ _ _ _ element law steps
    exact ⟨⟨count, a, size, s.length_eq, s⟩, s.length_eq ▸ fits⟩
  · rintro ⟨⟨count, a, size, eq, steps⟩, fits⟩
    exact ⟨count, a, size, readCountedBody_complete _ _ _ _ _ _ element law pos bound
      (compactSize64Spec_next_valid size) steps (eq ▸ fits)⟩

/-- Both directions for the actual parser; no bound on a key other than its wire width. -/
theorem decodePrefixWithBudget_iff (b : Budget) (c : Cursor) (v : View) (n : Cursor) :
    decodePrefixWithBudget b c = .ok (v,n) ↔ ViewWireSpec c v n ∧ b.Allows v := by
  simp only [decodePrefixWithBudget, bind_ok, Prod.exists, guard_ok, Except.ok.injEq, Prod.mk.injEq,
    readHeader_iff, readMap_iff readDelta_iff (by decide : 0 < 10) deltaMinimum,
    readMap_iff readBundle_iff (by decide : 0 < 3) bundleMinimum, checkMaps_iff]
  constructor
  · rintro ⟨_, h, header, _, d, ⟨ds, bd⟩, _, e, ⟨es, be⟩, _, _, ⟨auth, ba⟩,
      bytes, ⟨nz, canon⟩, rfl, rfl⟩
    exact ⟨⟨rfl, rfl, ⟨h, d, e, header, ds, rfl, es, rfl, auth⟩, nz, canon⟩, bd, be, ba, bytes⟩
  · rintro ⟨⟨src, stop, ⟨h, d, e, header, ds, de, es, ee, auth⟩, nz, canon⟩, bd, be, ba, bytes⟩
    have eq : (⟨c, v.header, v.deltas, d.position, v.effects, e.position, v.auths, n.position⟩ : View) = v := by
      rw [← src, ← de, ← ee, ← stop]
    exact ⟨_, h, header, _, d, ⟨ds, bd⟩, _, e, ⟨es, be⟩, _, n, ⟨auth, ba⟩,
      by rw [eq]; exact bytes, ⟨nz, canon⟩, eq, rfl⟩

theorem decodeExactWithBudget_iff (b : Budget) (c : Cursor) (v : View) (n : Cursor) :
    decodeExactWithBudget b c = .ok (v,n) ↔ ViewWireSpec c v n ∧ b.Allows v ∧ n.position = c.limit := by
  simp only [decodeExactWithBudget, bind_ok, Prod.exists, guard_ok, Except.ok.injEq, Prod.mk.injEq,
    decodePrefixWithBudget_iff]
  constructor
  · rintro ⟨_, _, ⟨s, ok⟩, endEq, rfl, rfl⟩; exact ⟨s, ok, endEq⟩
  · rintro ⟨s, ok, endEq⟩; exact ⟨v, n, ⟨s, ok⟩, endEq, rfl, rfl⟩

theorem decodeCheckedWithBudget_iff (b : Budget) (c : Cursor) (v : View) (n : Cursor) :
    decodeCheckedWithBudget b c = .ok (v,n) ↔
      ViewWireSpec c v n ∧ b.Allows v ∧ n.position = c.limit ∧ v.header.Intrinsic := by
  simp only [decodeCheckedWithBudget, bind_ok, Prod.exists, guard_ok, Except.ok.injEq, Prod.mk.injEq,
    decodeExactWithBudget_iff]
  constructor
  · rintro ⟨_, _, ⟨s, ok, endEq⟩, intrinsic, rfl, rfl⟩; exact ⟨s, ok, endEq, intrinsic⟩
  · rintro ⟨s, ok, endEq, intrinsic⟩; exact ⟨v, n, ⟨s, ok, endEq⟩, intrinsic, rfl, rfl⟩

theorem Budget.Allows.mono {small large : Budget} {v : View}
    (ok : small.Allows v) (more : large.Extends small) : large.Allows v := by
  obtain ⟨dm, de, dp, dt⟩ := more
  obtain ⟨d, e, a, pe, pa, pt⟩ := ok
  have cap (u) : small.cap u ≤ large.cap u := by unfold Budget.cap; omega
  exact ⟨Nat.le_trans d (cap _), Nat.le_trans e (cap _), Nat.le_trans a (cap _),
    fun l h => Nat.le_trans (pe l h) dp, fun l h => Nat.le_trans (pa l h) dp, Nat.le_trans pt dt⟩

theorem decodePrefixWithBudget_mono {small large : Budget} {c n : Cursor} {v : View}
    (read : decodePrefixWithBudget small c = .ok (v,n)) (more : large.Extends small) :
    decodePrefixWithBudget large c = .ok (v,n) := by
  obtain ⟨s, ok⟩ := (decodePrefixWithBudget_iff _ _ _ _).mp read
  exact (decodePrefixWithBudget_iff _ _ _ _).mpr ⟨s, ok.mono more⟩

theorem decodeExactWithBudget_mono {small large : Budget} {c n : Cursor} {v : View}
    (read : decodeExactWithBudget small c = .ok (v,n)) (more : large.Extends small) :
    decodeExactWithBudget large c = .ok (v,n) := by
  obtain ⟨s, ok, last⟩ := (decodeExactWithBudget_iff _ _ _ _).mp read
  exact (decodeExactWithBudget_iff _ _ _ _).mpr ⟨s, ok.mono more, last⟩

private theorem count_cost {α} {elem : Cursor → α → Cursor → Prop} {width : Nat}
    (positive : 0 < width) (minimum : ElementMinimum width elem)
    {c n : Cursor} {xs : List α} (s : CountedSpec elem c xs n) :
    c.position + xs.length + 1 ≤ n.position := by
  obtain ⟨k, a, count, eq, steps⟩ := s
  have x := steps_minimum_bound minimum steps
  have y := count.consumes.position_eq
  have z := compactSizeWidth_positive k
  have u := Nat.mul_le_mul_left k positive
  rw [Nat.mul_one] at u
  omega

private theorem payload_cost {c n : Cursor} {xs : List (Located Span)}
    (s : CountedSpec BundleSpec c xs n) : c.position + payloadBytes xs ≤ n.position := by
  obtain ⟨k, a, count, lengthEq, steps⟩ := s
  have cost (acc : Nat) : a.position + xs.foldl (fun cost l => cost + l.item.body.length) acc ≤
      n.position + acc := by
    clear count lengthEq
    induction steps generalizing acc with
    | nil => simp
    | @cons _ _ _ _ l _ head _ ih =>
      have p := (bundleProgress head).2.2.2.1
      have q := ih (acc + l.item.body.length)
      rw [List.foldl_cons]
      omega
  have start := count.consumes.advances.position_le
  unfold payloadBytes
  have bound := cost 0
  omega

private theorem payload_le {c n : Cursor} {xs : List (Located Span)}
    (s : CountedSpec BundleSpec c xs n) (l) (mem : l ∈ xs) :
    c.position + l.item.body.length ≤ n.position := by
  obtain ⟨_, _, step, _, _, start, last⟩ := s.member_range bundleMinimum mem
  have p := (bundleProgress step).2.2.2.1
  omega

/-- All defaults follow from the bytes consumed, not the size of the backing allocation. -/
theorem ViewWireSpec.default_allows {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    (Budget.forCursor c).Allows v := by
  have last := s.advances.2.2.2.2
  obtain ⟨_, _, _, head, ds, _, es, _, auth⟩ := s.2.2.1
  have start := head.consumes.position_eq
  have d := count_cost (by decide) deltaMinimum ds
  have e := count_cost (by decide) bundleMinimum es
  have a := count_cost (by decide) bundleMinimum auth
  have p := payload_cost es
  have q := payload_cost auth
  simp only [Budget.forCursor, Budget.Allows, Budget.cap, Budget.Payloads, Cursor.remaining]
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
  · intro l m; have := payload_le es l m; omega
  · intro l m; have := payload_le auth l m; omega

theorem decodePrefix_iff (c : Cursor) (v : View) (n : Cursor) :
    decodePrefix c = .ok (v,n) ↔ ViewWireSpec c v n := by
  rw [decodePrefix, decodePrefixWithBudget_iff]
  exact ⟨And.left, fun s => ⟨s, s.default_allows⟩⟩

theorem decodeExact_iff (c : Cursor) (v : View) (n : Cursor) :
    decodeExact c = .ok (v,n) ↔ ViewWireSpec c v n ∧ n.position = c.limit := by
  rw [decodeExact, decodeExactWithBudget_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.default_allows, h.2⟩⟩

theorem decodeChecked_iff (c : Cursor) (v : View) (n : Cursor) :
    decodeChecked c = .ok (v,n) ↔ ViewWireSpec c v n ∧ n.position = c.limit ∧ v.header.Intrinsic := by
  rw [decodeChecked, decodeCheckedWithBudget_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.default_allows, h.2⟩⟩

end Zcash.Transaction.V7.Envelope
