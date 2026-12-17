module

public import Zcash.Experimental.NU8.Fees.ModernExec
public import Zcash.Transaction.V7.Shielded.ProjectionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Accounting.PoolEffects

private theorem bind_ok {α β} {ε} (x : Except ε α) (f : α → Except ε β) (y : β) :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

private theorem map_ok {α ε δ} (x : Except ε α) (f : ε → δ) (a : α) :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

private theorem guard_ok {α} (p : Prop) [Decidable p] (x : Except String α)
    (e : String) (y : α) : (if p then x else .error e) = .ok y ↔ p ∧ x = .ok y := by
  by_cases h : p <;> simp [h]

theorem checkFee7_iff (m : Int) (v : Envelope.View) : checkFee7 m v = true ↔ Fee7 m v := by
  cases h : isCB7 v <;> simp [checkFee7, Fee7, h] <;> omega

theorem checkRemoval7_iff (m : Int) (v : Envelope.View) : checkRemoval7 m v = true ↔ Removal7 m v := by
  simp only [checkRemoval7, Removal7, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem declare7_iff (m : Int) (c : Cursor) (v : Envelope.View) :
    declare7 m c = .ok v ↔ Declared7 m c v := by
  simp only [declare7, bind_ok, Prod.exists, map_ok, Envelope.decodeExact_iff, guard_ok,
    checkFee7_iff, checkRemoval7_iff, Except.ok.injEq]
  constructor
  · rintro ⟨v',n,⟨w,last⟩,reg,fee,rem,bal,rfl⟩
    exact ⟨⟨n,w,last⟩,reg,fee,rem,bal⟩
  · intro h
    obtain ⟨n,w,last⟩ := h.wire
    exact ⟨v,n,⟨w,last⟩,h.registry,h.fee,h.removalRules,h.balance,rfl⟩

theorem checkBundleDirection7_iff (x : Option (Shielded.Owned Shielded.Protocol.View)) :
    checkBundleDirection7 x = true ↔ BundleDirection7 x := by
  simp [checkBundleDirection7, BundleDirection7, or_assoc]

theorem bind7_iff (m : Int) (c : Cursor) (v : Envelope.View) (p : Shielded.Projection) :
    bind7 m c v = .ok p ↔ Bound7 m c v p := by
  simp only [bind7, guard_ok, bind_ok, map_ok, Shielded.decodeWithBudget_iff,
    Bool.and_eq_true, checkBundleDirection7_iff, Except.ok.injEq]
  constructor
  · rintro ⟨transparent,p',⟨src,budget⟩,linked,policy,range,⟨direction,bundles⟩,rfl⟩
    exact ⟨transparent,src,budget,linked,policy,range,direction,bundles⟩
  · intro h
    exact ⟨h.transparent,p,⟨h.source,h.budget⟩,h.linked,h.policy,h.range,⟨h.direction,h.bundles⟩,rfl⟩

theorem bind7_directions {m c v p} (ok : bind7 m c v = .ok p) :
    BundleDirection7 p.orchard ∧ BundleDirection7 p.ironwood :=
  ((bind7_iff ..).mp ok).bundles

private def bucket (xs : List (Envelope.Located Int)) (t : Nat) : Int :=
  (xs.map (fun x => if x.item.key.typeId = t then x.item.body else 0)).sum

private theorem bucket_absent {xs : List (Envelope.Located Int)} {t : Nat}
    (h : ∀ x ∈ xs, x.item.key.typeId ≠ t) : bucket xs t = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne := h x (by simp)
    have rest : ∀ x ∈ xs, x.item.key.typeId ≠ t := by
      intro y mem
      exact h y (by simp [mem])
    change (if x.item.key.typeId = t then x.item.body else 0) + bucket xs t = 0
    simp [ne, ih rest]

private theorem lookup_bucket (xs : List (Envelope.Located Int))
    (ord : Envelope.Ordered (Envelope.keys xs)) (t i : Nat) :
    ((Envelope.lookupFrom xs t i).map (fun x => x.2.item.body)).getD 0 = bucket xs t := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have pair := List.pairwise_cons.mp ord
    have tail : Envelope.Ordered (Envelope.keys xs) := pair.2
    by_cases hit : x.item.key.typeId = t
    · have absent : ∀ y ∈ xs, y.item.key.typeId ≠ t := by
        intro y mem eq
        have lt := pair.1 y.item.key (List.mem_map.mpr ⟨y,mem,rfl⟩)
        change x.item.key.typeId < y.item.key.typeId at lt
        omega
      change ((Envelope.lookupFrom (x :: xs) t i).map (fun x => x.2.item.body)).getD 0 =
        (if x.item.key.typeId = t then x.item.body else 0) + bucket xs t
      simp [Envelope.lookupFrom, hit, bucket_absent absent]
    · change ((Envelope.lookupFrom (x :: xs) t i).map (fun x => x.2.item.body)).getD 0 =
        (if x.item.key.typeId = t then x.item.body else 0) + bucket xs t
      simp [Envelope.lookupFrom, hit, ih tail (i+1)]

private theorem bucket_partition (xs : List (Envelope.Located Int))
    (allowed : ∀ x ∈ xs, x.item.key.typeId ≤ 6) :
    bucket xs 0 + bucket xs 1 + bucket xs 2 + bucket xs 3 +
      bucket xs 4 + bucket xs 5 + bucket xs 6 = (xs.map (fun x => x.item.body)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have bound := allowed x (by simp)
    have rest : ∀ y ∈ xs, y.item.key.typeId ≤ 6 := by
      intro y mem
      exact allowed y (by simp [mem])
    have partition := ih rest
    have cases : x.item.key.typeId = 0 ∨ x.item.key.typeId = 1 ∨
        x.item.key.typeId = 2 ∨ x.item.key.typeId = 3 ∨ x.item.key.typeId = 4 ∨
        x.item.key.typeId = 5 ∨ x.item.key.typeId = 6 := by omega
    rcases cases with a | a | a | a | a | a | a <;>
      simp only [bucket, List.map_cons, List.sum_cons, a, reduceCtorEq, ↓reduceIte] at * <;> omega

private theorem selection_balance {α : Type} {v : Envelope.View} {t : Nat}
    {R : Cursor → Cursor → α → Prop} {x : Option (Shielded.Owned α)}
    (reg : ∀ a ∈ v.deltas, a.item.key.variant = 0)
    (sel : Shielded.SelectionSpec v t R x) :
    ownedBalance x = delta v t := by
  cases x with
  | none =>
    cases d : (v.join t).delta with
    | none => simp [ownedBalance, delta, Envelope.Join.deltaValue, d]
    | some a =>
      obtain ⟨i, entry⟩ := a
      have found : Envelope.lookup v.deltas t = some (i,entry) := by
        simpa [Envelope.View.join] using d
      have variant := reg entry (Envelope.lookup_mem found).1
      have known : (v.join t).variant = some 0 := by
        simp [Envelope.View.join, found, variant]
      exact (sel known).elim
  | some a =>
    have orig := sel.1
    have d := orig.2.2.2.2
    cases e : (v.join t).delta with
    | none => simp [ownedBalance, Shielded.Owner.balance, Shielded.Owner.physical, delta,
        Envelope.Join.deltaValue, ← d, e]
    | some a =>
      cases a
      simp [ownedBalance, Shielded.Owner.balance, Shielded.Owner.physical, delta,
        Envelope.Join.deltaValue, ← d, e]

theorem linked7_of_source {m c v p} (h : Declared7 m c v)
    (src : Shielded.Source c p) (same : p.envelope = v) : Linked7 v p := by
  have reg : ∀ a ∈ p.envelope.deltas, a.item.key.variant = 0 := by
    intro a mem
    rw [same] at mem
    exact (h.registry.1 a mem).2
  refine ⟨same, ?_, ?_, ?_⟩
  · simpa [same] using selection_balance reg src.sapling
  · simpa [same] using selection_balance reg src.orchard
  · simpa [same] using selection_balance reg src.ironwood

theorem map_balance7 {m c v} (h : Declared7 m c v) :
    delta v 0 + delta v 1 + delta v 2 + delta v 3 + delta v 4 + delta v 5 + delta v 6 = 0 := by
  obtain ⟨n, wire, _⟩ := h.wire
  have ord := wire.2.2.2.2.deltas
  have allowed : ∀ x ∈ v.deltas, x.item.key.typeId ≤ 6 :=
    fun x mem => (h.registry.1 x mem).1
  have part := bucket_partition v.deltas allowed
  have look (t : Nat) : delta v t = bucket v.deltas t := by
    have q := lookup_bucket v.deltas ord t 0
    cases e : Envelope.lookupFrom v.deltas t 0 with
    | none => simpa [delta, Envelope.View.join, Envelope.Join.deltaValue, Envelope.lookup, e] using q
    | some a =>
      cases a
      simpa [delta, Envelope.View.join, Envelope.Join.deltaValue, Envelope.lookup, e] using q
  simp only [look]
  exact part.trans h.balance

theorem balance7 {m c v p} (h : Declared7 m c v) (b : Bound7 m c v p) :
    (flows7 p).deltas.total = delta v 1 + delta v 5 + delta v 6 := by
  have bal := map_balance7 h
  have tr := b.transparent.2.2
  obtain ⟨_,s,o,i⟩ := linked7_of_source h b.source b.linked.1
  simp only [flows7, Contributions.deltas, Coordinates.map, Deltas.total, Flow.ofBalance_delta]
  rw [s,o,i]
  omega

theorem ordinary7 {m c v p} (h : Declared7 m c v) (b : Bound7 m c v p)
    (o : isCB7 v = false) :
    (flows7 p).deltas.total = -(-delta v 5 + -delta v 6) := by
  have x := balance7 h b
  have z := h.registry.2.2.2.2 o
  omega

theorem Declared7.removal {m c v} (h : Declared7 m c v) : 0 ≤ -delta v 6 := h.removalRules.1

theorem Declared7.paid {m c v} (h : Declared7 m c v) (o : isCB7 v = false) :
    0 ≤ -delta v 5 := by
  have fee := h.fee
  simp [Fee7, o] at fee
  omega

end Zcash.Experimental.NU8.Fees
