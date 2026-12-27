module

public import Zcash.Pools.Sapling.Statement.JubjubOrder
public import Zcash.Primitives.Blake2s256.Model
public import Zcash.Primitives.Blake2s256.Exec
import Zcash.Primitives.Blake2s256.Proofs

@[expose] public section

namespace Zcash.Primitives.Jubjub.GroupHash

open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Statement.Jubjub (group clear)

abbrev Domain := Blake2s256.Personalization
abbrev Beacon := { bytes : ByteArray // bytes.size = 64 }
abbrev Counter := Fin 256

/-- `beacon`: the 64 ASCII octets, not the 32 decoded hex octets. -/
def beacon : Beacon := ⟨
  "096b36a5804bfacef1691e173c366a47ff5ba84a44f26ddd7e8d9f79d5b42df0".toUTF8, by decide +kernel⟩

/-- The nonwrapping BLAKE2s byte-count domain, independent of decoding. -/
def Fits (m : ByteArray) : Prop := 64 + m.size < 2^64

/-- All candidates have room for the same single appended octet. -/
def SearchFits (m : ByteArray) : Prop := 64 + m.size + 1 < 2^64

instance (m : ByteArray) : Decidable (Fits m) := inferInstanceAs (Decidable (_ < _))
instance (m : ByteArray) : Decidable (SearchFits m) := inferInstanceAs (Decidable (_ < _))

def frame (urs : Beacon) (m : ByteArray) : ByteArray := urs.val ++ m

def appendCounter (m : ByteArray) (i : Counter) : ByteArray := m.push (UInt8.ofNat i.val)

theorem frame_octets (urs : Beacon) (m : ByteArray) :
    (frame urs m).data.toList = urs.val.data.toList ++ m.data.toList :=
  ByteArray.toList_data_append

theorem counter_octets (m : ByteArray) (i : Counter) :
    (appendCounter m i).data.toList = m.data.toList ++ [UInt8.ofNat i.val] := by
  simp [appendCounter, ByteArray.data_push]

theorem counter_value (i : Counter) : (UInt8.ofNat i.val).toNat = i.val :=
  UInt8.toNat_ofNat_of_lt' i.isLt

theorem fits_iff (urs : Beacon) (m : ByteArray) : Fits m ↔ (frame urs m).size < 2^64 := by
  simp [Fits, frame, ByteArray.size_append, urs.property]

theorem searchFits_iff (m : ByteArray) (i : Counter) : SearchFits m ↔ Fits (appendCounter m i) := by
  simp [SearchFits, Fits, appendCounter, ByteArray.size_push, Nat.add_assoc]

/-- The independent meaning of the digest stage: a canonical *full* group
point has these exact octets, and its cofactor multiple is the nonzero result. -/
def ClearsTo (digest : Blake2s256.Digest) (out : Point) : Prop :=
  ∃ p : Jubjub.Represented, Jubjub.encode p = digest.val ∧
    group.scale 8 p.val = out ∧ out ≠ group.identity

/-- Exposed separately for a component check, without claiming a digest's
preimage. This uses precisely the same decode/clear path as GroupHash. -/
def fromDigest (digest : Blake2s256.Digest) : Option Point := do
  let p ← Jubjub.decode digest.val
  let q := (clear p).val
  if q = group.identity then none else some q

theorem fromDigest_iff {digest : Blake2s256.Digest} {out : Point} :
    fromDigest digest = some out ↔ ClearsTo digest out := by
  constructor
  · intro h
    unfold fromDigest at h
    cases hd : Jubjub.decode digest.val with
    | none => simp [hd, bind, Option.bind] at h
    | some p =>
      simp only [hd, bind, Option.bind] at h
      split at h
      · contradiction
      · rename_i hn
        cases Option.some.inj h
        exact ⟨p, Jubjub.decode_readback hd, rfl, hn⟩
  · rintro ⟨p, hp, rfl, hn⟩
    have hd := Jubjub.decode_exact.mpr hp
    simp only [fromDigest, hd, bind, Option.bind, show (clear p).val = group.scale 8 p.val from rfl, ite_eq_right hn]

theorem fromDigest_refused {digest : Blake2s256.Digest} :
    fromDigest digest = none ↔
      Jubjub.decode digest.val = none ∨
      ∃ p : Jubjub.Represented, Jubjub.encode p = digest.val ∧ group.scale 8 p.val = group.identity := by
  cases h : Jubjub.decode digest.val with
  | none => simp [fromDigest, h, bind, Option.bind]
  | some p =>
    simp only [fromDigest, h, bind, Option.bind, false_or, reduceCtorEq]
    constructor
    · intro he
      by_cases hz : (clear p).val = group.identity
      · exact ⟨p, Jubjub.decode_readback h, hz⟩
      · simp [hz] at he
    · rintro ⟨q, hq, hz⟩
      have eq := Option.some.inj (h.symm.trans (Jubjub.decode_exact.mpr hq))
      subst q
      exact ite_eq_left hz

/-- `concretegrouphashjubjub`. There is no subgroup admission test on the
initially decoded point and no digest-to-field reduction. -/
def Derives (urs : Beacon) (d : Domain) (m : ByteArray) (out : Point) : Prop :=
  Fits m ∧ ClearsTo (Blake2s256.Model.hash d (frame urs m)) out

@[no_expose]
def groupHashWith (urs : Beacon) (d : Domain) (m : ByteArray) : Option Point :=
  if Fits m then fromDigest (Blake2s256.hash d (frame urs m)) else none

def groupHash : Domain → ByteArray → Option Point := groupHashWith beacon

theorem groupHashWith_iff {urs : Beacon} {d : Domain} {m : ByteArray} {p : Point} :
    groupHashWith urs d m = some p ↔ Derives urs d m p := by
  by_cases h : Fits m <;> simp [groupHashWith, Derives, h, Blake2s256.hash_eq_model, fromDigest_iff]

theorem groupHash_iff {d : Domain} {m : ByteArray} {p : Point} :
    groupHash d m = some p ↔ Derives beacon d m p := groupHashWith_iff

theorem groupHashWith_refused {urs : Beacon} {d : Domain} {m : ByteArray} :
    groupHashWith urs d m = none ↔ ¬ Fits m ∨
      let digest := (Blake2s256.Model.hash d (frame urs m)).val
      Jubjub.decode digest = none ∨
        ∃ p : Jubjub.Represented, Jubjub.encode p = digest ∧ group.scale 8 p.val = group.identity := by
  by_cases h : Fits m <;> simp [groupHashWith, h, Blake2s256.hash_eq_model, fromDigest_refused]

theorem groupHash_refused {d : Domain} {m : ByteArray} :
    groupHash d m = none ↔ ¬ Fits m ∨
      let digest := (Blake2s256.Model.hash d (frame beacon m)).val
      Jubjub.decode digest = none ∨
        ∃ p : Jubjub.Represented, Jubjub.encode p = digest ∧ group.scale 8 p.val = group.identity :=
  groupHashWith_refused

theorem Derives.subgroup {urs : Beacon} {d : Domain} {m : ByteArray} {p : Point}
    (h : Derives urs d m p) : group.InSubgroup p := by
  obtain ⟨_, q, _, rfl, _⟩ := h
  exact (clear q).property

theorem groupHash_subgroup {d : Domain} {m : ByteArray} {p : Point} (h : groupHash d m = some p) :
    group.InSubgroup p := (groupHash_iff.mp h).subgroup

theorem groupHash_nonzero {d : Domain} {m : ByteArray} {p : Point} (h : groupHash d m = some p) :
    p ≠ group.identity := by
  obtain ⟨_, _, _, _, hn⟩ := groupHash_iff.mp h
  exact hn

private def scan (f : Counter → Option α) (start : Nat) : (remaining : Nat) →
    start + remaining ≤ 256 → Option (Counter × α)
  | 0, _ => none
  | n+1, bound =>
    let i : Counter := ⟨start, by omega⟩
    match f i with
    | some x => some (i, x)
    | none => scan f (start + 1) n (by omega)

/-- Short circuit over exactly the one-byte counter domain. The recursive
implementation decreases the number of untested counters, starting at 256. -/
@[no_expose]
def first (f : Counter → Option α) : Option (Counter × α) := scan f 0 256 (by decide)

private theorem scan_iff {f : Counter → Option α} {i : Counter} {a : α}
    (start n : Nat) (bound : start + n ≤ 256) :
    scan f start n bound = some (i, a) ↔ start ≤ i.val ∧ i.val < start+n ∧
      f i = some a ∧ ∀ j : Counter, start ≤ j.val → j.val < i.val → f j = none := by
  induction n generalizing start with
  | zero =>
    simp only [scan, reduceCtorEq, false_iff, Nat.add_zero]
    exact fun h => (Nat.not_lt_of_ge h.1) h.2.1
  | succ n ih =>
    let k : Counter := ⟨start, by omega⟩
    cases hf : f k with
    | none =>
      change (match f k with | some x => some (k, x) | none => scan f (start+1) n (by omega)) = _ ↔ _
      rw [hf, ih]
      constructor
      · rintro ⟨lo, hi, hit, misses⟩
        refine ⟨by omega, by omega, hit, fun j jl jh => ?_⟩
        by_cases eq : j.val = start
        · rw [show j = k from Fin.ext eq]; exact hf
        · exact misses j (by omega) jh
      · rintro ⟨lo, hi, hit, misses⟩
        have ne : i.val ≠ start := by
          intro eq
          exact Option.some_ne_none a (((Fin.ext eq : i = k) ▸ hit).symm.trans hf)
        exact ⟨by omega, by omega, hit, fun j jl jh => misses j (by omega) jh⟩
    | some x =>
      change (match f k with | some x => some (k, x) | none => scan f (start+1) n (by omega)) = _ ↔ _
      rw [hf]
      constructor
      · intro same
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
        exact ⟨Nat.le_refl _, by change start < _; omega, hf, fun j jl jh => by change j.val < start at jh; omega⟩
      · rintro ⟨lo, hi, hit, misses⟩
        have notEarlier : ¬ start < i.val := fun lt =>
          Option.some_ne_none x (hf.symm.trans (misses k (Nat.le_refl _) lt))
        have eq : k = i := Fin.ext (by change start = i.val; omega)
        have hx := Option.some.inj (hf.symm.trans ((congrArg f eq).trans hit))
        exact congrArg some (Prod.ext eq hx)

theorem first_iff {f : Counter → Option α} {i : Counter} {a : α} :
    first f = some (i, a) ↔ f i = some a ∧ ∀ j : Counter, j.val < i.val → f j = none := by
  simp [first, scan_iff, i.isLt]

theorem first_none_iff {f : Counter → Option α} : first f = none ↔ ∀ i, f i = none := by
  constructor
  · intro exhausted
    -- If a candidate exists, take its least index within the finite byte domain.
    by_contra! h
    obtain ⟨i, hi⟩ := h
    let valid := fun n => ∃ j : Counter, j.val = n ∧ (f j).isSome = true
    have ex : ∃ n, valid n := ⟨i.val, i, rfl, by cases h : f i <;> simp_all⟩
    obtain ⟨j, hj, hs⟩ := Nat.find_spec ex
    cases hit : f j with
    | none => simp [hit] at hs
    | some a =>
      have firstHit := first_iff.mpr ⟨hit, fun k lt => by
        cases hk : f k with
        | none => rfl
        | some a => exact (Nat.find_min ex (hj ▸ lt) ⟨k, rfl, by simp [hk]⟩).elim⟩
      rw [exhausted] at firstHit
      contradiction
  · intro misses
    cases h : first f with
    | none => rfl
    | some result =>
      obtain ⟨i, a⟩ := result
      exact (Option.some_ne_none a ((first_iff.mp h).1.symm.trans (misses i))).elim

/-- Form the shared prefix once. Length refusal is separate from exhausting
all candidates: on `SearchFits` the only `none` is genuine exhaustion. -/
@[no_expose]
def findGroupHashAudited (d : Domain) (m : ByteArray) : Option (Counter × Point) :=
  if SearchFits m then
    let framed := frame beacon m
    first fun i => fromDigest (Blake2s256.hash d (appendCounter framed i))
  else none

def findGroupHash (d : Domain) (m : ByteArray) : Option Point :=
  (findGroupHashAudited d m).map Prod.snd

private theorem frame_counter (urs : Beacon) (m : ByteArray) (i : Counter) :
    appendCounter (frame urs m) i = frame urs (appendCounter m i) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [counter_octets, frame_octets, frame_octets, counter_octets, List.append_assoc]

theorem findGroupHashAudited_eq_first {d : Domain} {m : ByteArray} (h : SearchFits m) :
    findGroupHashAudited d m = first fun i => groupHash d (appendCounter m i) := by
  simp only [findGroupHashAudited, groupHash, groupHashWith, ← searchFits_iff m, ite_eq_left h, frame_counter]

/-- The source relation does not mention a loop or any operational budget. -/
def Selected (d : Domain) (m : ByteArray) (i : Counter) (p : Point) : Prop :=
  Derives beacon d (appendCounter m i) p ∧
    ∀ j : Counter, j.val < i.val → ∀ q, ¬ Derives beacon d (appendCounter m j) q

theorem findGroupHashAudited_iff {d : Domain} {m : ByteArray} {i : Counter} {p : Point} :
    findGroupHashAudited d m = some (i, p) ↔ Selected d m i p := by
  by_cases h : SearchFits m
  · rw [findGroupHashAudited_eq_first h, first_iff, Selected, ← groupHash_iff]
    constructor
    · rintro ⟨hit, misses⟩
      exact ⟨hit, fun j lt q e => Option.some_ne_none q ((groupHash_iff.mpr e).symm.trans (misses j lt))⟩
    · rintro ⟨hit, misses⟩
      refine ⟨hit, fun j lt => ?_⟩
      cases found : groupHash d (appendCounter m j) with
      | none => rfl
      | some q => exact (misses j lt q (groupHash_iff.mp found)).elim
  · simp only [findGroupHashAudited, ite_eq_right h, reduceCtorEq, false_iff]
    exact fun sel => h ((searchFits_iff m i).mpr sel.1.1)

theorem findGroupHash_iff {d : Domain} {m : ByteArray} {p : Point} :
    findGroupHash d m = some p ↔ ∃ i, Selected d m i p := by
  simp [findGroupHash, ← findGroupHashAudited_iff, Option.map_eq_some_iff]

theorem findGroupHash_exhausted {d : Domain} {m : ByteArray} (h : SearchFits m) :
    findGroupHash d m = none ↔ ∀ i : Counter, groupHash d (appendCounter m i) = none := by
  rw [findGroupHash, Option.map_eq_none_iff, findGroupHashAudited_eq_first h, first_none_iff]

theorem findGroupHash_refused {d : Domain} {m : ByteArray} :
    findGroupHash d m = none ↔ ¬ SearchFits m ∨
      ∀ i : Counter, groupHash d (appendCounter m i) = none := by
  by_cases h : SearchFits m
  · simpa only [h, not_true_eq_false, false_or] using findGroupHash_exhausted (d := d) h
  · simp [findGroupHash, findGroupHashAudited, h]

theorem findGroupHash_subgroup {d : Domain} {m : ByteArray} {p : Point}
    (h : findGroupHash d m = some p) : group.InSubgroup p :=
  (findGroupHash_iff.mp h).choose_spec.1.subgroup

theorem findGroupHash_nonzero {d : Domain} {m : ByteArray} {p : Point}
    (h : findGroupHash d m = some p) : p ≠ group.identity :=
  groupHash_nonzero (groupHash_iff.mpr (findGroupHash_iff.mp h).choose_spec.1)

theorem findGroupHash_complete {d : Domain} {m : ByteArray} {i : Counter} {p : Point}
    (h : Derives beacon d (appendCounter m i) p) :
    ∃ j : Counter, j.val ≤ i.val ∧ ∃ q, Selected d m j q := by
  cases found : findGroupHashAudited d m with
  | none =>
    have fits := (searchFits_iff m i).mpr h.1
    have empty : findGroupHash d m = none := by simp [findGroupHash, found]
    exact (Option.some_ne_none p ((groupHash_iff.mpr h).symm.trans ((findGroupHash_exhausted fits).mp empty i))).elim
  | some e =>
    have selected := findGroupHashAudited_iff.mp found
    exact ⟨e.1, by
      by_contra! lt
      exact selected.2 i lt p h, e.2, selected⟩

end Zcash.Primitives.Jubjub.GroupHash
