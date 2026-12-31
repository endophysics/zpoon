module

public import Zcash.Pools.Sapling.Circuit.Artifact
public import Zcash.Encoding.Fields.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Artifact.Wire

open R1CS
open Zcash.Encoding.Fields (Cursor LESpec readLE readLE_iff)

/-- Independent cursor-local grammar: each recursive step consumes one entry
    and preserves its order and multiplicity. -/
inductive Entries (R : Cursor → α → Cursor → Prop) : Nat → Cursor → List α → Cursor → Prop where
  | nil (s : Cursor) : Entries R 0 s [] s
  | cons {count s x m xs t} : R s x m → Entries R count m xs t →
      Entries R (count + 1) s (x :: xs) t

def ReadSpec (read : Read α) (R : Cursor → α → Cursor → Prop) : Prop :=
  ∀ s x t, read s = .ok (x, t) ↔ R s x t

namespace ReadSpec

theorem word_exact (width : Nat) : ReadSpec (word width) (LESpec width) := by
  intro s x t
  rw [← readLE_iff]
  cases h : readLE width s <;> simp [word, Except.mapError, h]

theorem manyList_exact {read : Read α} {R : Cursor → α → Cursor → Prop}
    (hr : ReadSpec read R) (n : Nat) (s : Cursor) (acc out : List α) (t : Cursor) :
    manyList read n s acc = .ok (out, t) ↔
      ∃ entries, Entries R n s entries t ∧ out = acc.reverse ++ entries := by
  induction n generalizing s acc out with
  | zero =>
    constructor
    · intro h
      simp [manyList] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], .nil s, by simp⟩
    · rintro ⟨_, h, rfl⟩
      cases h
      simp [manyList]
  | succ n ih =>
    cases hread : read s with
    | error e =>
      simp only [manyList, hread, reduceCtorEq, false_iff, not_exists]
      intro entries h
      obtain ⟨hstep, _⟩ := h
      cases hstep with
      | cons hx _ =>
        have := (hr _ _ _).mpr hx
        rw [hread] at this
        contradiction
    | ok p =>
      obtain ⟨x, m⟩ := p
      rw [manyList, hread, ih]
      constructor
      · rintro ⟨xs, hxs, rfl⟩
        exact ⟨x :: xs, .cons ((hr _ _ _).mp hread) hxs, by simp⟩
      · rintro ⟨_ , h, rfl⟩
        cases h with
        | @cons _ _ y z ys _ hy hys =>
          have he : (x, m) = (y, z) := Except.ok.inj (hread.symm.trans ((hr _ _ _).mpr hy))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact ⟨ys, hys, by simp⟩

end ReadSpec

/-- A canonical field coefficient has its full 32-byte value, not just a
    residue class of an unchecked word. -/
def FieldSpec (s : Cursor) (x : Fr) (t : Cursor) : Prop :=
  LESpec 32 s (Statement.Jubjub.ofField x).val t

def TermSpec (s : Cursor) (x : Term) (t : Cursor) : Prop :=
  ∃ a b, (match x.var with
    | .primary i => LESpec 1 s 0 a ∧ LESpec 4 a i b
    | .aux i => LESpec 1 s 1 a ∧ LESpec 4 a i b) ∧ FieldSpec b x.coeff t

def LCSpec (s : Cursor) (x : LC) (t : Cursor) : Prop :=
  ∃ next, LESpec 4 s x.length next ∧ x.length * 37 ≤ next.remaining ∧
    Entries TermSpec x.length next x t

def RowSpec (s : Cursor) (x : Constraint) (t : Cursor) : Prop :=
  ∃ a b, LCSpec s x.a a ∧ LCSpec a x.b b ∧ LCSpec b x.c t

theorem field_exact : ReadSpec field FieldSpec := by
  intro s x t
  constructor
  · intro h
    unfold field at h
    cases hw : word 32 s with
    | error e => simp [hw, Bind.bind, Except.bind] at h
    | ok result =>
      rcases result with ⟨n, m⟩
      simp only [hw, Bind.bind, Except.bind] at h
      split at h
      · rename_i hn
        simp [Pure.pure, Except.pure] at h
        rcases h with ⟨rfl, rfl⟩
        simpa [FieldSpec] using (ReadSpec.word_exact 32 s n m).mp hw
      · contradiction
  · intro h
    unfold FieldSpec at h
    have hw := (ReadSpec.word_exact 32 _ _ _).mpr h
    simp [field, hw, Bind.bind, Except.bind, (Statement.Jubjub.ofField x).isLt,
      Pure.pure, Except.pure]

theorem term_sound (s : Cursor) (x : Term) (t : Cursor)
    (h : term s = .ok (x, t)) : TermSpec s x t := by
  unfold term at h
  cases ht : word 1 s with
  | error e => simp [ht, Bind.bind, Except.bind] at h
  | ok pair =>
    obtain ⟨tag, a⟩ := pair
    cases hi : word 4 a with
    | error e => simp [ht, hi, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨i, b⟩ := pair
      cases hf : field b with
      | error e =>
        cases tag with
        | zero => simp [ht, hi, hf, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        | succ tag => cases tag <;>
          simp [ht, hi, hf, Bind.bind, Except.bind, Pure.pure, Except.pure,
            throw] at h
      | ok pair =>
        obtain ⟨c, next⟩ := pair
        have hs := (field_exact _ _ _).mp hf
        have hindex := (ReadSpec.word_exact 4 _ _ _).mp hi
        cases tag with
        | zero =>
          simp [ht, hi, hf, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨a, b, ⟨(ReadSpec.word_exact 1 _ _ _).mp ht, hindex⟩, hs⟩
        | succ tag =>
          cases tag with
          | zero =>
            simp [ht, hi, hf, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨a, b, ⟨(ReadSpec.word_exact 1 _ _ _).mp ht, hindex⟩, hs⟩
          | succ tag =>
            simp [ht, hi, Bind.bind, Except.bind, throw] at h

theorem term_exact : ReadSpec term TermSpec := by
  intro s x t
  refine ⟨term_sound _ _ _, ?_⟩
  rcases x with ⟨v, c⟩
  cases v with
  | primary i =>
    rintro ⟨a, b, ⟨ht, hi⟩, hc⟩
    simp [term, (ReadSpec.word_exact 1 _ _ _).mpr ht, (ReadSpec.word_exact 4 _ _ _).mpr hi,
      (field_exact _ _ _).mpr hc, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | aux i =>
    rintro ⟨a, b, ⟨ht, hi⟩, hc⟩
    simp [term, (ReadSpec.word_exact 1 _ _ _).mpr ht, (ReadSpec.word_exact 4 _ _ _).mpr hi,
      (field_exact _ _ _).mpr hc, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Entries.length_eq {R : Cursor → α → Cursor → Prop} {n s entries t}
    (h : Entries R n s entries t) : entries.length = n := by
  induction h <;> simp_all

theorem lc_sound (s : Cursor) (x : LC) (t : Cursor) (h : lc s = .ok (x, t)) : LCSpec s x t := by
  cases hw : word 4 s with
  | error e => simp [lc, hw, Bind.bind, Except.bind] at h
  | ok pair =>
    obtain ⟨n, m⟩ := pair
    simp only [lc, hw, Bind.bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i hsize
      obtain ⟨entries, he, rfl⟩ := (ReadSpec.manyList_exact term_exact n m [] x t).mp h
      have hn : x.length = n := he.length_eq
      exact ⟨m, hn.symm ▸ (ReadSpec.word_exact 4 _ _ _).mp hw,
        hn.symm ▸ Nat.le_of_not_gt hsize, hn.symm ▸ he⟩

theorem lc_exact : ReadSpec lc LCSpec := by
  intro s x t
  refine ⟨lc_sound _ _ _, ?_⟩
  rintro ⟨next, hs, hsize, he⟩
  have hw := (ReadSpec.word_exact 4 _ _ _).mpr hs
  have hm := (ReadSpec.manyList_exact term_exact x.length next [] x t).mpr ⟨x, he, by simp⟩
  simp [lc, hw, Bind.bind, Except.bind, Nat.not_lt_of_ge hsize, hm]

theorem row_sound (s : Cursor) (x : Constraint) (t : Cursor) (h : row s = .ok (x, t)) :
    RowSpec s x t := by
  unfold row at h
  cases ha : lc s with
  | error e => simp [ha, Bind.bind, Except.bind] at h
  | ok pair =>
    obtain ⟨a, ca⟩ := pair
    cases hb : lc ca with
    | error e => simp [ha, hb, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨b, cb⟩ := pair
      cases hc : lc cb with
      | error e => simp [ha, hb, hc, Bind.bind, Except.bind] at h
      | ok pair =>
        obtain ⟨c, cc⟩ := pair
        simp [ha, hb, hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨ca, cb, lc_sound _ _ _ ha, lc_sound _ _ _ hb, lc_sound _ _ _ hc⟩

theorem row_exact : ReadSpec row RowSpec := by
  intro s x t
  refine ⟨row_sound _ _ _, ?_⟩
  rintro ⟨a, b, ha, hb, hc⟩
  simp [row, (lc_exact _ _ _).mpr ha, (lc_exact _ _ _).mpr hb, (lc_exact _ _ _).mpr hc,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Conversion at the header boundary checks both the exact marker bytes and
    the requested circuit kind. -/
theorem header_exact (magic : String) (expected : Nat) (s t : Cursor) :
    header magic expected s = .ok ((), t) ↔
      ∃ mid, LESpec 8 s (magic.toUTF8.data.foldr (fun b acc => b.toNat + 256 * acc) 0) mid ∧
        LESpec 1 mid expected t := by
  let marker := magic.toUTF8.data.foldr (fun b acc => b.toNat + 256 * acc) 0
  have he (m : Cursor) :
      (LESpec 8 s marker m ∧ LESpec 1 m expected t) ↔
      (word 8 s = .ok (marker, m) ∧ word 1 m = .ok (expected, t)) :=
    and_congr (ReadSpec.word_exact 8 s marker m).symm (ReadSpec.word_exact 1 m expected t).symm
  change _ ↔ ∃ mid, LESpec 8 s marker mid ∧ LESpec 1 mid expected t
  simp_rw [he]
  cases h : word 8 s with
  | error e => simp [header, h, Bind.bind, Except.bind]
  | ok pair =>
    rcases pair with ⟨value, mid⟩
    have hh : header magic expected s =
        (if value != marker then Except.error Error.magic else do
          let (tag, next) ← word 1 mid
          if tag = expected then pure ((), next) else throw (.kind tag)) := by
      unfold header
      rw [h]
      rfl
    rw [hh]
    by_cases hm : value = marker
    · subst value
      cases hk : word 1 mid with
      | error e => simp [hk, Bind.bind, Except.bind]
      | ok pair =>
        obtain ⟨tag, next⟩ := pair
        by_cases ht : tag = expected <;>
          simp [hk, ht, Bind.bind, Except.bind, Pure.pure, Except.pure, throwThe, throw]
    · simp [hm]

/-- A bounded view of the entire system file in exact recorder order. In
    particular, all bytes following the row count belong to exactly the stated
    number of row triples, without trailing or skipped data. -/
def SystemEncoding (expected : Nat) (bytes : ByteArray) (system : System) : Prop :=
  ∃ c₁ c₂ c₃ c₄ c₅ last,
    LESpec 8 ⟨bytes, 0, bytes.size⟩ 0x313053433152505a c₁ ∧
    LESpec 1 c₁ expected c₂ ∧ LESpec 4 c₂ system.primaryCount c₃ ∧
    LESpec 4 c₃ system.auxCount c₄ ∧ LESpec 4 c₄ system.rows.length c₅ ∧
    system.rows.length * 12 ≤ c₅.remaining ∧
    Entries RowSpec system.rows.length c₅ system.rows last ∧ last.position = bytes.size

theorem systemFor_exact (expected : Nat) (bytes : ByteArray) (system : System) :
    systemFor expected bytes = .ok system ↔ SystemEncoding expected bytes system := by
  generalize hs : (⟨bytes, 0, bytes.size⟩ : Cursor) = start
  have hmagic (c₂ : Cursor) :
      header "ZPR1CS01" expected start = .ok ((), c₂) ↔
        ∃ mid, LESpec 8 start 0x313053433152505a mid ∧ LESpec 1 mid expected c₂ := by
    exact header_exact _ _ _ _
  constructor
  · intro h
    unfold systemFor at h
    rw [hs] at h
    cases hh : header "ZPR1CS01" expected start with
    | error e => simp [hh, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨⟨⟩, c₂⟩ := pair
      obtain ⟨c₁, hm, hk⟩ := (hmagic c₂).mp hh
      cases hp : word 4 c₂ with
      | error e => simp [hh, hp, Bind.bind, Except.bind] at h
      | ok pair =>
        obtain ⟨p, c₃⟩ := pair
        cases hn : word 4 c₃ with
        | error e => simp [hh, hp, hn, Bind.bind, Except.bind] at h
        | ok pair =>
          obtain ⟨n, c₄⟩ := pair
          cases hr : word 4 c₄ with
          | error e => simp [hh, hp, hn, hr, Bind.bind, Except.bind] at h
          | ok pair =>
            obtain ⟨r, c₅⟩ := pair
            simp only [hh, hp, hn, hr, Bind.bind, Except.bind] at h
            split at h
            · contradiction
            · rename_i hsize
              cases hl : manyList row r c₅ [] with
              | error e => simp [hl] at h
              | ok pair =>
                obtain ⟨rows, last⟩ := pair
                simp only [hl] at h
                split at h
                · contradiction
                · rename_i hend
                  have hend' : last.position = bytes.size := by simpa using hend
                  have hsystem : system = ⟨p, n, rows⟩ := (Except.ok.inj h).symm
                  subst system
                  obtain ⟨entries, he, Eq⟩ :=
                    (ReadSpec.manyList_exact row_exact r c₅ [] rows last).mp hl
                  have hrs : rows = entries := by simpa using Eq
                  subst entries
                  refine ⟨c₁, c₂, c₃, c₄, c₅, last, hs.symm ▸ hm, hk,
                    (ReadSpec.word_exact _ _ _ _).mp hp, (ReadSpec.word_exact _ _ _ _).mp hn,
                    ?_, ?_, ?_, hend'⟩
                  · rw [he.length_eq]
                    exact (ReadSpec.word_exact _ _ _ _).mp hr
                  · rw [he.length_eq]
                    exact Nat.le_of_not_gt hsize
                  · exact he.length_eq.symm ▸ he
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, last, hm, hk, hp, hn, hr, hsize, he, hend⟩
    have hh := (hmagic c₂).mpr ⟨c₁, hs ▸ hm, hk⟩
    have hl := (ReadSpec.manyList_exact row_exact system.rows.length c₅ [] system.rows last).mpr
      ⟨system.rows, he, by simp⟩
    simp [systemFor, hs, hh, (ReadSpec.word_exact _ _ _ _).mpr hp,
      (ReadSpec.word_exact _ _ _ _).mpr hn, (ReadSpec.word_exact _ _ _ _).mpr hr,
      Nat.not_lt_of_ge hsize, hl, hend, Bind.bind, Except.bind, Pure.pure, Except.pure]

def SystemSpec (kind : SaplingCircuitKind) (bytes : ByteArray) (system : System) : Prop :=
  SystemEncoding (kindByte kind) bytes system

theorem decodeSystem_exact (kind : SaplingCircuitKind) (bytes : ByteArray) (system : System) :
    decodeSystem kind bytes = .ok system ↔ SystemSpec kind bytes system :=
  systemFor_exact (kindByte kind) bytes system

end Zcash.Pools.Sapling.Circuit.Artifact.Wire
