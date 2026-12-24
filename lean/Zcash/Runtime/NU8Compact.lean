module

public import Lean.Data.Json

@[expose] public section

namespace Zcash.Runtime.NU8Compact
open Lean

private theorem literal_sizes :
    ",".utf8ByteSize = 1 ∧ "\"".utf8ByteSize = 1 ∧
    "[".utf8ByteSize = 1 ∧ "]".utf8ByteSize = 1 ∧
    "{".utf8ByteSize = 1 ∧ "}".utf8ByteSize = 1 ∧
    ":".utf8ByteSize = 1 ∧ "null".utf8ByteSize = 4 ∧
    (toString false).utf8ByteSize = 5 ∧ (toString true).utf8ByteSize = 4 := by decide

/-- Strings needing no JSON escaping. Unsupported strings use the original printer. -/
def plain (s : String) : Bool :=
  s.all fun c => 32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

def quote (s : String) : String := "\"" ++ s ++ "\""

def joinAcc {α : Type} (f : α → String) (acc : String) : List α → String
  | [] => acc
  | x :: xs => joinAcc f (acc ++ "," ++ f x) xs

def join {α : Type} (f : α → String) : List α → String
  | [] => ""
  | x :: xs => joinAcc f (f x) xs

def sumWidths {α : Type} (f : α → Option Nat) : List α → Option Nat
  | [] => some 0
  | x :: xs => do
    let n ← f x
    let m ← sumWidths f xs
    some (n + 1 + m)

theorem joinAcc_le {α : Type} (f : α → String) (w : α → Option Nat)
    (h : ∀ x n, w x = some n → (f x).utf8ByteSize ≤ n) :
    ∀ xs n acc, sumWidths w xs = some n →
      (joinAcc f acc xs).utf8ByteSize ≤ acc.utf8ByteSize + n := by
  intro xs
  induction xs with
  | nil => intro n acc hn; simp [sumWidths] at hn; subst n; simp [joinAcc]
  | cons x xs ih =>
    intro n acc hn
    cases hx : w x with
    | none => simp [sumWidths, hx] at hn
    | some a =>
      cases hs : sumWidths w xs with
      | none => simp [sumWidths, hx, hs] at hn
      | some b =>
        simp [sumWidths, hx, hs] at hn
        subst n
        have ha := h x a hx
        have hb := ih b (acc ++ "," ++ f x) hs
        simp only [joinAcc, String.utf8ByteSize_append, literal_sizes.1] at *
        omega

theorem join_le {α : Type} (f : α → String) (w : α → Option Nat)
    (h : ∀ x n, w x = some n → (f x).utf8ByteSize ≤ n) :
    ∀ xs n, sumWidths w xs = some n → (join f xs).utf8ByteSize ≤ n := by
  intro xs n hn
  cases xs with
  | nil => simp [sumWidths] at hn; subst n; simp [join]
  | cons x xs =>
    cases hx : w x with
    | none => simp [sumWidths, hx] at hn
    | some a =>
      cases hs : sumWidths w xs with
      | none => simp [sumWidths, hx, hs] at hn
      | some b =>
        simp [sumWidths, hx, hs] at hn
        subst n
        have ha := h x a hx
        have hb := joinAcc_le f w h xs b (f x) hs
        simp only [join]
        omega

def core : Nat → Json → String
  | 0, _ => ""
  | _+1, .null => "null"
  | _+1, .bool b => toString b
  | _+1, .num n => toString n
  | _+1, .str s => quote s
  | d+1, .arr a => "[" ++ join (core d) a.toList ++ "]"
  | d+1, .obj o => "{" ++ join (fun kv => quote kv.1 ++ ":" ++ core d kv.2) o.toList ++ "}"

def measure : Nat → Json → Option Nat
  | 0, _ => none
  | _+1, .null => some 4
  | _+1, .bool b => some (if b then 4 else 5)
  | _+1, .num n => some (toString n).utf8ByteSize
  | _+1, .str s => if plain s then some (s.utf8ByteSize + 2) else none
  | d+1, .arr a => do
    let n ← sumWidths (measure d) a.toList
    some (n + 2)
  | d+1, .obj o => do
    let n ← sumWidths (fun kv => do
      if !plain kv.1 then none else
      let n ← measure d kv.2
      some (kv.1.utf8ByteSize + 3 + n)) o.toList
    some (n + 2)

theorem core_le : ∀ d j n, measure d j = some n → (core d j).utf8ByteSize ≤ n := by
  intro d
  induction d with
  | zero => intro j n h; simp [measure] at h
  | succ d ih =>
    intro j n h
    cases j with
    | null => simp [measure] at h; subst n; simp [core, literal_sizes]
    | bool b => cases b <;> simp [measure, core, literal_sizes] at * <;> omega
    | num x => simp [measure] at h; subst n; exact Nat.le_refl _
    | str s =>
      simp only [measure] at h
      split at h <;> simp_all [core, quote, String.utf8ByteSize_append, literal_sizes] <;> omega
    | arr a =>
      cases hm : sumWidths (measure d) a.toList with
      | none => simp [measure, hm] at h
      | some m =>
        simp [measure, hm] at h
        subst n
        have hb := join_le (core d) (measure d) (ih) a.toList m hm
        simp [core, String.utf8ByteSize_append, literal_sizes]
        omega
    | obj o =>
      let w := fun kv : String × Json => do
        if !plain kv.1 then none else
        let n ← measure d kv.2
        some (kv.1.utf8ByteSize + 3 + n)
      cases hm : sumWidths w o.toList with
      | none =>
        simp only [measure] at h
        change (do let n ← sumWidths w o.toList; some (n + 2)) = some n at h
        simp [hm] at h
      | some m =>
        have hw : ∀ kv n, w kv = some n → (quote kv.1 ++ ":" ++ core d kv.2).utf8ByteSize ≤ n := by
          intro kv n hk
          simp only [w] at hk
          split at hk
          · simp at hk
          · cases hv : measure d kv.2 with
            | none => simp [hv] at hk
            | some v =>
              simp [hv] at hk
              subst n
              have hchild := ih kv.2 v hv
              simp [quote, String.utf8ByteSize_append, literal_sizes]
              omega
        have hb := join_le _ w hw o.toList m hm
        simp only [measure] at h
        change (do let n ← sumWidths w o.toList; some (n + 2)) = some n at h
        simp [hm] at h
        subst n
        simp [core, String.utf8ByteSize_append, literal_sizes]
        omega

/-- Nesting bound; container width is not used as recursion fuel. -/
def depthLimit : Nat := 128

def width (j : Json) : Option Nat := measure depthLimit j

theorem width_null : width .null = some 4 := rfl

theorem width_plain_string (s : String) (h : plain s = true) :
    width (.str s) = some (s.utf8ByteSize + 2) := by
  simp [width, depthLimit, measure, h]

theorem width_number (n : JsonNumber) :
    width (.num n) = some (toString n).utf8ByteSize := rfl

/-- The runtime only needs to recognize the supported sublanguage. Do not
put one recursive call per sibling on its stack, or format numbers twice. -/
def supported : Nat → Json → Bool
  | 0, _ => false
  | _+1, .str s => plain s
  | d+1, .arr a => a.all (supported d)
  | d+1, .obj o => o.toList.all fun kv => plain kv.1 && supported d kv.2
  | _+1, _ => true

private theorem each_width {α : Type} {w : α → Option Nat} {xs n}
    (h : sumWidths w xs = some n) : ∀ x ∈ xs, ∃ k, w x = some k := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases a : w x <;> cases b : sumWidths w xs <;> simp [sumWidths,a,b] at h
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,a⟩
    · exact ih b _ m

theorem measure_supported {d j n} (h : measure d j = some n) : supported d j = true := by
  induction d generalizing j n with
  | zero => cases h
  | succ d ih =>
    cases j with
    | str s => simp only [measure] at h; split at h <;> simp_all [supported]
    | arr a =>
      simp only [measure,bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,h,_⟩ := h
      simp only [supported,Array.all_eq_true]
      intro x mem
      obtain ⟨_,hx⟩ := each_width h a[x] (by simp)
      exact ih hx
    | obj o =>
      simp only [measure,bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,h,_⟩ := h
      simp only [supported,List.all_eq_true,Bool.and_eq_true]
      intro x mem
      obtain ⟨_,hx⟩ := each_width h x mem
      by_cases good : plain x.1 = true
      · simp only [good,Bool.not_true, Bool.false_eq_true,↓reduceIte,Option.bind_eq_some_iff] at hx
        obtain ⟨_,child,_⟩ := hx
        exact ⟨good,ih child⟩
      · simp [good] at hx
    | _ => rfl

def render (j : Json) : String :=
  if supported depthLimit j then core depthLimit j else j.compress

theorem render_le {j : Json} {n : Nat} (h : width j = some n) :
    (render j).utf8ByteSize ≤ n := by
  simp only [render, measure_supported h, ↓reduceIte]
  exact core_le depthLimit j n h

end Zcash.Runtime.NU8Compact
