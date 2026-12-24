module

public import Zcash.Runtime.NU8Compact

@[expose] public section

namespace Zcash.Runtime.NU8Framing
open Lean NU8Compact

/-- Source schema walk. No rendering of containers, strings, or whole jobs.
The selector charges each occurrence, including repeated source echoes. -/
def select (lf : Nat) : List Json → Option Nat
  | [] => some 0
  | j :: js => do
    let n ← width j
    let tail ← select lf js
    return n + lf + tail

def Fits (lf capacity : Nat) (js : List Json) : Prop :=
  ∃ n, select lf js = some n ∧ n ≤ capacity

def debit (capacity used bytes : Nat) : Option Nat :=
  if used + bytes > capacity then none else some (used + bytes)

/-- Single step shared by the old, V7 legacy and PQ observation collectors.
The policy is the byte size of the compact JSON **without** the line break. -/
def retain (capacity used : Nat) (j : Json) : Option Nat :=
  debit capacity used (render j).utf8ByteSize

def retained (capacity : Nat) : Nat → List Json → Option Nat
  | used, [] => some used
  | used, j :: js => (retain capacity used j).bind fun next => retained capacity next js

def line (j : Json) := render j ++ "\n"

inductive Batch where
  | ready (input : String)
  | refused (constructed : Nat)

/-- The actual, left-to-right mixed provider encoder. On failure the current
line has already been rendered; no later job is rendered or submitted. -/
def pack (capacity : Nat) : Nat → List String → List Json → Batch
  | _, acc, [] => .ready (String.join acc.reverse)
  | used, acc, j :: js =>
    let next := line j
    match debit capacity used next.utf8ByteSize with
    | none => .refused (used + next.utf8ByteSize)
    | some size => pack capacity size (next :: acc) js

def bytes (lf : Nat) (js : List Json) : Nat :=
  (js.map (fun j => (render j).utf8ByteSize + lf)).sum

theorem selected {lf js n} (picked : select lf js = some n) : bytes lf js ≤ n := by
  induction js generalizing n with
  | nil => simp [bytes]
  | cons j js ih =>
    cases a : width j with
    | none => simp [select,a] at picked
    | some head =>
      cases b : select lf js with
      | none => simp [select,a,b] at picked
      | some tail =>
        simp [select,a,b] at picked
        subst n
        exact Nat.add_le_add (Nat.add_le_add_right (render_le a) _) (ih b)

theorem Fits.bound {lf cap js} (h : Fits lf cap js) : bytes lf js ≤ cap := by
  obtain ⟨_,s,b⟩ := h
  exact Nat.le_trans (selected s) b

theorem retained_eq (cap used : Nat) (js : List Json) (fit : used + bytes 0 js ≤ cap) :
    retained cap used js = some (used + bytes 0 js) := by
  induction js generalizing used with
  | nil => simp [retained,bytes]
  | cons j js ih =>
    have step : bytes 0 (j::js) = (render j).utf8ByteSize + bytes 0 js := by simp [bytes]
    rw [step, ← Nat.add_assoc] at fit ⊢
    have first : used + (render j).utf8ByteSize ≤ cap := by omega
    simp only [retained,retain,debit,Nat.not_lt_of_ge first, ↓reduceIte,Option.bind_some]
    exact ih _ fit

/-- Every reached prefix can be retained using the independently selected
whole-source budget. Includes an empty prefix and the final record. -/
theorem retain_prefix {cap pre rest} (h : Fits 0 cap (pre ++ rest)) :
    retained cap 0 pre = some (bytes 0 pre) := by
  have b := h.bound
  simp only [bytes,List.map_append,List.sum_append] at b
  simpa only [Nat.zero_add] using retained_eq cap 0 pre (by unfold bytes; omega)

theorem line_width (j : Json) : (line j).utf8ByteSize = (render j).utf8ByteSize + 1 := by
  rw [line,String.utf8ByteSize_append]; rfl

theorem packed (cap used : Nat) (acc : List String) (js : List Json)
    (fit : used + bytes 1 js ≤ cap) :
    pack cap used acc js = .ready (String.join (acc.reverse ++ js.map line)) := by
  induction js generalizing used acc with
  | nil => simp [pack]
  | cons j js ih =>
    have step : bytes 1 (j::js) = (line j).utf8ByteSize + bytes 1 js := by simp [bytes,line_width]
    rw [step, ← Nat.add_assoc] at fit
    have first : used + (line j).utf8ByteSize ≤ cap := by omega
    simp only [pack,debit,Nat.not_lt_of_ge first,↓reduceIte]
    rw [ih _ _ fit]
    simp [List.reverse_cons]

theorem source_packed {cap js} (h : Fits 1 cap js) :
    pack cap 0 [] js = .ready (String.join (js.map line)) := by
  simpa using packed cap 0 [] js (by simpa using h.bound)

theorem Fits.weaken {lf small large js} (h : Fits lf small js) (more : small ≤ large) :
    Fits lf large js := by
  obtain ⟨n,source,fit⟩ := h
  exact ⟨n,source,Nat.le_trans fit more⟩

/-- A refusal reports the bytes constructed through, and including, the
first oversized item, not the retained prefix or the rest of the batch. -/
theorem refused {cap used acc js n} (h : pack cap used acc js = .refused n) :
    ∃ pre j rest, js = pre ++ j :: rest ∧ n = used + bytes 1 pre + (line j).utf8ByteSize ∧
      cap < n ∧ (pre = [] ∨ used + bytes 1 pre ≤ cap) := by
  induction js generalizing used acc with
  | nil => cases h
  | cons x xs ih =>
    by_cases fits : used + (line x).utf8ByteSize > cap
    · simp only [pack,debit,fits,↓reduceIte] at h
      cases h
      exact ⟨[],x,xs,rfl,by simp [bytes],fits,Or.inl rfl⟩
    · simp only [pack,debit,fits,↓reduceIte] at h
      obtain ⟨pre,j,rest,rfl,done,over,within⟩ := ih h
      have step : bytes 1 (x::pre) = (line x).utf8ByteSize + bytes 1 pre := by simp [bytes,line_width]
      refine ⟨x::pre,j,rest,rfl,by rw [step, ← Nat.add_assoc]; exact done,over,Or.inr ?_⟩
      rw [step, ← Nat.add_assoc]
      rcases within with rfl | b
      · simpa [bytes] using Nat.le_of_not_gt fits
      · exact b

end Zcash.Runtime.NU8Framing
