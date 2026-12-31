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
  if capacity ≠ 0 ∧ used + bytes > capacity then none else some (used + bytes)

/-- Single step shared by the old, V7 legacy and PQ observation collectors.
The policy is the byte size of the compact JSON **without** the line break. -/
def retain (capacity used : Nat) (j : Json) : Option Nat :=
  debit capacity used (render j).utf8ByteSize

/-- Authorization records are not affected by this optional diagnostic
prefix. Emit one explicit marker when the independently counted bytes cross. -/
def observe (used next : Nat) (rows : Array Json) (j : Json) : Array Json :=
  let budget := 8 * 1024 * 1024
  if next ≤ budget then rows.push j
  else if used ≤ budget then
    rows.push (Json.mkObj [("diagnosticsOmitted",Json.str "limit"),("retainedBytes",toJson used)])
  else rows

def retained (capacity : Nat) : Nat → List Json → Option Nat
  | used, [] => some used
  | used, j :: js => (retain capacity used j).bind fun next => retained capacity next js

def line (j : Json) := render j ++ "\n"

/-- Wire size bound of a single record, including LF. The generic convenience
interface also accepts deeper JSON, where it measures one record at a time. -/
def extent (j : Json) : Nat :=
  match width j with
  | some n => n + 1
  | none => (render j).utf8ByteSize + 1

/-- Zero means select from the source; nonzero is an additional host quota. -/
def permits (quota n : Nat) : Bool := quota == 0 || n ≤ quota

def bounded (quota need : Nat) : Nat := if quota == 0 then need else min quota need

theorem bounded_of_covers {quota need : Nat} (h : permits quota need = true) :
    bounded quota need = need := by
  by_cases z : quota = 0
  · simp [bounded,z]
  · have le : need ≤ quota := by simpa [permits,z] using h
    simp [bounded,z,le]

/-- Counters measured at the file writes, child handoff and read cursor,
not copied from the capacity selector. -/
structure Water where
  requestBytes : Nat := 0
  requestPeak : Nat := 0
  responseBytes : Nat := 0
  responsePeak : Nat := 0
  deriving Inhabited

def chunkBytes : USize := 65536

/-- Regular-file reader. Unlike a live pipe, an fread here cannot wait for
another logical record. The saved cursor keeps suffix bytes in one chunk. -/
structure Cursor where
  file : IO.FS.Handle
  buffer : ByteArray := .empty
  offset : Nat := 0

def Cursor.openFile (path : System.FilePath) : IO Cursor := do
  return {file := ← IO.FS.Handle.mk path .read}

def findLF (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if b[i] == 10 then i else findLF b (i + 1)
  else i
termination_by b.size - i

/-- The selected bound accounts for the complete UTF-8 bytes plus LF. The
raw file scanner enforces the limit before converting bytes to text. -/
structure Line (capacity : Nat) where
  text : String
  fits : text.utf8ByteSize + 1 ≤ capacity

partial def Cursor.nextLine (state : Cursor) (limit : Nat) (body : ByteArray) :
    IO (Except String (Option (Line limit)) × Cursor) := do
  if state.offset == state.buffer.size then
    let chunk ← state.file.read chunkBytes
    if chunk.isEmpty then
      return (if body.isEmpty then .ok none else .error "cardinality", state)
    return ← nextLine {state with buffer := chunk, offset := 0} limit body
  let stop := findLF state.buffer state.offset
  let size := body.size + (stop - state.offset)
  if size ≥ limit then return (.error "limit", state)
  let body := body ++ state.buffer.extract state.offset stop
  if stop == state.buffer.size then
    nextLine {state with offset := stop} limit body
  else
    let some text := String.fromUTF8? body | return (.error "malformed", state)
    if h : text.utf8ByteSize + 1 ≤ limit then
      return (.ok (some ⟨text,h⟩), {state with offset := stop + 1})
    return (.error "limit", state)

/-- The selected per-record bound includes its terminating LF. -/
def Cursor.next (state : Cursor) (limit : Nat) :=
  state.nextLine limit ByteArray.empty

def Cursor.atEnd (state : Cursor) : IO Bool := do
  if state.offset < state.buffer.size then return false
  return (← state.file.read 1).isEmpty

/-- Generate a request at its source occurrence, before offering it to the
child. The writer owns the on-disk concatenation; no array of frames is built. -/
def stage (file : IO.FS.Handle) (sources : List α) (project : α → Except String Json)
    (requestQuota : Nat) (replyBound : Json → Nat) (watch : Water → IO Unit) :
    IO (Except String (Water × Nat)) := do
  let mut stats : Water := {}
  let mut output := 0
  for source in sources do
    let j ← match project source with
      | .ok j => pure j
      | .error e => return .error e
    let text := line j
    let n := text.utf8ByteSize
    let current := {stats with requestPeak := max stats.requestPeak n}
    watch current
    unless permits requestQuota (stats.requestBytes + n) do return .error "limit"
    file.putStr text
    stats := {current with requestBytes := stats.requestBytes + n}
    output := output + replyBound j
  file.flush
  watch stats
  return .ok (stats,output)

/-- A success file belongs to this invocation and is only opened after the
supervisor has drained and retired the child. No result from a failed launch
can pass to the decoder. -/
def supervise (args : Array String) : IO (Except String Unit) := do
  let result ← (IO.Process.output {cmd := "python3", args}).toBaseIO
  let .ok run := result | return .error "capability"
  if run.exitCode == 0 && run.stderr.isEmpty && run.stdout.isEmpty then return .ok ()
  return .error (match run.exitCode.toNat with
    | 10 => "identity" | 11 => "capability" | 12 => "timeout" | 14 => "limit"
    | 15 => "cancelled" | 16 => "malformed" | 17 => "retirement" | _ => "provider")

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
    simp only [retained,retain,debit,Nat.not_lt_of_ge first, and_false, ↓reduceIte,Option.bind_some]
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

theorem line_le_extent (j : Json) : (line j).utf8ByteSize ≤ extent j := by
  rw [line_width]
  unfold extent
  split
  · exact Nat.add_le_add_right (render_le (by assumption)) _
  · exact Nat.le_refl _

theorem packed (cap used : Nat) (acc : List String) (js : List Json)
    (fit : used + bytes 1 js ≤ cap) :
    pack cap used acc js = .ready (String.join (acc.reverse ++ js.map line)) := by
  induction js generalizing used acc with
  | nil => simp [pack]
  | cons j js ih =>
    have step : bytes 1 (j::js) = (line j).utf8ByteSize + bytes 1 js := by simp [bytes,line_width]
    rw [step, ← Nat.add_assoc] at fit
    have first : used + (line j).utf8ByteSize ≤ cap := by omega
    simp only [pack,debit,Nat.not_lt_of_ge first,and_false,↓reduceIte]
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
    by_cases zero : cap = 0
    · have impossible : ∀ (k : Nat) acc xs, pack 0 k acc xs ≠ .refused n := by
        intro k acc xs
        induction xs generalizing k acc with
        | nil => simp [pack]
        | cons j js step => simpa [pack,debit] using step (k + (line j).utf8ByteSize) (line j :: acc)
      exact (impossible used acc (x::xs) (zero ▸ h)).elim
    by_cases fits : used + (line x).utf8ByteSize > cap
    · simp [pack,debit,zero,fits] at h
      cases h
      exact ⟨[],x,xs,rfl,by simp [bytes],fits,Or.inl rfl⟩
    · simp only [pack,debit,fits,and_false,↓reduceIte] at h
      obtain ⟨pre,j,rest,rfl,done,over,within⟩ := ih h
      have step : bytes 1 (x::pre) = (line x).utf8ByteSize + bytes 1 pre := by simp [bytes,line_width]
      refine ⟨x::pre,j,rest,rfl,by rw [step, ← Nat.add_assoc]; exact done,over,Or.inr ?_⟩
      rw [step, ← Nat.add_assoc]
      rcases within with rfl | b
      · simpa [bytes] using Nat.le_of_not_gt fits
      · exact b

end Zcash.Runtime.NU8Framing
