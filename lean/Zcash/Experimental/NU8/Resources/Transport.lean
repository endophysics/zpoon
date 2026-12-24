module

public import Std

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Transport

/-- Independent source extents for a JSON value. `text n` allows arbitrary
UTF-8 source bytes, including characters requiring JSON escaping. `number n`
records the width of the source decimal representation, not a rendered frame.
Object key extents and punctuation are included explicitly. -/
inductive Shape where
  | literal (bytes : Nat)
  | text (utf8Bytes : Nat)
  | hex (sourceBytes : Nat)
  | number (decimalBytes : Nat)
  | array (itemBounds : List Nat)
  | object (fieldBounds : List (Nat × Nat))
  deriving Repr

/-- Six bytes per source byte permits even the longest JSON escape; hex is
ASCII and expands by exactly two, with two additional quotes. Arrays and
objects include a comma for every element, deliberately overcounting one. -/
def Shape.bound : Shape → Nat
  | .literal n => n
  | .text n => 2 + 6*n
  | .hex n => 2 + 2*n
  | .number n => n
  | .array xs => 2 + (xs.map (fun x => x + 1)).sum
  | .object xs => 2 + (xs.map (fun (k,v) => (2 + 6*k) + 1 + v + 1)).sum

/-- These constructors capture repeated source backing buffers rather than
charging them once per transaction. Each job is a distinct line including LF. -/
def lines (jobs : List Shape) : Nat := (jobs.map (fun j => j.bound + 1)).sum

def repeated (count : Nat) (item : Shape) : Shape := .array (List.replicate count item.bound)

/-- A source-level envelope is parameterized by all variable-width pieces.
The caller builds the shape from the actual schema, including the scope echo,
previous outputs, signing uses, events, tracing, tree and recovery fields.
External replies are not included unless separately represented. -/
structure Envelope where
  shieldedJobs : List Shape
  oldScriptRecords : List Shape
  v7ScriptRecords : List Shape
  pqDispatches : List Shape
  observations : List Shape
  treesHeadersRecovery : List Shape
  providerResponses : List Shape

def Envelope.localBytes (e : Envelope) : Nat :=
  lines e.shieldedJobs + lines e.oldScriptRecords + lines e.v7ScriptRecords +
  lines e.pqDispatches + lines e.observations + lines e.treesHeadersRecovery

def Envelope.externalBytes (e : Envelope) : Nat := lines e.providerResponses

/-- Source quantities for one schema fragment. `fixed` counts the ASCII
punctuation and fixed literals/field names, independently of rendering;
`text` is variable UTF-8 before JSON escaping; `hex` is binary before hex
expansion; `decimal` is the width of decimal source representations. The
schema owner accounts for quotes and commas in `fixed`. -/
structure Extent where
  fixed : Nat
  text : Nat
  hex : Nat
  decimal : Nat
  deriving Repr, DecidableEq

def Extent.bytes (x : Extent) : Nat :=
  x.fixed + 6*x.text + 2*x.hex + x.decimal

def Extent.add (a b : Extent) : Extent :=
  ⟨a.fixed + b.fixed, a.text + b.text, a.hex + b.hex, a.decimal + b.decimal⟩

def Extent.repeat (n : Nat) (x : Extent) : Extent :=
  ⟨n*x.fixed, n*x.text, n*x.hex, n*x.decimal⟩

theorem Extent.add_bytes (a b : Extent) :
    (a.add b).bytes = a.bytes + b.bytes := by
  simp [Extent.add, Extent.bytes]
  omega

theorem Extent.repeat_bytes (n : Nat) (x : Extent) :
    (x.repeat n).bytes = n*x.bytes := by
  simp [Extent.repeat, Extent.bytes, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]

/-- Every separately rendered job includes its own binding and complete
backing buffer. The job-specific material is accounted for independently. -/
def boundJobs (binding : Extent) (jobs : List Extent) : List Shape :=
  jobs.map (fun job => .literal ((binding.add job).bytes))

theorem boundJobs_lines (binding : Extent) (jobs : List Extent) :
    lines (boundJobs binding jobs) =
      jobs.length * (binding.bytes + 1) + (jobs.map Extent.bytes).sum := by
  induction jobs with
  | nil => simp [lines, boundJobs]
  | cons j js ih =>
    simp only [lines, boundJobs, List.map_cons, List.sum_cons, Shape.bound,
      Extent.add_bytes, List.length_cons, Nat.succ_mul] at *
    omega

/-- Distinct local channels and external response extents are kept separate.
Each list is in actual rendering order, and each element is a separately
constructed request or observation (including its echoed scope where present).
For non-JSONL retention, use `retainedBytes`; `requestBytes` includes LF. -/
structure Interfaces where
  mixedShielded : List Extent
  oldScript : List Extent
  v7Script : List Extent
  pqDispatch : List Extent
  pqObservation : List Extent
  treeHeaderRecovery : List Extent
  stateReport : List Extent
  providerReply : List Extent

def retainedBytes (xs : List Extent) : Nat := (xs.map Extent.bytes).sum
def requestBytes (xs : List Extent) : Nat := (xs.map (fun x => x.bytes + 1)).sum
def shapes (xs : List Extent) : List Shape := xs.map (fun x => .literal x.bytes)

theorem shapes_lines (xs : List Extent) : lines (shapes xs) = requestBytes xs := by
  simp [lines, shapes, requestBytes, List.map_map, Shape.bound, Function.comp_def]

/-- A provider response is an independent environmental condition; it is
not inferred from a locally generated request. -/
def Interfaces.localBytes (i : Interfaces) : Nat :=
  requestBytes i.mixedShielded + retainedBytes i.oldScript +
  retainedBytes i.v7Script + requestBytes i.pqDispatch +
  retainedBytes i.pqObservation + requestBytes i.treeHeaderRecovery +
  requestBytes i.stateReport

def Interfaces.responseBytes (i : Interfaces) : Nat := requestBytes i.providerReply

/-- The guard checks after constructing the current line. This executable
model returns the exact accepted prefix and the already-rendered failing line. -/
inductive EncodingResult where
  | completed (accepted : List Nat)
  | refused (accepted : List Nat) (current : Nat)
  deriving Repr, DecidableEq

def encode (capacity : Nat) : Nat → List Nat → List Nat → EncodingResult
  | _, accepted, [] => .completed accepted.reverse
  | used, accepted, current :: rest =>
    if used + current > capacity then .refused accepted.reverse current
    else encode capacity (used + current) (current :: accepted) rest

theorem encode_complete_of_fits (capacity used : Nat) (accepted items : List Nat)
    (fits : used + items.sum ≤ capacity) :
    encode capacity used accepted items = .completed (accepted.reverse ++ items) := by
  induction items generalizing used accepted with
  | nil => simp [encode]
  | cons x xs ih =>
    have hx : used + x ≤ capacity := by simp at fits; omega
    have tail : used + x + xs.sum ≤ capacity := by simp at fits; omega
    simp only [encode, Nat.not_lt_of_ge hx, ite_false]
    rw [ih (used + x) (x :: accepted) tail]
    simp [List.reverse_cons, List.append_assoc]

theorem completed_preserved (small large : Nat) (items : List Nat)
    (fits : items.sum ≤ small) (more : small ≤ large) :
    encode small 0 [] items = encode large 0 [] items := by
  have a := encode_complete_of_fits small 0 [] items (by simpa using fits)
  have b := encode_complete_of_fits large 0 [] items (by simpa using Nat.le_trans fits more)
  simpa using a.trans b.symm

theorem complete_implies_fits (capacity used : Nat) (accepted items result : List Nat)
    (doneEncoding : encode capacity used accepted items = .completed result)
    (initial : used ≤ capacity) : used + items.sum ≤ capacity := by
  induction items generalizing used accepted with
  | nil => simpa using initial
  | cons x xs ih =>
    simp only [encode] at doneEncoding
    split at doneEncoding
    next over => cases doneEncoding
    next under =>
      have hx : used + x ≤ capacity := by omega
      have tail := ih (used + x) (x :: accepted) doneEncoding hx
      simp only [List.sum_cons] 
      omega

/-- Raising only the capacity preserves any completed local encoding. -/
theorem completed_result_mono (small large : Nat) (items result : List Nat)
    (doneEncoding : encode small 0 [] items = .completed result)
    (more : small ≤ large) :
    encode large 0 [] items = .completed result := by
  have fits := complete_implies_fits small 0 [] items result doneEncoding (Nat.zero_le _)
  have same := completed_preserved small large items (by simpa using fits) more
  exact same.symm.trans doneEncoding

/-- The prefix already retained fits; adding the newly rendered line may
exceed the limit. The limit therefore does not bound peak construction. -/
theorem oversized_last (capacity : Nat) (prior : List Nat) (last : Nat)
    (fits : prior.sum ≤ capacity) (over : capacity < prior.sum + last) :
    encode capacity 0 [] (prior ++ [last]) = .refused prior last := by
  have aux : ∀ (xs : List Nat) (used : Nat) (rev : List Nat),
      used + xs.sum ≤ capacity → capacity < used + xs.sum + last →
      encode capacity used rev (xs ++ [last]) = .refused (rev.reverse ++ xs) last := by
    intro xs
    induction xs with
    | nil =>
      intro used rev _ h
      simp only [List.sum_nil, Nat.add_zero] at h
      simp [encode, h]
    | cons x xs ih =>
      intro used rev hfit hover
      have hx : used + x ≤ capacity := by simp at hfit; omega
      have ht : used + x + xs.sum ≤ capacity := by simp at hfit; omega
      have ho : capacity < used + x + xs.sum + last := by simp at hover; omega
      simp only [List.cons_append, encode, Nat.not_lt_of_ge hx, ite_false]
      rw [ih (used + x) (x :: rev) ht ho]
      simp [List.reverse_cons, List.append_assoc]
  simpa using aux prior 0 [] (by simpa using fits) (by simpa using over)

/-- Boundary controls use deliberately tiny test capacities. -/
example : encode 10 0 [] [4,5] = .completed [4,5] := by decide
example : encode 10 0 [] [4,6] = .completed [4,6] := by decide
example : encode 10 0 [] [4,7] = .refused [4] 7 := by decide

end Zcash.Experimental.NU8.Resources.Transport
