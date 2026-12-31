module

public import Zcash.Experimental.NU8.Resources.Replacement
public import Zcash.Experimental.NU8.Selection.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.RouteCapacity
open Zcash.Chain.Historical Acceptance

/-- Independent units. State cells count a logical representation, not heap
bytes. Work retains each original tariff axis; tickets issued to the optional
batch authority are deliberately not interchangeable with any byte budget. -/
inductive Axis where
  | inputBytes | inputWireBytes | inputFrameBytes | retainedSourceBytes | stateCells
  | scratchBytes | retainedPlanBytes | requestBytes | peakRequestBytes | replyBytes | peakReplyBytes
  | recordBytes | recordEntries | attemptSpoolBytes | attemptSpoolEntries
  | batchTickets | batchGroupMembers
  | observationBytes | observationPayloadBytes | observationFrameBytes | observationFrames
  | cancelEntries | replayEdges | work (axis : Attempt.UnitOfWork)

def Vector := Axis → Nat

def zero : Vector := fun _ => 0

def Covers (host need : Vector) : Prop := ∀ axis, need axis ≤ host axis

theorem Covers.refl (x : Vector) : Covers x x := fun _ => Nat.le_refl _

theorem Covers.trans {x y z : Vector} (xy : Covers x y) (yz : Covers y z) : Covers x z :=
  fun a => Nat.le_trans (yz a) (xy a)

/-- In a serial schedule independently serviced frames and workspace are
maxima. All other coordinates are cumulative or conservatively kept live
until command completion. Overlapping buffers at one stage must already be
added by that stage's producer; distinct axes are not a physical heap bound. -/
def Axis.peak : Axis → Bool
  | .inputFrameBytes | .scratchBytes | .peakRequestBytes | .peakReplyBytes | .observationFrameBytes
  | .batchGroupMembers => true
  | _ => false

def serial (first next : Vector) : Vector := fun a =>
  if a.peak then max (first a) (next a) else first a + next a

theorem left (a b : Vector) : Covers (serial a b) a := by
  intro u
  cases h : u.peak <;> simp [serial, h]

theorem right (a b : Vector) : Covers (serial a b) b := by
  intro u
  cases h : u.peak <;> simp [serial, h]

theorem serial_mono {a b c d : Vector} (first : Covers b a) (next : Covers d c) :
    Covers (serial b d) (serial a c) := by
  intro u
  cases h : u.peak
  · simpa only [serial,h,Bool.false_eq_true,↓reduceIte] using Nat.add_le_add (first u) (next u)
  · simp only [serial,h,↓reduceIte,Nat.max_le]
    exact ⟨Nat.le_trans (first u) (Nat.le_max_left ..), Nat.le_trans (next u) (Nat.le_max_right ..)⟩

def schedule : List Vector → Vector
  | [] => zero
  | first :: rest => serial first (schedule rest)

theorem schedule_member {xs : List Vector} {x : Vector} (h : x ∈ xs) : Covers (schedule xs) x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · exact left _ _
    · exact (right a _).trans (ih rest)

/-- Sizes of physical records (with their own framing already included).
This is an inventory of scheduled records, not an inventory of actual host
writes. The sum reserves cumulative storage/traffic and the maximum reserves
one independent frame even if it is the first attempted refusal. -/
structure Extent where
  bytes : Nat
  peakBytes : Nat
  entries : Nat
  deriving DecidableEq, Repr

def Extent.ofSizes : List Nat → Extent
  | [] => ⟨0,0,0⟩
  | n :: ns =>
    let tail := ofSizes ns
    ⟨n + tail.bytes, max n tail.peakBytes, tail.entries + 1⟩

theorem Extent.append_prefix (pre rest : List Nat) :
    (ofSizes pre).bytes ≤ (ofSizes (pre ++ rest)).bytes ∧
    (ofSizes pre).peakBytes ≤ (ofSizes (pre ++ rest)).peakBytes ∧
    (ofSizes pre).entries ≤ (ofSizes (pre ++ rest)).entries := by
  induction pre with
  | nil => simp [ofSizes]
  | cons n pre ih =>
    simp only [ofSizes,List.cons_append]
    exact ⟨Nat.add_le_add_left ih.1 _, Nat.max_le.mpr
      ⟨Nat.le_max_left .., Nat.le_trans ih.2.1 (Nat.le_max_right ..)⟩, Nat.succ_le_succ ih.2.2⟩

theorem Extent.member_peak {sizes : List Nat} {n : Nat} (occurrence : n ∈ sizes) :
    n ≤ (ofSizes sizes).peakBytes := by
  induction sizes with
  | nil => simp at occurrence
  | cons a rest ih =>
    rcases List.mem_cons.mp occurrence with rfl | tail
    · exact Nat.le_max_left ..
    · exact (ih tail).trans (Nat.le_max_right ..)

theorem Extent.peak_le_total (sizes : List Nat) : (ofSizes sizes).peakBytes ≤ (ofSizes sizes).bytes := by
  induction sizes with
  | nil => exact Nat.le_refl _
  | cons n rest ih =>
    change max n (ofSizes rest).peakBytes ≤ n + (ofSizes rest).bytes
    exact max_le (Nat.le_add_right ..) (ih.trans (Nat.le_add_left ..))

theorem Extent.rejected_prefix (pre : List Nat) (refused : Nat) (rest : List Nat) :
    (ofSizes (pre ++ [refused])).bytes ≤ (ofSizes (pre ++ refused :: rest)).bytes ∧
    (ofSizes (pre ++ [refused])).peakBytes ≤ (ofSizes (pre ++ refused :: rest)).peakBytes ∧
    (ofSizes (pre ++ [refused])).entries ≤ (ofSizes (pre ++ refused :: rest)).entries := by
  simpa only [List.append_assoc,List.singleton_append] using append_prefix (pre ++ [refused]) rest

/-- Serial independent records: physical bytes and entries accumulate, but
only one frame need occupy the producer's transient wire buffer. -/
def Extent.serial (x y : Extent) : Extent :=
  ⟨x.bytes + y.bytes, max x.peakBytes y.peakBytes, x.entries + y.entries⟩

/-- Provider-specific costs, excluding command and public-report framing. -/
structure ProviderExtent where
  requests : Extent
  replies : Extent
  records : Extent

def ProviderExtent.zero : ProviderExtent := ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩

def ProviderExtent.serial (x y : ProviderExtent) : ProviderExtent :=
  ⟨x.requests.serial y.requests, x.replies.serial y.replies, x.records.serial y.records⟩

def ProviderExtent.record (request reply retained : Nat) : ProviderExtent :=
  ⟨⟨request,request,1⟩,⟨reply,reply,1⟩,⟨retained,retained,1⟩⟩

def ProviderExtent.vector (p : ProviderExtent) : Vector
  | .requestBytes => p.requests.bytes
  | .peakRequestBytes => p.requests.peakBytes
  | .replyBytes => p.replies.bytes
  | .peakReplyBytes => p.replies.peakBytes
  | .recordBytes => p.records.bytes
  | .recordEntries => p.records.entries
  | _ => 0

theorem ProviderExtent.left (x y : ProviderExtent) : Covers (x.serial y).vector x.vector := by
  intro axis
  cases axis <;> simp [vector,serial,Extent.serial]

theorem ProviderExtent.right (x y : ProviderExtent) : Covers (x.serial y).vector y.vector := by
  intro axis
  cases axis <;> simp [vector,serial,Extent.serial]

/-- Every independently read command frame includes its LF. If a reader
rejects its first oversized body, that body still contributes demand. -/
def commandExtent (frames : List String) : Extent :=
  Extent.ofSizes (frames.map fun line => line.utf8ByteSize + 1)

theorem command_frame {frames : List String} {line : String} (reached : line ∈ frames) :
    line.utf8ByteSize + 1 ≤ (commandExtent frames).peakBytes :=
  Extent.member_peak (List.mem_map_of_mem reached)

def commandNeed (frames : List String) : Vector
  | .inputWireBytes => (commandExtent frames).bytes
  | .inputFrameBytes => (commandExtent frames).peakBytes
  | _ => 0

/-- Extent contracts come from the individual producers. Shape and association
come from their source relations, which are kept independently of sizes. -/
structure Wire where
  input : Extent
  request : Extent
  reply : Extent
  records : Extent
  report : Extent

def Wire.vector (w : Wire) : Vector
  | .inputWireBytes => w.input.bytes
  | .inputFrameBytes => w.input.peakBytes
  | .requestBytes => w.request.bytes
  | .peakRequestBytes => w.request.peakBytes
  | .replyBytes => w.reply.bytes
  | .peakReplyBytes => w.reply.peakBytes
  | .recordBytes => w.records.bytes
  | .recordEntries => w.records.entries
  | .observationBytes => w.report.bytes
  | .observationFrameBytes => w.report.peakBytes
  | .observationFrames => w.report.entries
  | _ => 0

def workspace (peak retained : Nat) : Vector
  | .scratchBytes => peak
  | .retainedPlanBytes => retained
  | _ => 0

/-- Includes raw bytes retained by every represented occurrence. Shared
ancestors can be counted more than once. The historical projection includes
its retained UTXO scripts, not just the number of header entries. -/
def pathSources (p : Selection.Path) : Nat :=
  (p.frames.map (·.request.block.source.raw.size)).sum +
    (p.image.past.records.map (·.source.raw.size)).sum

def pathCells (p : Selection.Path) : Nat :=
  Attempt.stateSize p.image.phase.view +
    (p.frames.map (fun f => Attempt.stateSize f.before.phase.view)).sum + p.frames.length +
    (p.image.past.records.map (fun e => Attempt.stateSize (embed e.before))).sum

/-- Count active and all explicitly retained candidates, including their
historical journals. This is intentionally not bounded by the next block. -/
def selectionStorage (s : Selection.Book) : Vector
  | .retainedSourceBytes => pathSources s.current.active +
      (s.tips.map (fun t => pathSources t.path)).sum + (s.journal.notices.map (·.2.source.raw.size)).sum
  | .stateCells => pathCells s.current.active + (s.tips.map (fun t => pathCells t.path)).sum +
      s.journal.notices.length + s.tips.length
  | _ => 0

/-- Work, source backing, and the live parent representation of an attempt.
Wire encodings (including echoes) and work buffers are separate stage needs. -/
def attempt (m : Meaning) (q : Scope) (source : Option Policy.Prepared) : Vector
  | .inputBytes => q.input.cursor.bytes.size
  | .stateCells => Attempt.stateSize q.before
  | .work axis => Attempt.budget m.sha q source axis
  | _ => 0

theorem attempt_work {m b q source host} (admitted : Attempt.Domain m b q source)
    (room : Covers host (attempt m q source)) (axis : Attempt.UnitOfWork) :
    (Attempt.run m.sha b q).spent axis ≤ host (.work axis) :=
  (Attempt.bound admitted axis).trans (room (.work axis))

/-- Include ticket comparison, every reached prefix, rewind, cleanup, and
publication work at their existing tariff axes, not as provider bytes. -/
def replacementWork (v : Replacement.Host m) (book : Selection.Book) (key : Selection.Ticket)
    (parents : List Replacement.Parent) : Vector
  | .work axis => Replacement.ceiling v book key parents axis
  | _ => 0

theorem replacement_work {m} {v : Replacement.Host m} {book key parents host}
    (source : Replacement.Sources v book key parents)
    (room : Covers host (replacementWork v book key parents)) (axis : Attempt.UnitOfWork) :
    (Replacement.execute v book key).2 axis ≤ host (.work axis) :=
  (Replacement.bound source axis).trans (room (.work axis))

/-- The selected suffix is in chronological order and contains one fresh
validation per original edge. No unobserved fork is part of this demand. -/
def selectionReplay (s : Selection.Book) (tip : Selection.Tip) : Vector
  | .replayEdges | .attemptSpoolEntries => (Selection.replacement s.current.active tip.path).length
  | .inputBytes => ((Selection.replacement s.current.active tip.path).map (·.block.source.raw.size)).sum
  | .cancelEntries => (Selection.handles s.current.active tip.path).length +
      (Selection.replacement s.current.active tip.path).length + 1
  | _ => 0

theorem selected_edge_capacity {s tip host} (h : Covers host (selectionReplay s tip)) :
    (Selection.ticket s tip).withinCapacity (host .replayEdges) = true :=
  (Selection.within_capacity_iff s tip _).2 (h .replayEdges)

/-- Selection's separate caller-supplied attempt budget compares absolute
generations. Each newly invoked edge is strictly below the endpoint; no
need to reserve for jobs never issued on a terminated suffix. -/
theorem selected_attempt_budget {s tip host i} (cover : Covers host (selectionReplay s tip))
    (reached : i < (Selection.replacement s.current.active tip.path).length) :
    ¬ s.current.generation + i ≥ s.current.generation + host .replayEdges := by
  have room : (Selection.replacement s.current.active tip.path).length ≤ host .replayEdges := cover .replayEdges
  omega

end Zcash.Experimental.NU8.Resources.RouteCapacity
