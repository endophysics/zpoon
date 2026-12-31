module

public import Zcash.Runtime.NU8HistoricalCapture
public import Zcash.Runtime.NU8HistoricalVMService
import all Zcash.Runtime.Historical.ScriptTrace

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalCapture

open Zcash.Runtime.Historical Zcash.Runtime.NU8Capacity
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open NU8HistoricalVMService (HistoricalRunService Source TraceCells Turns Writes record)

/-- The expected per-input writes are computed from the reached source path,
including the real ordered BLAKE schedule and the separate Sprout SHA event. -/
def DriveOutput.ofEvents (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input : Nat)
    (profile : ScriptLocal.Profile) (events : List VM.Event) (verdict : Except VM.Failure Unit) : DriveOutput :=
  let endCells := record job j tx input profile 0 events ⟨#[], #[], #[]⟩
  ⟨events, verdict, endCells.signing, endCells.batches, endCells.hash160⟩

def VMFact (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (prim : VM.Primitives)
    (job : Nat) (profile : ScriptLocal.Profile) : DriveFact :=
  fun j tx i wire coin out => ∃ events verdict,
    Source sha raw projection prepared prim job j tx i wire coin events verdict ∧
      out = DriveOutput.ofEvents job j tx i profile events verdict

theorem VMFact.ofSource
    (source : Source sha raw projection prepared prim job j tx i wire coin events verdict) :
    VMFact sha raw projection prepared prim job profile j tx i wire coin
      (DriveOutput.ofEvents job j tx i profile events verdict) := ⟨events, verdict, source, rfl⟩

def TraceHolds (cells : HistoricalCaptureCells live) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) (c : TraceCells) (s : World) : Prop :=
  cells.Holds .replies batches c.batches s ∧ cells.Holds .events signing c.signing s ∧
    cells.Holds .events hash160 c.hash160 s ∧ live s

theorem TraceHolds.writes (cells : HistoricalCaptureCells live) (batches : ScriptTrace.Batches)
    (signing hash160 : IO.Ref (Array VM.Event)) (separate : signing ≠ hash160) :
    Writes (TraceHolds cells batches signing hash160) batches signing hash160 := by
  constructor
  · intro c rs s ⟨batch, sign, hashed, ready⟩
    exact (cells.modify .replies batches c.batches (·.push rs) batch ready).weaken
      (fun _ _ ⟨h, ht, frame⟩ => ⟨h, frame .events _ _ (Or.inl (by decide)) sign,
        frame .events _ _ (Or.inl (by decide)) hashed, ht⟩)
  · intro c e s ⟨batch, sign, hashed, ready⟩
    exact (cells.modify .events signing c.signing (·.push e) sign ready).weaken
      (fun _ _ ⟨h, ht, frame⟩ => ⟨frame .replies _ _ (Or.inl (by decide)) batch, h,
        frame .events _ _ (Or.inr (fun eq => separate (eq_of_heq eq).symm)) hashed, ht⟩)
  · intro c e s ⟨batch, sign, hashed, ready⟩
    exact (cells.modify .events hash160 c.hash160 (·.push e) hashed ready).weaken
      (fun _ _ ⟨h, ht, frame⟩ => ⟨frame .replies _ _ (Or.inl (by decide)) batch,
        frame .events _ _ (Or.inr (fun eq => separate (eq_of_heq eq))) sign, h, ht⟩)

/-- Provider and cell delivery for the concrete prefix. Native turns remain
conditional on their independently derived schema bounds in `Turns`. -/
structure HistoricalPrimitiveDelivery (cells : HistoricalCaptureCells live)
    (backend : ScriptBackend.Backend) (sha : Zcash.Primitives.Sha256.Interpretation) (raw : ByteArray)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (prim : VM.Primitives)
    (job : Nat) (profile : ScriptLocal.Profile) : Prop where
  turns : ∀ {j tx i wire coin events verdict},
    Source sha raw projection prepared prim job j tx i wire coin events verdict →
    ∀ batches signing hash160, signing ≠ hash160 →
      Turns (TraceHolds cells batches signing hash160) backend job j tx i profile events

theorem DriveApplication.ofVM {live : World → Prop} {cells : HistoricalCaptureCells live}
    (delivery : HistoricalPrimitiveDelivery cells backend sha raw projection prepared prim job profile) :
    DriveApplication live cells job projection prepared profile
      (VMFact sha raw projection prepared prim job profile) backend true := by
  intro j tx selected admitted i wire coin out spentWire spentCoin fact batches signing hash160 rs hs s
    fresh batchAt signingAt hashAt ready
  obtain ⟨events, verdict, source, rfl⟩ := fact
  let run : HistoricalRunService (TraceHolds cells batches signing hash160) backend batches signing job j
      tx i wire coin hash160 profile events verdict :=
    ⟨⟨sha, raw, projection, prepared, prim, source⟩, delivery.turns source batches signing hash160 fresh,
      TraceHolds.writes cells batches signing hash160 fresh⟩
  refine (run.runAt ⟨rs, #[], hs⟩ ⟨batchAt, signingAt, hashAt, ready⟩).weaken ?_
  intro value t ⟨valueEq, state⟩
  rw [NU8HistoricalVMService.record_append] at state
  simpa only [TraceHolds, DriveOutput.ofEvents, Array.empty_append] using And.intro valueEq state

/-- Build the capture service from the original ordered successful receipts,
the source inventory, and delivery of individual primitives and cells. -/
def HistoricalCaptureService.ofVM {receipts : List Receipt} {replies : Array (List Batch.Reply)}
    {hash160 : Array VM.Event}
    (cells : HistoricalCaptureCells live) (owns : ScriptBackend.Backend → Prop)
    (retire : ∀ backend, owns backend → ∀ s, live s →
      At backend.stop s (fun _ t => live t ∧ Preserves cells.Holds s t))
    (native : ExactSuccessfulReceipts jobs original)
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile) projection prepared
      false original receipts replies hash160)
    (delivery : ∀ backend, owns backend →
      HistoricalPrimitiveDelivery cells backend sha raw projection prepared prim job profile) :
    HistoricalCaptureService live path job projection prepared original profile jobs true where
  cells := cells
  owns := owns
  retire := retire
  fact := VMFact sha raw projection prepared prim job profile
  receipts := receipts
  replies := replies
  hash160 := hash160
  originalOK := (ordered_successful native).1
  orderedJobs := (ordered_successful native).2
  inventory := inventory
  drive := fun backend owned => DriveApplication.ofVM (delivery backend owned)

private def isHash160 : VM.Event → Bool
  | .hash _ .hash160 .. => true
  | _ => false

private theorem algorithm_hash160 (algorithm : VM.Algorithm) :
    (algorithm == .hash160) = (match algorithm with | .hash160 => true | _ => false) := by
  cases algorithm <;> rfl

private def receiptHashes (r : Receipt) : List VM.Event :=
  match r.scriptExecution with
  | none => []
  | some transcript => transcript.inputs.flatMap fun row => row.events.filter isHash160

private theorem record_hash160 {profile : ScriptLocal.Profile} (enabled : profile.enabled = true)
    (job : Nat) (j : Job) (tx : ScriptDigest.TxView) (input ordinal : Nat)
    (events : List VM.Event) (c : TraceCells) :
    (record job j tx input profile ordinal events c).hash160.toList =
      c.hash160.toList ++ events.filter isHash160 := by
  induction events generalizing ordinal c with
  | nil => simp [record]
  | cons event rest ih =>
    rw [record, ih]
    cases event with
    | attempt =>
      simp [isHash160, NU8HistoricalVMService.recordEvent]
    | hash site algorithm bytes output =>
      cases algorithm <;> simp [List.filter_cons, isHash160, NU8HistoricalVMService.recordEvent,
        NU8HistoricalVMService.retainHash, algorithm_hash160, enabled]
    | verify =>
      simp only [isHash160, List.filter_cons, Bool.false_eq_true, ite_false,
        NU8HistoricalVMService.recordEvent, NU8HistoricalVMService.verifyRecord]
      split
      · rfl
      · rfl

private theorem InputInventory.retainedSHA {profile : ScriptLocal.Profile}
    (inventory : InputInventory (VMFact sha raw projection prepared prim job profile)
      j tx i wires coins rows replies hashes failed) (enabled : profile.enabled = true) :
    hashes.toList = rows.flatMap (fun row => row.events.filter isHash160) := by
  induction inventory with
  | nil => rfl
  | next fact _ _ ih =>
    obtain ⟨_, _, _, rfl⟩ := fact
    simp [DriveOutput.ofEvents, record_hash160 enabled, ih]
  | stop fact _ =>
    obtain ⟨_, _, _, rfl⟩ := fact
    simp [DriveOutput.ofEvents, record_hash160 enabled]

private theorem ReceiptInventory.retainedSHA {profile : ScriptLocal.Profile}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile)
      projection prepared failed original receipts replies hashes)
    (enabled : profile.enabled = true) (originalClean : ∀ r ∈ original, r.scriptExecution = none) :
    hashes.toList = receipts.flatMap receiptHashes := by
  induction inventory with
  | nil => rfl
  | @skipped receipts enriched replies hashes r _ ih =>
    simp [receiptHashes, originalClean r (by simp), ih (fun r mem => originalClean r (by simp [mem]))]
  | @unselected receipts enriched replies hashes r _ _ ih =>
    simp [receiptHashes, originalClean r (by simp), ih (fun r mem => originalClean r (by simp [mem]))]
  | selected _ _ inputs _ ih =>
    rw [Array.toList_append, inputs.retainedSHA enabled, ih (fun r mem => originalClean r (by simp [mem]))]
    rfl

local instance : ReflBEq VM.Site where
  rfl := fun {site} => by
    cases site with
    | mk phase =>
      change VM.instBEqSite.beq _ _ = true
      simp [VM.instBEqSite.beq]
      cases phase <;> rfl

local instance : ReflBEq VM.Algorithm where
  rfl := fun {algorithm} => by cases algorithm <;> rfl

private theorem receiptHashes_refl (receipts : List Receipt) :
    (receipts.flatMap receiptHashes == receipts.flatMap receiptHashes) = true := by
  have filtered {e : VM.Event} (hit : e ∈ receipts.flatMap receiptHashes) : isHash160 e = true := by
    obtain ⟨r, _, hit⟩ := List.mem_flatMap.mp hit
    unfold receiptHashes at hit
    split at hit
    · simp at hit
    · obtain ⟨row, _, hit⟩ := List.mem_flatMap.mp hit
      exact (List.mem_filter.mp hit).2
  generalize receipts.flatMap receiptHashes = events at *
  induction events with
  | nil => rfl
  | cons event events ih =>
    change ((event == event) && (events == events)) = true
    rw [ih (fun {_} mem => filtered (List.mem_cons_of_mem _ mem))]
    have head := filtered (by simp : event ∈ event :: events)
    cases event with
    | attempt | verify => contradiction
    | hash site algorithm input output =>
      cases algorithm <;> try contradiction
      simp only [Bool.and_true]
      change VM.instBEqEvent.beq _ _ = true
      simp [VM.instBEqEvent.beq]

/-- With no foreign input transcript, the unchanged concrete-profile capture
passes the exact HASH160 association guard. Diagnostic transcript changes are
not covered by this equality. -/
theorem ReceiptInventory.capture_shaBound {profile : ScriptLocal.Profile}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile)
      projection prepared failed original receipts replies hashes)
    (originalClean : ∀ r ∈ original, r.scriptExecution = none) (run : ScriptTrace.Capture)
    (exactReceipts : run.receipts = receipts) (exactSHA : run.localSha = profile.enabled)
    (exactHashes : run.hash160 = hashes) :
    (profile.enabled && !run.shaBound run.receipts) = false := by
  cases enabled : profile.enabled with
  | false => rfl
  | true =>
    unfold ScriptTrace.Capture.shaBound
    rw [exactSHA, exactReceipts, exactHashes, inventory.retainedSHA enabled originalClean]
    simp only [enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (true && !(receipts.flatMap receiptHashes == receipts.flatMap receiptHashes)) = false
    rw [receiptHashes_refl]
    rfl

end Zcash.Runtime.NU8HistoricalCapture
