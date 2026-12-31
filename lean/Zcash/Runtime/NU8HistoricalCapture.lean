module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.NU8HistoricalScriptContexts
public import Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.ScriptTrace

@[expose] public section

namespace Zcash.Runtime.NU8HistoricalCapture

open Zcash.Runtime.Historical Zcash.Runtime.NU8Capacity
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView)
open ScriptExecution (admitted program selected spends version)
open ScriptDigest (TxView)

/-- This store has only the payloads allocated by `ScriptTrace.capture`
and its nested Script drives. No law quantifies over arbitrary Lean types. -/
inductive CaptureSlot where
  | replies | events | cursor | mismatch
  deriving DecidableEq

abbrev CaptureSlot.Payload : CaptureSlot → Type
  | .replies => Array (List Batch.Reply)
  | .events => Array VM.Event
  | .cursor => Nat
  | .mismatch => Bool

abbrev CellContents (Ref : CaptureSlot → Type) (W : Type) :=
  (k : CaptureSlot) → Ref k → k.Payload → W → Prop

def Preserves {Ref : CaptureSlot → Type} {W : Type}
    (holds : CellContents Ref W) (s t : W) : Prop :=
  ∀ k r x, holds k r x s → holds k r x t

structure CaptureOperations (Ref : CaptureSlot → Type) (m : Type → Type) where
  alloc : ∀ k, k.Payload → m (Ref k)
  read : ∀ k, Ref k → m k.Payload
  write : ∀ k, Ref k → k.Payload → m Unit

/-- Different slots are disjoint. The two event channels are separated by
allocation in their common slot. These laws also have a typed heap model. -/
structure CaptureCells {Ref : CaptureSlot → Type} {m : Type → Type} {W : Type}
    (atWorld : {α : Type} → m α → W → (α → W → Prop) → Prop)
    (ops : CaptureOperations Ref m) (live : W → Prop) where
  Holds : CellContents Ref W
  alloc : ∀ k (x : k.Payload) s, live s →
    atWorld (ops.alloc k x) s (fun r t => Holds k r x t ∧ live t ∧ Preserves Holds s t ∧
      ∀ q y, Holds k q y s → r ≠ q)
  read : ∀ k (r : Ref k) x s, Holds k r x s → live s →
    atWorld (ops.read k r) s (fun value t => value = x ∧ live t ∧ Preserves Holds s t)
  write : ∀ k (r : Ref k) x y s, Holds k r x s → live s →
    atWorld (ops.write k r y) s (fun _ t => Holds k r y t ∧ live t ∧
      ∀ l q z, (l ≠ k ∨ ¬ HEq q r) → Holds l q z s → Holds l q z t)

abbrev HistoricalCaptureCells (live : World → Prop) :=
  CaptureCells (@At) (⟨fun _ x => IO.mkRef x, fun _ r => r.get, fun _ r x => r.set x⟩ :
    CaptureOperations (fun k => IO.Ref k.Payload) IO) live

theorem HistoricalCaptureCells.modify (cells : HistoricalCaptureCells live)
    (k : CaptureSlot) (r : IO.Ref k.Payload) (x : k.Payload) (f : k.Payload → k.Payload)
    (stored : cells.Holds k r x s) (ready : live s) :
    At (r.modify f) s (fun _ t => cells.Holds k r (f x) t ∧ live t ∧
      ∀ l q z, (l ≠ k ∨ ¬ HEq q r) → cells.Holds l q z s → cells.Holds l q z t) := by
  change At ((r.get : IO k.Payload) >>= fun a => r.set (f a)) s _
  apply (cells.read k r x s stored ready).bind
  intro value u ⟨same, hu, frame⟩
  subst value
  exact (cells.write k r x (f x) u (frame _ _ _ stored) hu).weaken
    (fun _ _ ⟨updated, alive, unchanged⟩ =>
      ⟨updated, alive, fun l q z separate h => unchanged l q z separate (frame l q z h)⟩)

/-- Each row accounts separately for the VM transcript and the three private
recording channels. Only the successful real drive can thread its effects. -/
structure DriveOutput where
  events : List VM.Event
  verdict : Except VM.Failure Unit
  signing : Array VM.Event
  replies : Array (List Batch.Reply)
  hash160 : Array VM.Event

abbrev DriveFact := Job → TxView → Nat → InputView → Output → DriveOutput → Prop

/-- The VM application law is used only at selected, reached input positions.
It is instantiated by the world-indexed per-primitive source drive theorem. -/
def DriveApplication (live : World → Prop) (cells : HistoricalCaptureCells live)
    (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (profile : ScriptLocal.Profile) (fact : DriveFact) (backend : ScriptBackend.Backend)
    (concrete : Bool := true) : Prop :=
  ∀ (j : Job) tx, selected projection prepared j = some tx → admitted prepared tx = true →
    ∀ i wire coin out, (spends tx j.txIndex)[i]? = some wire → j.previousOutputs[i]? = some coin →
    fact j tx i wire coin out →
    ∀ (batches : ScriptTrace.Batches) (signing hash160 : IO.Ref (Array VM.Event)) rs hs s,
      signing ≠ hash160 → cells.Holds .replies batches rs s → cells.Holds .events signing #[] s →
      cells.Holds .events hash160 hs s → live s →
      At (ScriptTrace.drive (fun ordinal event => ScriptTrace.answer backend batches signing job
        j.txIndex tx j.previousOutputs i (NU8HistoricalScriptContexts.origin j) ordinal event
        concrete false (some hash160) profile) (program tx i wire coin)) s
        (fun value t => value = (out.events, out.verdict) ∧ cells.Holds .replies batches (rs ++ out.replies) t ∧
          cells.Holds .events signing out.signing t ∧ cells.Holds .events hash160 (hs ++ out.hash160) t ∧ live t)

/-- At success, every original spend and resolved coin is consumed once and
in order. At failure, precisely the failing input is the last reached row. -/
inductive InputInventory (fact : DriveFact) (j : Job) (tx : TxView) :
    Nat → List InputView → List Output → List ScriptInput → Array (List Batch.Reply) →
    Array VM.Event → Bool → Prop where
  | nil : InputInventory fact j tx i [] [] [] #[] #[] false
  | next : fact j tx i wire coin out → out.verdict = .ok () →
      InputInventory fact j tx (i+1) wires coins rows replies hashes failed →
      InputInventory fact j tx i (wire :: wires) (coin :: coins)
        (⟨i, out.events, out.signing.toList⟩ :: rows)
        (out.replies ++ replies) (out.hash160 ++ hashes) failed
  | stop : fact j tx i wire coin out → out.verdict = .error cause →
      InputInventory fact j tx i (wire :: wires) (coin :: coins)
        [⟨i, out.events, out.signing.toList⟩] out.replies out.hash160 true

theorem InputInventory.index
    (inventory : InputInventory fact j tx i wires coins rows replies hashes failed)
    (position : rows[k]? = some row) : row.index = i + k := by
  induction inventory generalizing k row with
  | nil => simp at position
  | next _ _ _ ih =>
    cases k with
    | zero => simp at position; subst row; simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at position
      have atIndex := ih position
      omega
  | stop _ _ =>
    cases k with
    | zero => simp at position; subst row; simp
    | succ => simp at position

/-- The outer inventory is indexed by the original receipts, not an arbitrary
permutation of the selected jobs. Unselected and post-failure receipts are
passed through, and selected receipts change only `scriptExecution`. -/
inductive ReceiptInventory (fact : DriveFact) (projection : MixedBlockProjection.Projection)
    (prepared : Prepared) : Bool → List Receipt → List Receipt → Array (List Batch.Reply) →
      Array VM.Event → Prop where
  | nil : ReceiptInventory fact projection prepared failed [] [] #[] #[]
  | skipped : ReceiptInventory fact projection prepared true receipts enriched replies hashes →
      ReceiptInventory fact projection prepared true (r :: receipts) (r :: enriched) replies hashes
  | unselected : selected projection prepared r.job = none →
      ReceiptInventory fact projection prepared false receipts enriched replies hashes →
      ReceiptInventory fact projection prepared false (r :: receipts) (r :: enriched) replies hashes
  | selected : ScriptExecution.selected projection prepared r.job = some tx →
      admitted prepared tx = true →
      InputInventory fact r.job tx 0 (spends tx r.job.txIndex) r.job.previousOutputs rows rs hs failed →
      ReceiptInventory fact projection prepared failed receipts enriched replies hashes →
      ReceiptInventory fact projection prepared false (r :: receipts)
        ({ r with scriptExecution := some ⟨r.job, version tx, tx.branch, rows⟩ } :: enriched)
        (rs ++ replies) (hs ++ hashes)

theorem ReceiptInventory.originalFields
    (inventory : ReceiptInventory fact projection prepared failed original enriched replies hashes) :
    enriched.map (fun r => { r with scriptExecution := none }) =
      original.map (fun r => { r with scriptExecution := none }) := by
  induction inventory <;> simp_all

theorem ReceiptInventory.jobs
    (inventory : ReceiptInventory fact projection prepared failed original enriched replies hashes) :
    enriched.map Receipt.job = original.map Receipt.job := by
  induction inventory <;> simp_all

theorem ordered_successful {jobs : List Job} {receipts : List Receipt}
    (exact : ExactSuccessfulReceipts jobs receipts) :
    receipts.all Receipt.ok = true ∧ receipts.map Receipt.job = jobs := by
  induction jobs generalizing receipts with
  | nil => cases receipts <;> simp_all [ExactSuccessfulReceipts]
  | cons j js ih =>
    cases receipts with
    | nil => simp [ExactSuccessfulReceipts] at exact
    | cons r rs =>
      obtain ⟨⟨same, ok, _⟩, tail⟩ := exact
      obtain ⟨all, order⟩ := ih tail
      exact ⟨by simp [ok, all], by simp [same, order]⟩

/-- Operational requirements after starting the historical prefix provider:
retire that provider, allocate/read private cells, and deliver the reached
source drive. Startup is supplied separately at its exact reached world.
No `attach` or `capture` success is an input. -/
structure HistoricalCaptureService (live : World → Prop) (path : String) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (original : List Receipt)
    (profile : ScriptLocal.Profile) (jobs : List Job) (concrete : Bool := true) where
  cells : HistoricalCaptureCells live
  owns : ScriptBackend.Backend → Prop
  retire : ∀ backend, owns backend → ∀ s, live s →
    At backend.stop s (fun _ t => live t ∧ Preserves cells.Holds s t)
  fact : DriveFact
  receipts : List Receipt
  replies : Array (List Batch.Reply)
  hash160 : Array VM.Event
  originalOK : original.all (·.ok) = true
  orderedJobs : original.map (·.job) = jobs
  inventory : ReceiptInventory fact projection prepared false original receipts replies hash160
  drive : ∀ backend, owns backend →
    DriveApplication live cells job projection prepared profile fact backend concrete

private theorem at_finally_return {x : IO (Except α β)} {clean : IO γ} {s : World} {p q : α → World → Prop}
    {k : β → IO α}
    (ok : At x s (fun a t => ∃ result, a = .error result ∧ p result t))
    (cleanup : ∀ a t, p a t → At clean t (fun _ v => q a v)) :
    At ((tryFinally x clean) >>= fun e => EarlyReturn.runK e pure k) s q := by
  obtain ⟨_,t,ran,a,rfl,h⟩ := ok
  obtain ⟨b,v,done,h'⟩ := cleanup a t h
  refine ⟨a,v,?_,h'⟩
  change EST.bind (EST.bind (instMonadFinallyEIO._aux_1 x (fun _ => clean)) (fun pair => EST.pure pair.1))
    (fun e => EarlyReturn.runK e pure k) s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,done,EST.pure,EarlyReturn.runK]
  rfl

private theorem at_pure_eq {α β : Type} {v : α} {next : α → IO β} :
    ((pure v : IO α) >>= next) = next v := rfl

private theorem io_bind_assoc (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind,h]

private abbrev InputState := Bool × Array ScriptInput × Nat × List Output

private def inputTurn (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches)
    (job : Nat) (j : Job) (tx : TxView) (concrete : Bool) (hash160 : IO.Ref (Array VM.Event))
    (profile : ScriptLocal.Profile) (wire : InputView) (st : InputState) : IO (ForInStep InputState) :=
  match Std.Stream.next? st.2.2.2 with
  | none => pure (.done (st.1, st.2.1, st.2.2.1, st.2.2.2))
  | some (coin, rest) =>
    if st.1 then pure (.done (st.1, st.2.1, st.2.2.1, rest))
    else do
      let signing ← IO.mkRef #[]
      let value ← ScriptTrace.drive (fun ordinal event =>
        ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs st.2.2.1
          (NU8HistoricalScriptContexts.origin j) ordinal event concrete false (some hash160) profile)
        (program tx st.2.2.1 wire coin)
      let signing ← signing.get
      let row : ScriptInput := ⟨st.2.2.1, value.1, signing.toList⟩
      match value.2 with
      | .error _ => pure (.yield (true, st.2.1.push row, st.2.2.1 + 1, rest))
      | _ => pure (.yield (st.1, st.2.1.push row, st.2.2.1 + 1, rest))

private theorem next_nil : Std.Stream.next? ([] : List Output) = none := rfl
private theorem next_cons (coin : Output) (tail : List Output) :
    Std.Stream.next? (coin :: tail) = some (coin, tail) := rfl

private theorem input_stopped {live : World → Prop}
    (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches)
    (job : Nat) (j : Job) (tx : TxView) (concrete : Bool) (hash160 : IO.Ref (Array VM.Event))
    (profile : ScriptLocal.Profile) (wires : List InputView) (coins : List Output)
    (acc : Array ScriptInput) (i : Nat) (s : World) (hs : live s) :
    At (forIn wires (true, acc, i, coins) (inputTurn backend batches job j tx concrete hash160 profile)) s
      (fun result t => result.1 = true ∧ result.2.1 = acc ∧ live t) := by
  cases wires <;> cases coins <;>
    simp only [List.forIn_nil, List.forIn_cons, inputTurn, next_nil, next_cons, ↓reduceIte, at_pure_eq] <;>
    exact At.pure ⟨rfl, rfl, hs⟩

private theorem drop_head {xs : List α} {i : Nat} {x : α} {rest : List α}
    (h : xs.drop i = x :: rest) : xs[i]? = some x := by
  have eq := congrArg (fun l : List α => l[0]?) h
  simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using eq

private theorem drop_tail {xs : List α} {i : Nat} {x : α} {rest : List α}
    (h : xs.drop i = x :: rest) : xs.drop (i+1) = rest := by
  have eq := congrArg (List.drop 1) h
  simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using eq

private theorem input_complete {live : World → Prop} {cells : HistoricalCaptureCells live}
    {job projection prepared profile fact backend concrete j tx i wires coins rows replies hashes failed}
    (drive : DriveApplication live cells job projection prepared profile fact backend concrete)
    (chosen : selected projection prepared j = some tx) (admission : admitted prepared tx = true)
    (inventory : InputInventory fact j tx i wires coins rows replies hashes failed)
    (wireOrder : (spends tx j.txIndex).drop i = wires) (coinOrder : j.previousOutputs.drop i = coins)
    (batches : ScriptTrace.Batches) (hash160 : IO.Ref (Array VM.Event))
    (acc : Array ScriptInput) (rs : Array (List Batch.Reply)) (hs : Array VM.Event) (s : World)
    (batchAt : cells.Holds .replies batches rs s) (hashAt : cells.Holds .events hash160 hs s) (ready : live s) :
    At (forIn wires (false, acc, i, coins) (inputTurn backend batches job j tx concrete hash160 profile)) s
      (fun result t => result.1 = failed ∧ result.2.1.toList = acc.toList ++ rows ∧
        cells.Holds .replies batches (rs ++ replies) t ∧ cells.Holds .events hash160 (hs ++ hashes) t ∧ live t) := by
  induction inventory generalizing acc rs hs s with
  | nil =>
    simp only [List.forIn_nil, List.append_nil, Array.append_empty]
    exact At.pure ⟨rfl, rfl, batchAt, hashAt, ready⟩
  | @next i wire coin out wires coins rows replies hashes failed source verdict rest ih =>
    simp only [List.forIn_cons, inputTurn, next_cons, Bool.false_eq_true, ↓reduceIte, io_bind_assoc]
    apply (cells.alloc .events #[] s ready).bind
    intro signing t ⟨signingAt, ht, frame, fresh⟩
    apply (drive j tx chosen admission i wire coin out (drop_head wireOrder) (drop_head coinOrder) source
      batches signing hash160 rs hs t (fresh _ _ hashAt) (frame _ _ _ batchAt) signingAt (frame _ _ _ hashAt) ht).bind
    intro value u ⟨valueEq, batchAt, signingAt, hashAt, hu⟩
    apply (cells.read .events signing out.signing u signingAt hu).bind
    intro stored v ⟨storedEq, hv, frame⟩
    subst value
    subst stored
    simp only [verdict, at_pure_eq]
    apply (ih (drop_tail wireOrder) (drop_tail coinOrder) _ _ _ v
      (frame _ _ _ batchAt) (frame _ _ _ hashAt) hv).weaken
    intro result t ⟨verdict, traces, batches, hashes, alive⟩
    simpa only [Array.toList_push, List.append_assoc, List.singleton_append, Array.append_assoc]
      using And.intro verdict (And.intro traces (And.intro batches (And.intro hashes alive)))
  | @stop i wire coin out cause wires coins source verdict =>
    simp only [List.forIn_cons, inputTurn, next_cons, Bool.false_eq_true, ↓reduceIte, io_bind_assoc]
    apply (cells.alloc .events #[] s ready).bind
    intro signing t ⟨signingAt, ht, frame, fresh⟩
    apply (drive j tx chosen admission i wire coin out (drop_head wireOrder) (drop_head coinOrder) source
      batches signing hash160 rs hs t (fresh _ _ hashAt) (frame _ _ _ batchAt) signingAt (frame _ _ _ hashAt) ht).bind
    intro value u ⟨valueEq, batchAt, signingAt, hashAt, hu⟩
    apply (cells.read .events signing out.signing u signingAt hu).bind
    intro stored v ⟨storedEq, hv, frame⟩
    subst value
    subst stored
    simp only [verdict, at_pure_eq]
    refine (input_stopped backend batches job j tx concrete hash160 profile wires coins _ _ v
      (live := fun t => cells.Holds .replies batches (rs ++ out.replies) t ∧
        cells.Holds .events hash160 (hs ++ out.hash160) t ∧ live t)
      ⟨frame _ _ _ batchAt, frame _ _ _ hashAt, hv⟩).weaken ?_
    intro result t ⟨verdict, traces, effects⟩
    exact ⟨verdict, by rw [traces, Array.toList_push], effects⟩

private abbrev ReceiptState := Option (List Receipt) × Array Receipt × Bool

private def receiptTurn (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (original : List Receipt)
    (concrete : Bool) (hash160 : IO.Ref (Array VM.Event)) (profile : ScriptLocal.Profile)
    (r : Receipt) (st : ReceiptState) : IO (ForInStep ReceiptState) :=
  if st.2.2 then pure (.yield (none, st.2.1.push r, st.2.2))
  else
    match selected projection prepared r.job with
    | none => pure (.yield (none, st.2.1.push r, st.2.2))
    | some tx =>
      if admitted prepared tx then do
        let result ← forIn (spends tx r.job.txIndex) (st.2.2, #[], 0, Std.toStream r.job.previousOutputs)
          (inputTurn backend batches job r.job tx concrete hash160 profile)
        pure (.yield (none, st.2.1.push { r with
          scriptExecution := some ⟨r.job, version tx, tx.branch, result.2.1.toList⟩ }, result.1))
      else pure (.done (some original, st.2.1, st.2.2))

private theorem receipts_complete {live : World → Prop} {cells : HistoricalCaptureCells live}
    {job projection prepared profile fact backend concrete receipts enriched replies hashes failed}
    (drive : DriveApplication live cells job projection prepared profile fact backend concrete)
    (inventory : ReceiptInventory fact projection prepared failed receipts enriched replies hashes)
    (original : List Receipt) (batches : ScriptTrace.Batches) (hash160 : IO.Ref (Array VM.Event))
    (acc : Array Receipt) (rs : Array (List Batch.Reply)) (hs : Array VM.Event) (s : World)
    (batchAt : cells.Holds .replies batches rs s) (hashAt : cells.Holds .events hash160 hs s) (ready : live s) :
    At (forIn receipts (none, acc, failed)
      (receiptTurn backend batches job projection prepared original concrete hash160 profile)) s
      (fun result t => result.1 = none ∧ result.2.1.toList = acc.toList ++ enriched ∧
        cells.Holds .replies batches (rs ++ replies) t ∧ cells.Holds .events hash160 (hs ++ hashes) t ∧ live t) := by
  induction inventory generalizing acc rs hs s with
  | nil =>
    simp only [List.forIn_nil, List.append_nil, Array.append_empty]
    exact At.pure ⟨rfl, rfl, batchAt, hashAt, ready⟩
  | skipped _ ih =>
    simp only [List.forIn_cons, receiptTurn, ↓reduceIte, at_pure_eq]
    apply (ih _ rs hs s batchAt hashAt ready).weaken
    intro _ _ done
    simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using done
  | unselected chosen _ ih =>
    simp only [List.forIn_cons, receiptTurn, chosen, Bool.false_eq_true, ↓reduceIte, at_pure_eq]
    apply (ih _ rs hs s batchAt hashAt ready).weaken
    intro _ _ done
    simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using done
  | selected chosen admission inputs _ ih =>
    simp only [List.forIn_cons, receiptTurn, chosen, admission, Bool.false_eq_true, ↓reduceIte, io_bind_assoc]
    apply (input_complete drive chosen admission inputs (by simp) (by simp)
      batches hash160 #[] rs hs s batchAt hashAt ready).bind
    intro result t ⟨rfl, inputRows, batchAt, hashAt, ready⟩
    simp only [List.nil_append] at inputRows
    simp only [inputRows, at_pure_eq]
    apply (ih _ _ _ t batchAt hashAt ready).weaken
    intro _ _ done
    simpa only [Array.toList_push, List.append_assoc, List.singleton_append, Array.append_assoc] using done

open Zcash.Commitments.Historical

local instance : ReflBEq Output where
  rfl := fun {x} => by
    cases x
    change instBEqOutput.beq _ _ = true
    simp [instBEqOutput.beq]

local instance : ReflBEq SproutAnchorTree where
  rfl := fun {x} => by
    cases x
    change instBEqSproutAnchorTree.beq _ _ = true
    simp [instBEqSproutAnchorTree.beq]

local instance : ReflBEq HistoryPeak where
  rfl := fun {x} => by
    cases x
    change instBEqHistoryPeak.beq _ _ = true
    simp [instBEqHistoryPeak.beq]

local instance : ReflBEq History where
  rfl := fun {x} => by
    cases x
    change instBEqHistory.beq _ _ = true
    simp [instBEqHistory.beq]

local instance : ReflBEq Job where
  rfl := fun {x} => by
    cases x with
    | mk kind =>
      change instBEqJob.beq _ _ = true
      simp [instBEqJob.beq]
      cases kind <;> rfl

theorem HistoricalCaptureService.attach
    (svc : HistoricalCaptureService live path job projection prepared original profile jobs concrete)
    (backend : ScriptBackend.Backend) (own : svc.owns backend)
    (batches : ScriptTrace.Batches) (hash160 : IO.Ref (Array VM.Event)) (s : World)
    (batchAt : svc.cells.Holds .replies batches #[] s) (hashAt : svc.cells.Holds .events hash160 #[] s) (ready : live s) :
    At (ScriptTrace.attach backend batches job projection prepared original concrete false (some hash160) profile jobs) s
      (fun receipts t => receipts = svc.receipts ∧ svc.cells.Holds .replies batches svc.replies t ∧
        svc.cells.Holds .events hash160 svc.hash160 t ∧ live t) := by
  unfold ScriptTrace.attach
  rw [svc.originalOK, svc.orderedJobs]
  simp only [BEq.rfl, Bool.true_and, ite_true]
  suffices run : At ((forIn original (none, #[], false)
    (receiptTurn backend batches job projection prepared original concrete hash160 profile)) >>= fun result =>
      match result.1 with | some rs => pure rs | none => pure result.2.1.toList) s
      (fun receipts t => receipts = svc.receipts ∧ svc.cells.Holds .replies batches svc.replies t ∧
        svc.cells.Holds .events hash160 svc.hash160 t ∧ live t) by
    delta receiptTurn inputTurn NU8HistoricalScriptContexts.origin at run
    refine Eq.mp (congrArg (fun act => At act s _) ?_) run
    congr 1
    funext result
    cases result.1 <;> rfl
  apply (receipts_complete (svc.drive backend own) svc.inventory original batches hash160 #[] #[] #[] s
    batchAt hashAt ready).bind
  intro result t ⟨noneFound, exactRows, batchAt, hashAt, ready⟩
  simp only [List.nil_append, Array.empty_append] at exactRows batchAt hashAt
  rw [noneFound]
  exact At.pure ⟨exactRows, batchAt, hashAt, ready⟩

/-- The selected prefix runs its actual capture and retires its own provider.
The returned replay cursor and mismatch flag belong to the same live world. -/
theorem HistoricalCaptureService.capture
    (svc : HistoricalCaptureService live path job projection prepared original profile jobs concrete)
    (s : World) (start : At (ScriptBackend.Backend.create path) s (fun backend t => svc.owns backend ∧ live t)) :
    At (ScriptTrace.capture path job projection prepared original concrete false profile jobs) s
      (fun run t => run.receipts = svc.receipts ∧ run.replies = svc.replies ∧
        run.concrete = concrete ∧ run.localSha = profile.enabled ∧ run.hash160 = svc.hash160 ∧
        svc.cells.Holds .cursor run.position 0 t ∧ svc.cells.Holds .mismatch run.mismatch false t ∧ live t) := by
  unfold ScriptTrace.capture
  apply start.bind
  intro backend u ⟨owned, ready⟩
  apply at_finally_return (p := fun (run : ScriptTrace.Capture) t =>
    run.receipts = svc.receipts ∧ run.replies = svc.replies ∧
    run.concrete = concrete ∧ run.localSha = profile.enabled ∧ run.hash160 = svc.hash160 ∧
    svc.cells.Holds .cursor run.position 0 t ∧ svc.cells.Holds .mismatch run.mismatch false t ∧ live t)
  · change At (do
      let batches ← IO.mkRef #[]
      let hash160 ← IO.mkRef #[]
      let receipts ← ScriptTrace.attach backend batches job projection prepared original concrete false
        (some hash160) profile jobs
      let replies ← batches.get
      let position ← IO.mkRef 0
      let mismatch ← IO.mkRef false
      let hashes ← hash160.get
      pure (Except.error (⟨receipts, replies, position, concrete, mismatch, profile.enabled, hashes⟩ :
        ScriptTrace.Capture)) : IO (Except ScriptTrace.Capture _)) u _
    apply (svc.cells.alloc .replies #[] u ready).bind
    intro batches v ⟨batchAt, ready, _⟩
    apply (svc.cells.alloc .events #[] v ready).bind
    intro hash160 w ⟨hashAt, ready, frame, _⟩
    apply (svc.attach backend owned batches hash160 w (frame _ _ _ batchAt) hashAt ready).bind
    intro receipts x ⟨rfl, batchAt, hashAt, ready⟩
    apply (svc.cells.read .replies batches svc.replies x batchAt ready).bind
    intro replies y ⟨rfl, ready, frame⟩
    have hashAt := frame _ _ _ hashAt
    apply (svc.cells.alloc .cursor 0 y ready).bind
    intro position z ⟨positionAt, ready, frame, _⟩
    have hashAt := frame _ _ _ hashAt
    apply (svc.cells.alloc .mismatch false z ready).bind
    intro mismatch a ⟨mismatchAt, ready, frame, _⟩
    apply (svc.cells.read .events hash160 svc.hash160 a (frame _ _ _ hashAt) ready).bind
    have positionAt := frame _ _ _ positionAt
    intro hashes b ⟨rfl, ready, frame⟩
    exact At.pure ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, frame _ _ _ positionAt, frame _ _ _ mismatchAt, ready⟩
  · intro run x ⟨rs, bs, mode, sha, hs, pos, mismatch, ready⟩
    exact (svc.retire backend owned x ready).weaken fun _ _ ⟨ready,frame⟩ =>
      ⟨rs, bs, mode, sha, hs, frame _ _ _ pos, frame _ _ _ mismatch, ready⟩

end Zcash.Runtime.NU8HistoricalCapture
