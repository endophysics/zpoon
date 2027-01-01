module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.Historical.WorkerWorld
public import Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Validation.Historical.Spec

@[expose] public section

namespace Zcash.Runtime.Historical.WorkerScriptCapture

open BranchProbe.WorkerReplay (At World)
open Lean Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView)
open ScriptExecution (admitted program selected spends version)
open ScriptDigest (TxView)

/-- The private channels allocated by capture and by each entered input. -/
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

/-- Distinct payload slots are disjoint; allocating a signing cell also
separates it from the resident HASH160 cell in the same slot. -/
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

structure DriveOutput where
  events : List VM.Event
  verdict : Except VM.Failure Unit
  signing : Array VM.Event
  replies : Array (List Batch.Reply)
  hash160 : Array VM.Event

abbrev DriveFact := Job → TxView → Nat → InputView → Output → DriveOutput → Prop

def origin (j : Job) : Json :=
  Json.mkObj [("rawSha256", .str j.rawSha256.displayHex), ("parent", .str j.parentHash.displayHex),
    ("profile", .str j.profileSha256), ("height", toJson j.height)]

/-- The drive law applies only to admitted inputs at their original positions. -/
def DriveApplication (live : World → Prop) (cells : HistoricalCaptureCells live)
    (job : Nat) (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (profile : ScriptLocal.Profile) (fact : DriveFact) (backend : ScriptBackend.Backend)
    (concrete localSha : Bool) : Prop :=
  ∀ (j : Job) tx, selected projection prepared j = some tx → admitted prepared tx = true →
    ∀ i wire coin out, (spends tx j.txIndex)[i]? = some wire → j.previousOutputs[i]? = some coin →
    fact j tx i wire coin out →
    ∀ (batches : ScriptTrace.Batches) (signing hash160 : IO.Ref (Array VM.Event)) rs hs s,
      signing ≠ hash160 → cells.Holds .replies batches rs s → cells.Holds .events signing #[] s →
      cells.Holds .events hash160 hs s → live s →
      At (ScriptTrace.drive (fun ordinal event => ScriptTrace.answer backend batches signing job
        j.txIndex tx j.previousOutputs i (origin j) ordinal event
        concrete localSha (some hash160) profile) (program tx i wire coin)) s
        (fun value t => value = (out.events, out.verdict) ∧ cells.Holds .replies batches (rs ++ out.replies) t ∧
          cells.Holds .events signing out.signing t ∧ cells.Holds .events hash160 (hs ++ out.hash160) t ∧ live t)

/-- An accepted row consumes both aligned input lists. If the VM rejects an
input, the failing input is retained and no later input is dispatched. -/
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

/-- Receipt order comes from the original list. Unselected rows and all rows
following a rejecting input retain their existing Script fields. -/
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

/-- Conditions on the original rows that capture copies verbatim. A reached
selected row is not a survivor, even when it has no inputs or rejects an input. -/
inductive ReceiptInventory.Survivors {fact projection prepared} (keep : Receipt → Prop) :
    ∀ {failed original enriched replies hashes},
      ReceiptInventory fact projection prepared failed original enriched replies hashes → Prop where
  | nil : Survivors keep (.nil (failed := failed))
  | skipped {original enriched replies hashes} {r : Receipt}
      {tail : ReceiptInventory fact projection prepared true original enriched replies hashes}
      (head : keep r) (rest : Survivors keep tail) : Survivors keep (.skipped (r := r) tail)
  | unselected {original enriched replies hashes} {r : Receipt}
      {tail : ReceiptInventory fact projection prepared false original enriched replies hashes}
      {chosen : ScriptExecution.selected projection prepared r.job = none}
      (head : keep r) (rest : Survivors keep tail) : Survivors keep (.unselected chosen tail)
  | selected {failed original enriched replies hashes} {r : Receipt} {tx rows rs hs}
      {tail : ReceiptInventory fact projection prepared failed original enriched replies hashes}
      {chosen : ScriptExecution.selected projection prepared r.job = some tx}
      {allowed : admitted prepared tx = true}
      {inputs : InputInventory fact r.job tx 0 (spends tx r.job.txIndex) r.job.previousOutputs rows rs hs failed}
      (rest : Survivors keep tail) : Survivors keep (.selected chosen allowed inputs tail)

abbrev ReceiptInventory.SurvivorsClean
    (inventory : ReceiptInventory fact projection prepared failed original enriched replies hashes) : Prop :=
  inventory.Survivors (fun r => r.scriptExecution = none)

/-- Substituting arbitrary prior Script attachments on replaced rows leaves
the fresh output, signing replies and HASH160 observations exactly unchanged. -/
theorem ReceiptInventory.replaceOriginalScripts
    {inventory : ReceiptInventory fact projection prepared failed original enriched replies hashes}
    (replace : Receipt → Option ScriptTranscript)
    (survivors : inventory.Survivors (fun r => r.scriptExecution = replace r)) :
    ReceiptInventory fact projection prepared failed
      (original.map (fun r => { r with scriptExecution := replace r })) enriched replies hashes := by
  induction survivors with
  | nil => exact .nil
  | @skipped _ _ _ _ r _ head _ ih =>
    have unchanged : { r with scriptExecution := replace r } = r := by rw [← head]
    simpa only [List.map_cons, unchanged] using ReceiptInventory.skipped (r := r) ih
  | @unselected _ _ _ _ r _ chosen head _ ih =>
    have unchanged : { r with scriptExecution := replace r } = r := by rw [← head]
    simpa only [List.map_cons, unchanged] using ReceiptInventory.unselected chosen ih
  | @selected _ _ _ _ _ r _ _ _ _ _ chosen allowed inputs _ ih =>
    exact .selected (r := { r with scriptExecution := replace r }) chosen allowed inputs ih

theorem ReceiptInventory.survivorsClean_of_clean
    (inventory : ReceiptInventory fact projection prepared failed original enriched replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none) : inventory.SurvivorsClean := by
  induction inventory with
  | nil => exact Survivors.nil
  | skipped _ ih => exact Survivors.skipped (clean _ (by simp)) (ih fun r hr => clean r (by simp [hr]))
  | unselected chosen _ ih =>
    exact Survivors.unselected (chosen := chosen) (clean _ (by simp)) (ih fun r hr => clean r (by simp [hr]))
  | selected chosen allowed inputs _ ih =>
    exact Survivors.selected (chosen := chosen) (allowed := allowed) (inputs := inputs)
      (ih fun r hr => clean r (by simp [hr]))

theorem ReceiptInventory.prependUnselected
    (inventory : ReceiptInventory fact projection prepared false original enriched replies hashes)
    (quiet : ∀ r ∈ leading, ScriptExecution.selected projection prepared r.job = none) :
    ReceiptInventory fact projection prepared false (leading ++ original) (leading ++ enriched) replies hashes := by
  induction leading with
  | nil => exact inventory
  | cons r rs ih =>
    exact .unselected (quiet r (by simp)) (ih fun row mem => quiet row (by simp [mem]))

theorem ReceiptInventory.SurvivorsClean.prependUnselected {leading : List Receipt}
    {inventory : ReceiptInventory fact projection prepared false original enriched replies hashes}
    (clean : inventory.SurvivorsClean)
    (quiet : ∀ r ∈ leading, ScriptExecution.selected projection prepared r.job = none)
    (prefixClean : ∀ r ∈ leading, r.scriptExecution = none) :
    (inventory.prependUnselected quiet).SurvivorsClean := by
  induction leading with
  | nil => exact clean
  | cons r rs ih =>
    exact Survivors.unselected (chosen := quiet r (by simp)) (prefixClean r (by simp))
      (ih (fun row mem => quiet row (by simp [mem])) (fun row mem => prefixClean row (by simp [mem])))

theorem InputInventory.coinbase
    (index : j.txIndex = 0) (coins : j.previousOutputs = []) :
    InputInventory fact j tx 0 (spends tx j.txIndex) j.previousOutputs [] #[] #[] false := by
  rw [index, coins]
  exact .nil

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

/-- The source fixes the ordered transcript and effects of each reached
input, independently of provider startup or any collector execution. -/
structure CaptureSource (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (original : List Receipt) (jobs : List Job) where
  fact : DriveFact
  receipts : List Receipt
  replies : Array (List Batch.Reply)
  hash160 : Array VM.Event
  originalOK : original.all (·.ok) = true
  orderedJobs : original.map (·.job) = jobs
  inventory : ReceiptInventory fact projection prepared false original receipts replies hash160

def CaptureSource.ofInventory {driveFact : DriveFact}
    {enriched : List Receipt} {batches : Array (List Batch.Reply)} {hashes : Array VM.Event}
    (native : ExactSuccessfulReceipts jobs original)
    (inventory : ReceiptInventory driveFact projection prepared false original enriched batches hashes) :
    CaptureSource projection prepared original jobs :=
  ⟨driveFact, enriched, batches, hashes, (ordered_successful native).1, (ordered_successful native).2, inventory⟩

theorem nonvacant_of_selected {r : Receipt}
    (member : r ∈ original) (chosen : selected projection prepared r.job = some tx) :
    ScriptTrace.vacantPlan projection prepared original = false := by
  cases plan : ScriptTrace.vacantPlan projection prepared original with
  | false => rfl
  | true =>
    have property := List.all_eq_true.mp plan r member
    simp [chosen] at property

/-- Services at actual entry worlds. Capture itself is not a service premise:
only provider startup/retirement, private cells, and the per-input drive are. -/
structure CaptureService (live : World → Prop) (path : String) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (original : List Receipt)
    (concrete localSha : Bool) (profile : ScriptLocal.Profile) (jobs : List Job)
    (source : CaptureSource projection prepared original jobs) where
  cells : HistoricalCaptureCells live
  owns : ScriptBackend.Backend → Prop
  start : ∀ s, live s → At (ScriptBackend.Backend.create path) s (fun backend t => owns backend ∧ live t)
  retire : ∀ backend, owns backend → ∀ s, live s →
    At backend.stop s (fun _ t => live t ∧ Preserves cells.Holds s t)
  drive : ∀ backend, owns backend →
    DriveApplication live cells job projection prepared profile source.fact backend concrete localSha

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
  simp only [EST.bind, instMonadFinallyEIO._aux_1, ran, done, EST.pure, EarlyReturn.runK]
  rfl

private theorem at_pure_eq {α β : Type} {v : α} {next : α → IO β} :
    ((pure v : IO α) >>= next) = next v := rfl

private theorem io_bind_assoc (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind, h]

private abbrev InputState := Bool × Array ScriptInput × Nat × List Output

private def inputTurn (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches)
    (job : Nat) (j : Job) (tx : TxView) (concrete localSha : Bool) (hash160 : IO.Ref (Array VM.Event))
    (profile : ScriptLocal.Profile) (wire : InputView) (st : InputState) : IO (ForInStep InputState) :=
  match Std.Stream.next? st.2.2.2 with
  | none => pure (.done (st.1, st.2.1, st.2.2.1, st.2.2.2))
  | some (coin, rest) =>
    if st.1 then pure (.done (st.1, st.2.1, st.2.2.1, rest))
    else do
      let signing ← IO.mkRef #[]
      let value ← ScriptTrace.drive (fun ordinal event =>
        ScriptTrace.answer backend batches signing job j.txIndex tx j.previousOutputs st.2.2.1
          (origin j) ordinal event concrete localSha (some hash160) profile)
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
    (job : Nat) (j : Job) (tx : TxView) (concrete localSha : Bool) (hash160 : IO.Ref (Array VM.Event))
    (profile : ScriptLocal.Profile) (wires : List InputView) (coins : List Output)
    (acc : Array ScriptInput) (i : Nat) (s : World) (hs : live s) :
    At (forIn wires (true, acc, i, coins) (inputTurn backend batches job j tx concrete localSha hash160 profile)) s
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
    {job projection prepared profile fact backend concrete localSha j tx i wires coins rows replies hashes failed}
    (drive : DriveApplication live cells job projection prepared profile fact backend concrete localSha)
    (chosen : selected projection prepared j = some tx) (admission : admitted prepared tx = true)
    (inventory : InputInventory fact j tx i wires coins rows replies hashes failed)
    (wireOrder : (spends tx j.txIndex).drop i = wires) (coinOrder : j.previousOutputs.drop i = coins)
    (batches : ScriptTrace.Batches) (hash160 : IO.Ref (Array VM.Event))
    (acc : Array ScriptInput) (rs : Array (List Batch.Reply)) (hs : Array VM.Event) (s : World)
    (batchAt : cells.Holds .replies batches rs s) (hashAt : cells.Holds .events hash160 hs s) (ready : live s) :
    At (forIn wires (false, acc, i, coins) (inputTurn backend batches job j tx concrete localSha hash160 profile)) s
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
    refine (input_stopped backend batches job j tx concrete localSha hash160 profile wires coins _ _ v
      (live := fun t => cells.Holds .replies batches (rs ++ out.replies) t ∧
        cells.Holds .events hash160 (hs ++ out.hash160) t ∧ live t)
      ⟨frame _ _ _ batchAt, frame _ _ _ hashAt, hv⟩).weaken ?_
    intro result t ⟨verdict, traces, effects⟩
    exact ⟨verdict, by rw [traces, Array.toList_push], effects⟩

private abbrev OriginRows (original : List Receipt) :=
  { rows : List Receipt // ScriptTrace.ReceiptOrigins original rows }

private abbrev ReceiptState (original : List Receipt) :=
  Option (OriginRows original) × ScriptTrace.ScriptRows original × Bool

private def receiptTurn (backend : ScriptBackend.Backend) (batches : ScriptTrace.Batches) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (original : List Receipt)
    (concrete localSha : Bool) (hash160 : IO.Ref (Array VM.Event)) (profile : ScriptLocal.Profile)
    (r : Receipt) (mem : r ∈ original) (st : ReceiptState original) : IO (ForInStep (ReceiptState original)) :=
  if st.2.2 then pure (.yield (none, st.2.1.push r mem r rfl, st.2.2))
  else
    match selected projection prepared r.job with
    | none => pure (.yield (none, st.2.1.push r mem r rfl, st.2.2))
    | some tx =>
      if admitted prepared tx then do
        let result ← forIn (spends tx r.job.txIndex) (st.2.2, #[], 0, Std.toStream r.job.previousOutputs)
          (inputTurn backend batches job r.job tx concrete localSha hash160 profile)
        pure (.yield (none, st.2.1.push r mem { r with
          scriptExecution := some ⟨r.job, version tx, tx.branch, result.2.1.toList⟩ } rfl, result.1))
      else pure (.done (some ⟨original, ScriptTrace.ReceiptOrigins.refl original⟩, st.2.1, st.2.2))

private theorem receipts_complete {live : World → Prop} {cells : HistoricalCaptureCells live}
    {job projection prepared profile fact backend concrete localSha receipts enriched replies hashes failed}
    (drive : DriveApplication live cells job projection prepared profile fact backend concrete localSha)
    (inventory : ReceiptInventory fact projection prepared failed receipts enriched replies hashes)
    (original : List Receipt) (inside : ∀ r ∈ receipts, r ∈ original)
    (batches : ScriptTrace.Batches) (hash160 : IO.Ref (Array VM.Event))
    (acc : ScriptTrace.ScriptRows original) (rs : Array (List Batch.Reply)) (hs : Array VM.Event) (s : World)
    (batchAt : cells.Holds .replies batches rs s) (hashAt : cells.Holds .events hash160 hs s) (ready : live s) :
    At (forIn' receipts (none, acc, failed) (fun r h =>
      receiptTurn backend batches job projection prepared original concrete localSha hash160 profile r (inside r h))) s
      (fun result t => result.1 = none ∧ result.2.1.val.toList = acc.val.toList ++ enriched ∧
        cells.Holds .replies batches (rs ++ replies) t ∧ cells.Holds .events hash160 (hs ++ hashes) t ∧ live t) := by
  induction inventory generalizing acc rs hs s with
  | nil =>
    simp only [List.forIn'_nil, List.append_nil, Array.append_empty]
    exact At.pure ⟨rfl, rfl, batchAt, hashAt, ready⟩
  | skipped _ ih =>
    simp only [List.forIn'_cons, receiptTurn, ↓reduceIte, at_pure_eq]
    apply (ih (fun r h => inside r (List.mem_cons_of_mem _ h)) _ rs hs s batchAt hashAt ready).weaken
    intro _ _ done
    simpa only [ScriptTrace.ScriptRows.push, Array.toList_push, List.append_assoc, List.singleton_append] using done
  | unselected chosen _ ih =>
    simp only [List.forIn'_cons, receiptTurn, chosen, Bool.false_eq_true, ↓reduceIte, at_pure_eq]
    apply (ih (fun r h => inside r (List.mem_cons_of_mem _ h)) _ rs hs s batchAt hashAt ready).weaken
    intro _ _ done
    simpa only [ScriptTrace.ScriptRows.push, Array.toList_push, List.append_assoc, List.singleton_append] using done
  | selected chosen admission inputs _ ih =>
    simp only [List.forIn'_cons, receiptTurn, chosen, admission, Bool.false_eq_true, ↓reduceIte, io_bind_assoc]
    apply (input_complete drive chosen admission inputs (by simp) (by simp)
      batches hash160 #[] rs hs s batchAt hashAt ready).bind
    intro result t ⟨rfl, inputRows, batchAt, hashAt, ready⟩
    simp only [List.nil_append] at inputRows
    simp only [inputRows, at_pure_eq]
    apply (ih (fun r h => inside r (List.mem_cons_of_mem _ h)) _ _ _ t batchAt hashAt ready).weaken
    intro _ _ done
    simpa only [ScriptTrace.ScriptRows.push, Array.toList_push, List.append_assoc, List.singleton_append,
      Array.append_assoc] using done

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

private theorem attach_complete
    (svc : CaptureService live path job projection prepared original concrete localSha profile jobs source)
    (backend : ScriptBackend.Backend) (own : svc.owns backend)
    (batches : ScriptTrace.Batches) (hash160 : IO.Ref (Array VM.Event)) (s : World)
    (batchAt : svc.cells.Holds .replies batches #[] s) (hashAt : svc.cells.Holds .events hash160 #[] s) (ready : live s) :
    At (ScriptTrace.attachWithOrigins backend batches job projection prepared original concrete localSha (some hash160) profile jobs) s
      (fun rows t => rows.val = source.receipts ∧ svc.cells.Holds .replies batches source.replies t ∧
        svc.cells.Holds .events hash160 source.hash160 t ∧ live t) := by
  unfold ScriptTrace.attachWithOrigins
  rw [source.originalOK, source.orderedJobs]
  simp only [BEq.rfl, Bool.true_and, ite_true]
  let empty : ScriptTrace.ScriptRows original := ⟨#[], by intro _ mem; cases mem⟩
  suffices run : At ((forIn' original (none, empty, false)
    (receiptTurn backend batches job projection prepared original concrete localSha hash160 profile)) >>= fun result =>
      match result.1 with | some rows => pure rows | none => pure ⟨result.2.1.val.toList, result.2.1.property⟩) s
      (fun rows t => rows.val = source.receipts ∧ svc.cells.Holds .replies batches source.replies t ∧
        svc.cells.Holds .events hash160 source.hash160 t ∧ live t) by
    dsimp only [empty] at run
    delta receiptTurn inputTurn origin at run
    refine Eq.mp (congrArg (fun act => At act s _) ?_) run
    congr 1
    funext result
    cases result.1 <;> rfl
  apply (receipts_complete (svc.drive backend own) source.inventory original (fun _ h => h)
    batches hash160 empty #[] #[] s batchAt hashAt ready).bind
  intro result t ⟨noneFound, exactRows, batchAt, hashAt, ready⟩
  simp only [empty, List.nil_append, Array.empty_append] at exactRows batchAt hashAt
  rw [noneFound]
  exact At.pure ⟨exactRows, batchAt, hashAt, ready⟩

/-- The actual nonvacant capture preserves its source-indexed receipt proof
and retires the same provider before returning its fresh replay cells. -/
theorem CaptureService.capture
    (svc : CaptureService live path job projection prepared original concrete localSha profile jobs source)
    (s : World) (ready : live s) (nonvacant : ScriptTrace.vacantPlan projection prepared original = false) :
    At (ScriptTrace.captureWithOrigins path job projection prepared original concrete localSha profile jobs) s
      (fun run t => run.val.receipts = source.receipts ∧ run.val.replies = source.replies ∧
        run.val.concrete = concrete ∧ run.val.localSha = (localSha || profile.enabled) ∧ run.val.hash160 = source.hash160 ∧
        svc.cells.Holds .cursor run.val.position 0 t ∧ svc.cells.Holds .mismatch run.val.mismatch false t ∧ live t) := by
  simp only [ScriptTrace.captureWithOrigins, nonvacant, Bool.false_eq_true, ↓reduceIte]
  apply (svc.start s ready).bind
  intro backend u ⟨owned, ready⟩
  apply at_finally_return (p := fun (run : { run : ScriptTrace.Capture // ScriptTrace.ReceiptOrigins original run.receipts }) t =>
    run.val.receipts = source.receipts ∧ run.val.replies = source.replies ∧
    run.val.concrete = concrete ∧ run.val.localSha = (localSha || profile.enabled) ∧ run.val.hash160 = source.hash160 ∧
    svc.cells.Holds .cursor run.val.position 0 t ∧ svc.cells.Holds .mismatch run.val.mismatch false t ∧ live t)
  · change At (do
      let batches ← IO.mkRef #[]
      let hash160 ← IO.mkRef #[]
      let enriched ← ScriptTrace.attachWithOrigins backend batches job projection prepared original concrete localSha
        (some hash160) profile jobs
      let replies ← batches.get
      let position ← IO.mkRef 0
      let mismatch ← IO.mkRef false
      let hashes ← hash160.get
      pure (Except.error (⟨⟨enriched.val, replies, position, concrete, mismatch, localSha || profile.enabled, hashes⟩,
        enriched.property⟩ : { run : ScriptTrace.Capture // ScriptTrace.ReceiptOrigins original run.receipts })) : IO (Except _ _)) u _
    apply (svc.cells.alloc .replies #[] u ready).bind
    intro batches v ⟨batchAt, ready, _⟩
    apply (svc.cells.alloc .events #[] v ready).bind
    intro hash160 w ⟨hashAt, ready, frame, _⟩
    apply (attach_complete svc backend owned batches hash160 w (frame _ _ _ batchAt) hashAt ready).bind
    intro enriched x ⟨rows, batchAt, hashAt, ready⟩
    apply (svc.cells.read .replies batches source.replies x batchAt ready).bind
    intro replies y ⟨rfl, ready, frame⟩
    have hashAt := frame _ _ _ hashAt
    apply (svc.cells.alloc .cursor 0 y ready).bind
    intro position z ⟨positionAt, ready, frame, _⟩
    have hashAt := frame _ _ _ hashAt
    apply (svc.cells.alloc .mismatch false z ready).bind
    intro mismatch a ⟨mismatchAt, ready, frame, _⟩
    apply (svc.cells.read .events hash160 source.hash160 a (frame _ _ _ hashAt) ready).bind
    have positionAt := frame _ _ _ positionAt
    intro hashes b ⟨rfl, ready, frame⟩
    exact At.pure ⟨_, rfl, rows, rfl, rfl, rfl, rfl, frame _ _ _ positionAt, frame _ _ _ mismatchAt, ready⟩
  · intro run x ⟨rows, replies, mode, sha, hashes, pos, mismatch, ready⟩
    exact (svc.retire backend owned x ready).weaken fun _ _ ⟨ready, frame⟩ =>
      ⟨rows, replies, mode, sha, hashes, frame _ _ _ pos, frame _ _ _ mismatch, ready⟩

end Zcash.Runtime.Historical.WorkerScriptCapture
