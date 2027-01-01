module

public import Zcash.Experimental.NU8.Acceptance.State
public import Zcash.Experimental.NU8.ShieldedState.InventoryExec
public import Zcash.Experimental.NU8.Coins.InventoryExec
public import Zcash.Pools.Orchard.NoteTree.Proofs
public import Zcash.Commitments.History.CacheExec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.State

open Zcash.Types Zcash.Validation.Historical
open Zcash.Experimental.NU8

/-- Source-visible parameters; sizes are cardinalities or frontier bytes, not
assumptions that a persistent map operation or a state copy takes unit time. -/
structure PoolParameters where
  anchors : Nat
  nullifiers : Nat
  frontierBytes : Nat
  anchorQueries : Nat
  nullifierKeys : Nat
  commitmentSites : Nat
  deriving Repr

def poolParameters (s : Acceptance.State) (rows : List ShieldedState.Events)
    (p : ShieldedState.Pool) : PoolParameters :=
  let parent := match p with
    | .sapling => s.sapling
    | .orchard => s.orchard
    | .ironwood => s.ironwood
  ⟨parent.anchors.size, parent.nullifiers.size, parent.current.frontier.size,
    (ShieldedState.anchors p rows).length,
    (ShieldedState.Inventory.keys p rows).length,
    (ShieldedState.commitments p rows).length⟩

/-- Parent entries are the supplied original retained entries, before loading
and checking them. The other fields are independently selected from the parent
and ordered candidate effects, including malformed candidates. -/
structure Parameters where
  parentEntries : Nat
  retainedHeaders : Nat
  retainedPrefix : Nat
  historyPeaks : Nat
  historyExpectedPeaks : Nat
  historyPeakBytes : Nat
  rows : Nat
  sapling : PoolParameters
  orchard : PoolParameters
  ironwood : PoolParameters
  deriving Repr

def parameters (s : Acceptance.State) (rows : List ShieldedState.Events) : Parameters :=
  ⟨s.entries.length, s.headers.size, s.prefix.size,
    (s.history.map fun h => h.peaks.size).getD 0,
    (s.history.map fun h => (Zcash.Commitments.History.peakLayout h.leafCount).length).getD 0,
    (s.history.map fun h => h.peaks.foldl (fun n p => n + p.entry.size) 0).getD 0,
    rows.length, poolParameters s rows .sapling,
    poolParameters s rows .orchard, poolParameters s rows .ironwood⟩

/-- Counts actual map operations, including the final failed lookup. The result
is kept, so the instrumentation does not turn a rejected prefix into success. -/
structure InsertRun where
  result : Option HashSet
  lookups : Nat
  inserts : Nat

def insertRun (table : HashSet) : List Hash32 → InsertRun
  | [] => ⟨some table, 0, 0⟩
  | key :: keys =>
    if (table[key]?).isSome then ⟨none, 1, 0⟩
    else
      let rest := insertRun (table.insert key key) keys
      ⟨rest.result, rest.lookups + 1, rest.inserts + 1⟩

/-- The measured execution returns exactly the production inventory result,
even when a duplicate stops the walk. -/
theorem insertRun_result (table : HashSet) (keys : List Hash32) :
    (insertRun table keys).result = ShieldedState.Inventory.insertFresh table keys := by
  induction keys generalizing table with
  | nil => rfl
  | cons key keys ih =>
    simp only [insertRun, ShieldedState.Inventory.insertFresh]
    split <;> simp_all

/-- Input length bounds *performed* probes and insertions for all prefixes,
not just successful inventories. -/
theorem insertRun_bounds (table : HashSet) (keys : List Hash32) :
    (insertRun table keys).lookups ≤ keys.length ∧
    (insertRun table keys).inserts ≤ keys.length := by
  induction keys generalizing table with
  | nil => simp [insertRun]
  | cons key keys ih =>
    simp only [insertRun, List.length_cons]
    split
    · simp
    · have h := ih (table.insert key key)
      simp only at h ⊢
      omega

/-- Anchor membership uses the unchanged parent and short-circuits on the
first absent key; `lookups` includes that failing lookup. -/
structure AnchorRun where
  result : Bool
  lookups : Nat

def anchorRun (parent : NotePoolState) : List Hash32 → AnchorRun
  | [] => ⟨true, 0⟩
  | key :: keys =>
    if (parent.anchors[key]?).isSome then
      let rest := anchorRun parent keys
      ⟨rest.result, rest.lookups + 1⟩
    else ⟨false, 1⟩

theorem anchorRun_result (parent : NotePoolState) (keys : List Hash32) :
    (anchorRun parent keys).result = ShieldedState.Inventory.checkAnchors parent keys := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    simp only [ShieldedState.Inventory.checkAnchors] at ih
    simp only [anchorRun, ShieldedState.Inventory.checkAnchors, List.all_cons]
    split <;> simp_all

theorem anchorRun_bound (parent : NotePoolState) (keys : List Hash32) :
    (anchorRun parent keys).lookups ≤ keys.length := by
  induction keys with
  | nil => simp [anchorRun]
  | cons key keys ih =>
    simp only [anchorRun, List.length_cons]
    split
    · change (anchorRun parent keys).lookups + 1 ≤ keys.length + 1
      omega
    · simp

/-- Parent loading first validates entries in list order and checks duplicate
keys on unwinding. An invalid suffix therefore prevents all earlier map
insertions; a duplicate can likewise stop the unwinding early. -/
structure LoadRun where
  result : Except Coins.ResolverError Coins.Table
  visits : Nat
  lookups : Nat
  inserts : Nat

def loadRun (co : Zcash.Network.Historical.Consensus) (cut : Fees.Cut) :
    List (Zcash.Types.OutPoint × Coins.Coin) → LoadRun
  | [] => ⟨.ok ∅, 0, 0, 0⟩
  | (key, coin) :: entries =>
    if Coins.LocalEntry co cut key coin then
      let rest := loadRun co cut entries
      match rest.result with
      | .error e => ⟨.error e, rest.visits + 1, rest.lookups, rest.inserts⟩
      | .ok table =>
        if table[key]? = none then
          ⟨.ok (table.insert key coin), rest.visits + 1, rest.lookups + 1, rest.inserts + 1⟩
        else ⟨.error .parent, rest.visits + 1, rest.lookups + 1, rest.inserts⟩
    else ⟨.error .parent, 1, 0, 0⟩

theorem loadRun_result (co : Zcash.Network.Historical.Consensus) (cut : Fees.Cut)
    (entries : List (Zcash.Types.OutPoint × Coins.Coin)) :
    (loadRun co cut entries).result = Coins.load co cut entries := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    rcases entry with ⟨key, coin⟩
    simp only [loadRun, Coins.load]
    split
    · rw [← ih]
      cases (loadRun co cut entries).result with
      | error e => rfl
      | ok table =>
        simp only [bind, Except.bind]
        split <;> rfl
    · rfl

theorem loadRun_bounds (co : Zcash.Network.Historical.Consensus) (cut : Fees.Cut)
    (entries : List (Zcash.Types.OutPoint × Coins.Coin)) :
    (loadRun co cut entries).visits ≤ entries.length ∧
    (loadRun co cut entries).lookups ≤ entries.length ∧
    (loadRun co cut entries).inserts ≤ entries.length := by
  induction entries with
  | nil => simp [loadRun]
  | cons entry entries ih =>
    rcases entry with ⟨key, coin⟩
    simp only [loadRun, List.length_cons]
    split
    · split
      · simp only at ih ⊢
        omega
      · split <;> simp only at ih ⊢ <;> omega
    · simp

/-- Ordered UTXO consumption. The null-point guard precedes lookup; a
missing coin, a kind mismatch, or an immature coin is a counted failing
prefix, and erasure is counted only after all guards pass. -/
structure ConsumeRun where
  result : Except Coins.ResolverError (Coins.Table × List Coins.Coin)
  visits : Nat
  lookups : Nat
  erases : Nat

def consumeRun (co : Zcash.Network.Historical.Consensus) (h tx : Nat) :
    Nat → Coins.Table → List Coins.Input → ConsumeRun
  | _, table, [] => ⟨.ok (table, []), 0, 0, 0⟩
  | index, table, input :: inputs =>
    if input.point.isNull = false then
      match table[input.point]? with
      | none => ⟨.error (.rule (.input tx index .missing)), 1, 1, 0⟩
      | some coin =>
        if Coins.Matched input coin then
          if coin.coinbase = false ∨ coin.created + co.subsidy.coinbaseMaturity ≤ h then
            let rest := consumeRun co h tx (index + 1) (table.erase input.point) inputs
            ⟨rest.result.map (fun (t, cs) => (t, coin :: cs)),
              rest.visits + 1, rest.lookups + 1, rest.erases + 1⟩
          else ⟨.error (.rule (.input tx index .immature)), 1, 1, 0⟩
        else ⟨.error (.rule (.input tx index .kind)), 1, 1, 0⟩
    else ⟨.error (.rule (.input tx index .null)), 1, 0, 0⟩

theorem consumeRun_result (co : Zcash.Network.Historical.Consensus) (h tx index : Nat)
    (table : Coins.Table) (inputs : List Coins.Input) :
    (consumeRun co h tx index table inputs).result = Coins.consume co h tx index table inputs := by
  induction inputs generalizing index table with
  | nil => rfl
  | cons input inputs ih =>
    by_cases nonnull : input.point.isNull = false
    · cases found : table[input.point]? with
      | none =>
        simp [consumeRun, Coins.consume, Fees.enforce, Fees.need, nonnull, found,
          bind, Except.bind]
      | some coin =>
        by_cases matched : Coins.Matched input coin
        · by_cases mature : coin.coinbase = false ∨ coin.created + co.subsidy.coinbaseMaturity ≤ h
          · simp only [consumeRun, Coins.consume, Fees.enforce, Fees.need, nonnull, found,
              matched, mature]
            rw [ih]
            cases Coins.consume co h tx (index + 1) (table.erase input.point) inputs <;>
              simp [bind, Except.bind, Except.map, pure, Except.pure, matched, mature]
          · simp [consumeRun, Coins.consume, Fees.enforce, Fees.need, nonnull, found,
              matched, mature, bind, Except.bind]
        · simp [consumeRun, Coins.consume, Fees.enforce, Fees.need, nonnull, found,
            matched, bind, Except.bind]
    · simp [consumeRun, Coins.consume, Fees.enforce, nonnull, bind, Except.bind]

theorem consumeRun_bounds (co : Zcash.Network.Historical.Consensus) (h tx index : Nat)
    (table : Coins.Table) (inputs : List Coins.Input) :
    (consumeRun co h tx index table inputs).visits ≤ inputs.length ∧
    (consumeRun co h tx index table inputs).lookups ≤ inputs.length ∧
    (consumeRun co h tx index table inputs).erases ≤ inputs.length := by
  induction inputs generalizing index table with
  | nil => simp [consumeRun]
  | cons input inputs ih =>
    simp only [consumeRun, List.length_cons]
    split
    · split
      · simp
      · split
        · split
          · have bound := ih (index + 1) (table.erase input.point)
            simp only at bound ⊢
            omega
          · simp
        · simp
    · simp

/-- Instrumented output installation, including skipped outputs and the
out-of-range failure before insertion. No output after that failure is visited. -/
structure InstallRun where
  result : Except Coins.ResolverError Coins.Table
  visits : Nat
  inserts : Nat

def installRun (h : Nat) (f : Coins.Frame) :
    Nat → List Coins.Payload → Coins.Table → InstallRun
  | _, [], table => ⟨.ok table, 0, 0⟩
  | i, output :: outputs, table =>
    if Coins.Eligible output then
      if fits : i < UInt32.size then
        let coin := Coins.coinAt h f (.ofNatLT i fits) output
        let rest := installRun h f (i + 1) outputs (table.insert coin.point coin)
        ⟨rest.result, rest.visits + 1, rest.inserts + 1⟩
      else ⟨.error (.rule (.output f.request.ordinal (some i))), 1, 0⟩
    else
      let rest := installRun h f (i + 1) outputs table
      ⟨rest.result, rest.visits + 1, rest.inserts⟩

theorem installRun_result (h : Nat) (f : Coins.Frame) (i : Nat)
    (outputs : List Coins.Payload) (table : Coins.Table) :
    (installRun h f i outputs table).result = Coins.install h f i outputs table := by
  induction outputs generalizing i table with
  | nil => rfl
  | cons output outputs ih =>
    simp only [installRun, Coins.install]
    split
    · split <;> simp_all
    · simp_all

theorem installRun_bounds (h : Nat) (f : Coins.Frame) (i : Nat)
    (outputs : List Coins.Payload) (table : Coins.Table) :
    (installRun h f i outputs table).visits ≤ outputs.length ∧
    (installRun h f i outputs table).inserts ≤ outputs.length := by
  induction outputs generalizing i table with
  | nil => simp [installRun]
  | cons output outputs ih =>
    simp only [installRun, List.length_cons]
    split
    · split
      · rename_i fits
        let coin := Coins.coinAt h f (.ofNatLT i fits) output
        have bound := ih (i + 1) (table.insert coin.point coin)
        dsimp only [coin] at bound
        simp only at bound ⊢
        omega
      · simp
    · have bound := ih (i + 1) table
      simp only at bound ⊢
      omega

/-- Per-frame work parameters use the same materialized inputs and outputs as
the production owner, rather than a candidate-supplied count. Materialization
itself and payload bytes require separate accounting. -/
def frameSlots (f : Coins.Frame) : Nat × Nat :=
  (f.inputs.length, f.outputs.length)

/-- Parent load needs at most one duplicate lookup and insertion per retained
entry; a transaction's consumption and installation use at most two map
operations per input and one insertion per output. These slots do not include
the collision-identity maps, script bytes, or comparison costs. The individual
operation ceilings are `loadRun_bounds`, `consumeRun_bounds`, and
`installRun_bounds`; composition across a walk is not asserted here. -/
def coinMapOperations (parentEntries : Nat) (frames : List Coins.Frame) : Nat :=
  2 * parentEntries +
    frames.foldl (fun n f => n + 2 * f.inputs.length + f.outputs.length) 0

/-- Meter the checked history-cache import, including a missing array element
or a malformed entry. Layout is generated by the owner from the retained
history leaf count; surplus supplied entries are rejected without visiting
them. The count is entry visits, not node decoding bytes or hash calls. -/
structure PeakReadRun where
  result : Except Zcash.Commitments.History.Error (List Zcash.Commitments.History.Peak)
  visits : Nat

def readPeaksRun (format : Zcash.Commitments.History.Format) (start : Nat)
    (entries : Array Zcash.Commitments.Historical.HistoryPeak) :
    List Zcash.Commitments.History.PeakLayout → Nat → PeakReadRun
  | [], index =>
    ⟨if index = entries.size then .ok [] else .error .geometry, 0⟩
  | layout :: layouts, index =>
    match entries[index]? with
    | none => ⟨.error .geometry, 1⟩
    | some wire =>
      match Zcash.Commitments.History.Cache.readPeak format start layout wire with
      | .error e => ⟨.error e, 1⟩
      | .ok peak =>
        let rest := readPeaksRun format start entries layouts (index + 1)
        ⟨rest.result.map (peak :: ·), rest.visits + 1⟩

theorem readPeaksRun_result (format : Zcash.Commitments.History.Format) (start : Nat)
    (entries : Array Zcash.Commitments.Historical.HistoryPeak)
    (layouts : List Zcash.Commitments.History.PeakLayout) (index : Nat) :
    (readPeaksRun format start entries layouts index).result =
      Zcash.Commitments.History.Cache.readPeaks format start entries layouts index := by
  induction layouts generalizing index with
  | nil => rfl
  | cons layout layouts ih =>
    cases entry : entries[index]? with
    | none => simp [readPeaksRun, Zcash.Commitments.History.Cache.readPeaks, entry]
    | some wire =>
      cases peak : Zcash.Commitments.History.Cache.readPeak format start layout wire with
      | error e =>
        simp only [readPeaksRun, Zcash.Commitments.History.Cache.readPeaks, entry, peak]
        rfl
      | ok p =>
        simp only [readPeaksRun, Zcash.Commitments.History.Cache.readPeaks, entry, peak]
        rw [ih]
        cases Zcash.Commitments.History.Cache.readPeaks format start entries layouts (index + 1) <;> rfl

theorem readPeaksRun_bound (format : Zcash.Commitments.History.Format) (start : Nat)
    (entries : Array Zcash.Commitments.Historical.HistoryPeak)
    (layouts : List Zcash.Commitments.History.PeakLayout) (index : Nat) :
    (readPeaksRun format start entries layouts index).visits ≤ layouts.length := by
  induction layouts generalizing index with
  | nil => simp [readPeaksRun]
  | cons layout layouts ih =>
    simp only [readPeaksRun, List.length_cons]
    split
    · simp
    · split
      · simp
      · have bound := ih (index + 1)
        simp only at bound ⊢
        omega

/-- Independent selector for the maximum number of ordered inventory-map
operations in all three pools. Registration is one insertion per pool after
successful tree construction. This does not price map comparisons or copying. -/
def inventoryOperations (p : Parameters) : Nat :=
  p.sapling.anchorQueries + p.orchard.anchorQueries + p.ironwood.anchorQueries +
  2 * (p.sapling.nullifierKeys + p.orchard.nullifierKeys + p.ironwood.nullifierKeys) + 3

/-- Sum of the separate empty-root, parent-root, append, and next-root
generic-plan ceilings. In a no-append case the production next-root is skipped.
This is a numerical selector, not yet a theorem about an entire tree build. -/
def treeCompressions (depth leaves : Nat) : Nat := depth + depth + leaves * depth + depth

/-- These bounds are on the actual generic append plan for every frontier,
including full frontiers and the empty or invalid-capacity cases. -/
theorem append_compressions {α ρ : Type} {d : Nat}
    (merge : Fin d → α → α → α) (role : Nat → ρ)
    (tree : Zcash.Pools.Orchard.NoteTree.Frontier α d) (leaves : List α) :
    Zcash.Pools.Orchard.NoteTree.Plan.cost merge
      (Zcash.Pools.Orchard.NoteTree.appendMany role tree leaves) ≤ leaves.length * d :=
  Zcash.Pools.Orchard.NoteTree.appendMany_cost merge role tree leaves

end Zcash.Experimental.NU8.Resources.State
