module

public import Zcash.Experimental.NU8.Resources.State

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkCoins

open Zcash.Experimental.NU8 Zcash.Types Zcash.Network.Historical

/-- Logical operations only: a map operation is not a constant-time claim.
`identities` includes each reached membership probe and successful insertion. -/
structure Counts where
  occurrences : Nat := 0
  reads : Nat := 0
  identities : Nat := 0
  visits : Nat := 0
  coinOps : Nat := 0
  deriving Repr

def Counts.add (a b : Counts) : Counts :=
  ⟨a.occurrences + b.occurrences, a.reads + b.reads,
   a.identities + b.identities, a.visits + b.visits, a.coinOps + b.coinOps⟩

structure Run where
  result : Except Coins.ResolverError (List Coins.Resolved × Coins.Table)
  counts : Counts

def measured (co : Consensus) (h : Nat) (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame)
    (parent : Coins.Ids) : Nat → Coins.Ids → Coins.Table → List Coins.Occurrence → Run
  | _, _, t, [] => ⟨.ok ([], t), {}⟩
  | i, seen, t, x :: xs =>
    if x.ordinal ≠ i then ⟨.error (.order i x.ordinal), ⟨1, 0, 0, 0, 0⟩⟩
    else match read x with
    | .error e => ⟨.error (.frame i e), ⟨1, 1, 0, 0, 0⟩⟩
    | .ok f =>
      if f.txid ∈ seen then ⟨.error (.rule (.transaction i .duplicate)), ⟨1, 1, 1, 0, 0⟩⟩
      else if f.txid ∈ parent then ⟨.error (.rule (.transaction i .overwrite)), ⟨1, 1, 2, 0, 0⟩⟩
      else if ¬ Coins.Shape i f then ⟨.error (.rule (.transaction i .shape)), ⟨1, 1, 2, 0, 0⟩⟩
      else if ¬ Coins.OutputDomain co f then ⟨.error (.rule (.output i none)), ⟨1, 1, 2, 0, 0⟩⟩
      else
        let c := State.consumeRun co h i 0 t f.inputs
        let base : Counts := ⟨1, 1, 2, c.visits, c.lookups + c.erases⟩
        match c.result with
        | .error e => ⟨.error e, base⟩
        | .ok (mid, cs) =>
          let r : Coins.Resolved := ⟨f, cs⟩
          if ¬ Coins.SpendPolicy co r then ⟨.error (.rule (.transaction i .coinbaseSpend)), base⟩
          else
            let ins := State.installRun h f 0 f.outputs mid
            let done := base.add ⟨0, 0, 0, ins.visits, ins.inserts⟩
            match ins.result with
            | .error e => ⟨.error e, done⟩
            | .ok next =>
              let rest := measured co h read parent (i + 1) (seen.insert f.txid) next xs
              ⟨rest.result.map (fun (rs, u) => (r :: rs, u)),
                done.add (Counts.add ⟨0, 0, 1, 0, 0⟩ rest.counts)⟩

/-- The measured run erases to the production walk, including failed prefixes. -/
theorem measured_result (co : Consensus) (h : Nat)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (xs : List Coins.Occurrence) :
    (measured co h read parent i seen t xs).result = Coins.walk co h read parent i seen t xs := by
  induction xs generalizing i seen t with
  | nil => rfl
  | cons x xs ih =>
    simp only [Coins.walk]
    by_cases ord : x.ordinal = i
    · cases hr : read x with
      | error e => simp [measured, Fees.enforce, ord, hr, bind, Except.bind, Except.mapError]
      | ok f =>
        simp only [hr, Except.mapError]
        by_cases seen' : f.txid ∈ seen
        · simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', bind, Except.bind]
        · by_cases parent' : f.txid ∈ parent
          · simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent', bind, Except.bind]
          · by_cases shape : Coins.Shape i f
            · by_cases output : Coins.OutputDomain co f
              · cases hc : (State.consumeRun co h i 0 t f.inputs).result with
                | error e =>
                  have hc' := State.consumeRun_result co h i 0 t f.inputs
                  simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent', shape,
                    output, hc, ← hc', bind, Except.bind]
                | ok pair =>
                  rcases pair with ⟨mid, cs⟩
                  have hc' := State.consumeRun_result co h i 0 t f.inputs
                  by_cases policy : Coins.SpendPolicy co ⟨f, cs⟩
                  · cases hi : (State.installRun h f 0 f.outputs mid).result with
                    | error e =>
                      have hi' := State.installRun_result h f 0 f.outputs mid
                      simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent', shape,
                        output, hc, ← hc', policy, hi, ← hi', bind, Except.bind]
                    | ok next =>
                      have hi' := State.installRun_result h f 0 f.outputs mid
                      simp only [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent',
                        shape, output, hc, ← hc', policy, hi, ← hi', ite_true, ite_false,
                        not_false_eq_true, not_true_eq_false, bind, Except.bind]
                      rw [ih]
                      cases Coins.walk co h read parent (i + 1) (seen.insert f.txid) next xs <;>
                        simp [Except.map, pure, Except.pure]
                  · simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent', shape,
                      output, hc, ← hc', policy, bind, Except.bind]
              · simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent', shape,
                  output, bind, Except.bind]
            · simp [measured, Coins.walk, Fees.enforce, ord, hr, seen', parent', shape,
                bind, Except.bind]
    · simp [measured, Coins.walk, Fees.enforce, ord, bind, Except.bind]

theorem empty_walk (co : Consensus) (h : Nat)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) :
    (measured co h read parent i seen t []).result = .ok ([], t) ∧
    (measured co h read parent i seen t []).counts.coinOps = 0 := by
  simp [measured]

/-- Duplicate and parent-overwrite refusals are distinct reached prefixes. -/
theorem duplicate_prefix (co : Consensus) (h : Nat)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (x : Coins.Occurrence)
    (xs : List Coins.Occurrence) (f : Coins.Frame)
    (ordinal : x.ordinal = i) (source : read x = .ok f) (duplicate : f.txid ∈ seen) :
    (measured co h read parent i seen t (x :: xs)).result = .error (.rule (.transaction i .duplicate)) ∧
    (measured co h read parent i seen t (x :: xs)).counts.identities = 1 ∧
    (measured co h read parent i seen t (x :: xs)).counts.coinOps = 0 := by
  simp [measured, ordinal, source, duplicate]

theorem overwrite_prefix (co : Consensus) (h : Nat)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (x : Coins.Occurrence)
    (xs : List Coins.Occurrence) (f : Coins.Frame)
    (ordinal : x.ordinal = i) (source : read x = .ok f)
    (fresh : f.txid ∉ seen) (overwrite : f.txid ∈ parent) :
    (measured co h read parent i seen t (x :: xs)).result = .error (.rule (.transaction i .overwrite)) ∧
    (measured co h read parent i seen t (x :: xs)).counts.identities = 2 ∧
    (measured co h read parent i seen t (x :: xs)).counts.coinOps = 0 := by
  simp [measured, ordinal, source, fresh, overwrite]

/-- Source-list traversal for one `Frame.inputs` materialization. -/
def inputSourceSlots (f : Coins.Frame) : Nat :=
  match f.body with
  | .old b => if b.coinbase then 0 else b.inputs.length
  | .modern v _ =>
    match v.transparent with
    | none => 0
    | some t => t.body.effects.inputs.length + t.body.effects.pqInputs.length

/-- Source-list traversal for one `Frame.outputs` materialization. -/
def outputSourceSlots (f : Coins.Frame) : Nat :=
  match f.body with
  | .old b => b.outputs.length
  | .modern v _ =>
    match v.transparent with
    | none => 0
    | some t => t.body.effects.outputs.length + t.body.effects.pqOutputs.length

theorem inputSourceSlots_eq (f : Coins.Frame) : inputSourceSlots f = f.inputs.length := by
  cases f with
  | mk request txid body =>
    cases body with
    | old b => by_cases h : b.coinbase <;> simp [inputSourceSlots, Coins.Frame.inputs, h]
    | modern v roots =>
      cases h : v.transparent <;>
        simp [inputSourceSlots, Coins.Frame.inputs, Coins.modernInputs, h]

theorem outputSourceSlots_eq (f : Coins.Frame) : outputSourceSlots f = f.outputs.length := by
  cases f with
  | mk request txid body =>
    cases body with
    | old b => simp [outputSourceSlots, Coins.Frame.outputs]
    | modern v roots =>
      cases h : v.transparent <;>
        simp [outputSourceSlots, Coins.Frame.outputs, Coins.modernOutputs, h]

/-- Source-selected slots include every readable occurrence, regardless of
whether the walk reaches it or whether a preceding guard fails. -/
def slots (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) :
    List Coins.Occurrence → Nat
  | [] => 0
  | x :: xs =>
    (match read x with
     | .error _ => 0
     | .ok f => 2 * f.inputs.length + f.outputs.length) + slots read xs

/-- Per-pass bounds include the failing lookup and both collision-identity
probes. `visits` covers consume/install slots, not the work of extracting a
frame or evaluating its guards. -/
theorem measured_bounds (co : Consensus) (h : Nat)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (xs : List Coins.Occurrence) :
    let n := (measured co h read parent i seen t xs).counts
    n.occurrences ≤ xs.length ∧ n.reads ≤ xs.length ∧
    n.identities ≤ 3 * xs.length ∧ n.visits ≤ slots read xs ∧
    n.coinOps ≤ slots read xs := by
  induction xs generalizing i seen t with
  | nil => simp [measured, slots]
  | cons x xs ih =>
    simp only [measured, slots, List.length_cons]
    split
    · split <;> simp_all
    · split
      · simp_all
      · rename_i f hr
        have cb := State.consumeRun_bounds co h i 0 t f.inputs
        have budget : f.inputs.length + f.inputs.length + f.outputs.length ≤
            2 * f.inputs.length + f.outputs.length := by omega
        split
        · simp_all <;> omega
        · split
          · simp_all <;> omega
          · split
            · simp_all <;> omega
            · split
              · simp_all <;> omega
              · split
                · change 1 ≤ xs.length + 1 ∧ 1 ≤ xs.length + 1 ∧
                    2 ≤ 3 * (xs.length + 1) ∧
                    (State.consumeRun co h i 0 t f.inputs).visits ≤ 2 * f.inputs.length + f.outputs.length + slots read xs ∧
                    (State.consumeRun co h i 0 t f.inputs).lookups + (State.consumeRun co h i 0 t f.inputs).erases ≤
                      2 * f.inputs.length + f.outputs.length + slots read xs
                  omega
                · rename_i mid cs hc
                  split
                  · change 1 ≤ xs.length + 1 ∧ 1 ≤ xs.length + 1 ∧
                      2 ≤ 3 * (xs.length + 1) ∧
                      (State.consumeRun co h i 0 t f.inputs).visits ≤ 2 * f.inputs.length + f.outputs.length + slots read xs ∧
                      (State.consumeRun co h i 0 t f.inputs).lookups + (State.consumeRun co h i 0 t f.inputs).erases ≤
                        2 * f.inputs.length + f.outputs.length + slots read xs
                    omega
                  · have ib := State.installRun_bounds h f 0 f.outputs mid
                    split
                    · change 1 ≤ xs.length + 1 ∧ 1 ≤ xs.length + 1 ∧
                        2 ≤ 3 * (xs.length + 1) ∧
                        (State.consumeRun co h i 0 t f.inputs).visits + (State.installRun h f 0 f.outputs mid).visits ≤
                          2 * f.inputs.length + f.outputs.length + slots read xs ∧
                        (State.consumeRun co h i 0 t f.inputs).lookups + (State.consumeRun co h i 0 t f.inputs).erases +
                          (State.installRun h f 0 f.outputs mid).inserts ≤ 2 * f.inputs.length + f.outputs.length + slots read xs
                      omega
                    · rename_i next hn
                      have ⟨ta, tb, tc, td, te⟩ := ih (i + 1) (seen.insert f.txid) next
                      simp only [Counts.add, Nat.zero_add, Nat.add_zero]
                      change 1 + (measured co h read parent (i + 1) (seen.insert f.txid) next xs).counts.occurrences ≤ xs.length + 1 ∧
                        1 + (measured co h read parent (i + 1) (seen.insert f.txid) next xs).counts.reads ≤ xs.length + 1 ∧
                        2 + (1 + (measured co h read parent (i + 1) (seen.insert f.txid) next xs).counts.identities) ≤ 3 * (xs.length + 1) ∧
                        (State.consumeRun co h i 0 t f.inputs).visits + (State.installRun h f 0 f.outputs mid).visits +
                          (measured co h read parent (i + 1) (seen.insert f.txid) next xs).counts.visits ≤
                            2 * f.inputs.length + f.outputs.length + slots read xs ∧
                        (State.consumeRun co h i 0 t f.inputs).lookups + (State.consumeRun co h i 0 t f.inputs).erases +
                          (State.installRun h f 0 f.outputs mid).inserts +
                          (measured co h read parent (i + 1) (seen.insert f.txid) next xs).counts.coinOps ≤
                            2 * f.inputs.length + f.outputs.length + slots read xs
                      omega

/-- Parent-table loading and the walk are separate passes. This bound sums
their actual map probes, removals and insertions, including failed prefixes. -/
theorem load_walk_coin_bound (co : Consensus) (cut : Fees.Cut) (h : Nat)
    (entries : List (OutPoint × Coins.Coin))
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (xs : List Coins.Occurrence) :
    let l := State.loadRun co cut entries
    l.lookups + l.inserts + (measured co h read parent i seen t xs).counts.coinOps ≤
      2 * entries.length + slots read xs := by
  have a := State.loadRun_bounds co cut entries
  have b := measured_bounds co h read parent i seen t xs
  simp only at a b ⊢
  omega

/-- The stateful inventory portion of `Coins.analyze`, after its funding and
epoch guards. The identity set is the production set of original parent
creator IDs, not the set of coins remaining after consumption. -/
def loaded (co : Consensus) (cut : Fees.Cut) (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame)
    (parent : Coins.Parent) (xs : List Coins.Occurrence) : Run :=
  let l := State.loadRun co cut parent.entries
  match l.result with
  | .error e => ⟨.error e, ⟨0, 0, 0, l.visits, l.lookups + l.inserts⟩⟩
  | .ok t =>
    let w := measured co cut.height read (Coins.retainedIds parent) 0 ∅ t xs
    ⟨w.result, Counts.add ⟨0, 0, 0, l.visits, l.lookups + l.inserts⟩ w.counts⟩

theorem loaded_result (co : Consensus) (cut : Fees.Cut)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame)
    (parent : Coins.Parent) (xs : List Coins.Occurrence) :
    (loaded co cut read parent xs).result =
      (do let t ← Coins.load co cut parent.entries
          Coins.walk co cut.height read (Coins.retainedIds parent) 0 ∅ t xs) := by
  simp only [loaded, ← State.loadRun_result]
  cases (State.loadRun co cut parent.entries).result with
  | error e => simp [bind, Except.bind]
  | ok t =>
    simp only [bind, Except.bind]
    exact measured_result co cut.height read (Coins.retainedIds parent) 0 ∅ t xs

/-- Load and walk are charged once each. Identity-set construction and the
evaluation/materialization of `read` are separate cost classes. -/
theorem loaded_bounds (co : Consensus) (cut : Fees.Cut)
    (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame)
    (parent : Coins.Parent) (xs : List Coins.Occurrence) :
    let n := (loaded co cut read parent xs).counts
    n.occurrences ≤ xs.length ∧ n.reads ≤ xs.length ∧
    n.identities ≤ 3 * xs.length ∧
    n.visits ≤ parent.entries.length + slots read xs ∧
    n.coinOps ≤ 2 * parent.entries.length + slots read xs := by
  have lb := State.loadRun_bounds co cut parent.entries
  simp only [loaded]
  split
  · simp only
    omega
  · rename_i t ht
    have wb := measured_bounds co cut.height read (Coins.retainedIds parent) 0 ∅ t xs
    simp only [Counts.add, Nat.zero_add]
    omega

/-- Explicit sizes for consumers that assign costs to comparisons and source
materialization. The selector makes no claim that those costs are bounded by
the logical operation counts. -/
def payloadBytes : Coins.Payload → Nat
  | .legacy o => o.scriptPubKey.size
  | .pq _ => 32

structure Sizes where
  parentEntries : Nat
  parentPayloadBytes : Nat
  occurrences : Nat
  sourceBytes : Nat
  candidatePayloadBytes : Nat
  outpointBytes : Nat
  identityBytes : Nat

def sizes (read : Coins.Occurrence → Except Coins.FrameError Coins.Frame)
    (parent : Coins.Parent) (xs : List Coins.Occurrence) : Sizes :=
  ⟨parent.entries.length,
    parent.entries.foldl (fun n e => n + payloadBytes e.2.payload) 0,
    xs.length, xs.foldl (fun n x => n + x.source.bytes.size) 0,
    xs.foldl (fun n x => match read x with
      | .error _ => n
      | .ok f => f.outputs.foldl (fun m p => m + payloadBytes p) n) 0,
    36, 32⟩

end Zcash.Experimental.NU8.Resources.WalkCoins
