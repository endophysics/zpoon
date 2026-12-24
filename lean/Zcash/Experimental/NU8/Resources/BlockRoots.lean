module

public import Zcash.Experimental.NU8.Resources.OldDigest
public import Zcash.Experimental.NU8.Policy.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.BlockRoots

open Zcash.Experimental.NU8
open Zcash.Primitives Zcash.Commitments Zcash.Validation.Historical
open Zcash.Transaction

structure Run (ε α : Type) where
  result : Except ε α
  spent : List Nat
  limit : List Nat

def lift (x : Except ε α) : Run ε α := ⟨x, [], []⟩

def chain (x : Run ε α) (next : α → Run ε β) : Run ε β :=
  match x.result with
  | .error e => ⟨.error e, x.spent, x.limit⟩
  | .ok v =>
    let y := next v
    ⟨y.result, x.spent ++ y.spent, x.spent ++ y.limit⟩

def Bounded (x : Run ε α) : Prop := ∃ tail, x.limit = x.spent ++ tail

theorem lift_bound (x : Except ε α) : Bounded (lift x) := ⟨[], rfl⟩

/-- A fixed source schedule bounds every attempt and is exhausted on success. -/
def Valid (schedule : List Nat) (x : Run ε α) : Prop :=
  (∃ tail, schedule = x.spent ++ tail) ∧
  ∀ value, x.result = .ok value → x.spent = schedule

theorem lift_valid (x : Except ε α) : Valid [] (lift x) := by
  constructor
  · exact ⟨[], rfl⟩
  · intro value h
    rfl

theorem chain_valid (a b : List Nat) (x : Run ε α) (next : α → Run ε β)
    (hx : Valid a x) (hn : ∀ v, Valid b (next v)) :
    Valid (a ++ b) (chain x next) := by
  cases h : x.result with
  | error e =>
    obtain ⟨tail, ht⟩ := hx.1
    constructor
    · exact ⟨tail ++ b, by simp [chain, h, ht, List.append_assoc]⟩
    · intro value hv
      simp [chain, h] at hv
  | ok v =>
    have ha := hx.2 v h
    obtain ⟨⟨tail, ht⟩, hs⟩ := hn v
    constructor
    · exact ⟨tail, by simp [chain, h, ha, ht, List.append_assoc]⟩
    · intro value hv
      have hy : (next v).result = .ok value := by simpa [chain, h] using hv
      simp [chain, h, ha, hs value hy]

theorem chain_bound (x : Run ε α) (next : α → Run ε β)
    (hx : Bounded x) (hn : ∀ v, Bounded (next v)) : Bounded (chain x next) := by
  cases h : x.result with
  | error e => simpa [chain, h, Bounded] using hx
  | ok v =>
    obtain ⟨tail, ht⟩ := hn v
    exact ⟨tail, by simp [chain, h, ht, List.append_assoc]⟩

@[simp] theorem chain_result (x : Run ε α) (next : α → Run ε β) :
    (chain x next).result = x.result.bind (fun v => (next v).result) := by
  cases h : x.result <;> simp [chain, h, Except.bind]

def old (blake : Block.Staged.BlakeExchange) (scope : Digest.V5.Staged.Scope)
    (node : Digest.V5.Node) (index : Nat) : Run Block.Error Blake2b256.Digest :=
  ⟨(Digest.V5.Staged.runM (m := Id) blake scope node).mapError (.oldProvider index),
    OldDigest.lengths node, OldDigest.lengths node⟩

def modern (blake : Block.Staged.BlakeExchange) (job budget index : Nat)
    (roots : Digest.V7.Plan) : Run Block.Error Digest.V7.Result :=
  let r := Hash.Attempts.run (Block.Staged.deliver blake) ⟨job, index⟩ roots budget
  ⟨r.result.mapError (.v7Provider index), r.lengths, Hash.planLengths roots⟩

theorem modern_bound (blake job budget index roots) : Bounded (modern blake job budget index roots) := by
  obtain ⟨tail, h⟩ := Hash.Attempts.run_prefix (Block.Staged.deliver blake) ⟨job, index⟩ roots budget
  exact ⟨tail, h.symm⟩

theorem modern_valid (blake job budget index roots) :
    Valid (Hash.planLengths roots) (modern blake job budget index roots) := by
  constructor
  · exact modern_bound blake job budget index roots
  · intro value hv
    by_cases h : Digest.V7.Fits roots budget
    · have valid := Hash.Attempts.execute_valid
        (Digest.V7.Staged.checked (Block.Staged.deliver blake)) ⟨job, index⟩ roots
      have success : (Hash.Attempts.execute
          (Digest.V7.Staged.checked (Block.Staged.deliver blake)) ⟨job, index⟩ roots).result = .ok value := by
        simp only [modern, Hash.Attempts.run, h, ↓reduceIte] at hv
        cases he : (Hash.Attempts.execute
            (Digest.V7.Staged.checked (Block.Staged.deliver blake)) ⟨job, index⟩ roots).result with
        | error e => simp [he, Except.mapError] at hv
        | ok v => simpa [he, Except.mapError] using hv
      simpa [modern, Hash.Attempts.run, h] using (valid.2 value success).1
    · simp [modern, Hash.Attempts.run, h, Except.mapError] at hv

def row (sha : Block.Staged.ShaExchange) (blake : Block.Staged.BlakeExchange)
    (job budget : Nat) : Block.Item × Nat → Run Block.Error Block.Row
  | (.old (.preV5 v domain bounded), i) =>
    lift (Block.Staged.projectRow sha blake job budget (.old (.preV5 v domain bounded), i))
  | (.old (.v5 v admission), i) =>
    let scope : Digest.V5.Staged.Scope :=
      { job, occurrence := i, index := 0, signingRequest := none, version := some 5 }
    chain (old blake scope (Identity.V5.tree v) i) fun id =>
    chain (old blake scope (AuthorizationCommitment.V5.tree v) i) fun auth =>
      lift (.ok (Block.row5 i v admission id auth))
  | (.old (.v6 v admission), i) =>
    let scope := Digest.V6.Staged.scope job i 0 none
    chain (old blake scope (Identity.V6.tree v) i) fun id =>
    chain (old blake scope (AuthorizationCommitment.V6.tree v) i) fun auth =>
      lift (.ok (Block.row6 i v admission id auth))
  | (.v7 original v roots, i) =>
    chain (modern blake job budget i roots) fun out =>
      lift (.ok ⟨i, (Block.Wire.Tx.v7 original).source, .v7 v out,
        V6ComputedProjection.hash32 out.auth⟩)

theorem row_bound (sha blake job budget item) : Bounded (row sha blake job budget item) := by
  rcases item with ⟨item, i⟩
  cases item with
  | old p =>
    cases p with
    | preV5 => exact lift_bound _
    | v5 =>
      apply chain_bound <;> first | exact ⟨[], by simp [old]⟩ | intro; apply chain_bound <;> first | exact ⟨[], by simp [old]⟩ | intro; exact lift_bound _
    | v6 =>
      apply chain_bound <;> first | exact ⟨[], by simp [old]⟩ | intro; apply chain_bound <;> first | exact ⟨[], by simp [old]⟩ | intro; exact lift_bound _
  | v7 =>
    apply chain_bound
    · exact modern_bound ..
    · intro; exact lift_bound _

/-- Source-derived schedules include both old roots and the entire V7 plan. -/
def rowSchedule : Block.Item → List Nat
  | .old (.preV5 ..) => []
  | .old (.v5 v _) =>
    OldDigest.lengths (Identity.V5.tree v) ++
      OldDigest.lengths (AuthorizationCommitment.V5.tree v)
  | .old (.v6 v _) =>
    OldDigest.lengths (Identity.V6.tree v) ++
      OldDigest.lengths (AuthorizationCommitment.V6.tree v)
  | .v7 _ _ roots => Hash.planLengths roots

theorem old_valid (blake scope node index) :
    Valid (OldDigest.lengths node) (old blake scope node index) := by
  constructor
  · exact ⟨[], by simp [old]⟩
  · intro value h
    rfl

theorem row_valid (sha blake job budget item) :
    Valid (rowSchedule item.1) (row sha blake job budget item) := by
  rcases item with ⟨item, i⟩
  cases item with
  | old p =>
    cases p with
    | preV5 => exact lift_valid _
    | v5 =>
      simp only [row, rowSchedule]
      apply chain_valid _ _ _ _ (old_valid ..)
      intro id
      simpa using chain_valid _ [] _ _ (old_valid ..) (fun _ => lift_valid _)
    | v6 =>
      simp only [row, rowSchedule]
      apply chain_valid _ _ _ _ (old_valid ..)
      intro id
      simpa using chain_valid _ [] _ _ (old_valid ..) (fun _ => lift_valid _)
  | v7 =>
    simp only [row, rowSchedule]
    simpa using chain_valid _ [] _ _ (modern_valid ..) (fun _ => lift_valid _)

theorem row_result (sha blake job budget item) :
    (row sha blake job budget item).result = Block.Staged.projectRow sha blake job budget item := by
  rcases item with ⟨item, i⟩
  cases item with
  | old p =>
    cases p <;> simp [row, old, lift, Block.Staged.projectRow, chain_result, Except.bind] <;>
      repeat' first | rfl | split
  | v7 original v roots =>
    simp [row, modern, lift, Block.Staged.projectRow, chain_result,
      Hash.Attempts.run_erasure, Except.bind]
    repeat' first | rfl | split

def rows (sha : Block.Staged.ShaExchange) (blake : Block.Staged.BlakeExchange)
    (job budget : Nat) : List (Block.Item × Nat) → Run Block.Error (List Block.Row)
  | [] => lift (.ok [])
  | item :: rest =>
    chain (row sha blake job budget item) fun r =>
    chain (rows sha blake job budget rest) fun rs => lift (.ok (r :: rs))

theorem rows_bound (sha blake job budget items) : Bounded (rows sha blake job budget items) := by
  induction items with
  | nil => exact lift_bound _
  | cons item rest ih =>
    apply chain_bound _ _ (row_bound ..)
    intro r
    exact chain_bound _ _ ih (fun _ => lift_bound _)

def itemSchedules (items : List (Block.Item × Nat)) : List Nat :=
  items.flatMap (fun item => rowSchedule item.1)

def schedule (plan : Block.Plan) : List Nat :=
  plan.items.flatMap rowSchedule

theorem rows_valid (sha blake job budget items) :
    Valid (itemSchedules items) (rows sha blake job budget items) := by
  induction items with
  | nil => exact lift_valid _
  | cons item rest ih =>
    simp only [itemSchedules, List.flatMap_cons, rows]
    apply chain_valid _ _ _ _ (row_valid ..)
    intro r
    simpa [itemSchedules] using chain_valid _ [] _ _ ih (fun _ => lift_valid _)

theorem rows_result (sha blake job budget items) :
    (rows sha blake job budget items).result = items.mapM (Block.Staged.projectRow sha blake job budget) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [rows, chain_result, row_result, ih, lift, List.mapM_cons]
    repeat' first | rfl | split

def build (send : Block.Staged.ShaExchange) (q : Block.Input) (plan : Block.Plan) :
    Run Block.Error Block.Result :=
  let sha := Block.Staged.shaChannel q.job send
  let blake := Block.Staged.blakeChannel q.job Block.Staged.localBlake
  chain (lift ((Sha256.Batch.runSingleDigestM (m := Id) sha q.job .blockFingerprint 0
    (BlockProjection.originalBlockBytes plan.view)).mapError Block.Error.sha)) fun fingerprint =>
  chain (lift ((Sha256.Batch.runDoubleAtM (m := Id) sha q.job .blockHeader 0
    (BlockProjection.originalHeaderBytes plan.view.header)).mapError Block.Error.sha)) fun header =>
  chain (rows sha blake q.job q.budget plan.items.zipIdx) fun rs =>
  let ids := rs.map Block.Row.txid
  chain (lift ((TransactionMerkle.reduceBatchesM (m := Id) sha q.job ids.length 0 false ids).mapError Block.Error.tree)) fun tree =>
  chain (lift ((AuthorizationMerkle.reduceM (m := Id) blake q.job (rs.map Block.Row.authorization)
    MixedBlockCommitments.maxPaddedLeaves).mapError Block.Error.authorization)) fun auth =>
  lift (.ok ⟨plan.view, MixedBlockProjection.fingerprintValue fingerprint, header, rs, tree, auth⟩)

theorem build_bound (send q plan) :
    (build send q plan).result = Policy.stagedBuilder send q plan ∧
    ∃ tail, (build send q plan).limit = (build send q plan).spent ++ tail := by
  constructor
  · simp [build, Policy.stagedBuilder, Block.Staged.build, chain_result, rows_result, lift, Except.bind]
    repeat' first | rfl | split
  · apply chain_bound _ _ (lift_bound _)
    intro fingerprint
    apply chain_bound _ _ (lift_bound _)
    intro header
    apply chain_bound _ _ (rows_bound ..)
    intro rs
    apply chain_bound _ _ (lift_bound _)
    intro tree
    exact chain_bound _ _ (lift_bound _) (fun _ => lift_bound _)

theorem build_prefix (send q plan) :
    ∃ tail, schedule plan = (build send q plan).spent ++ tail := by
  have valid : Valid (itemSchedules plan.items.zipIdx) (build send q plan) := by
    unfold build
    simpa using
      (chain_valid [] _ _ _ (lift_valid _) (fun fingerprint =>
        chain_valid [] _ _ _ (lift_valid _) (fun header =>
          chain_valid _ [] _ _ (rows_valid ..) (fun rs =>
            chain_valid [] [] _ _ (lift_valid _) (fun tree =>
              chain_valid [] [] _ _ (lift_valid _) (fun _ => lift_valid _))))))
  obtain ⟨tail, ht⟩ := valid.1
  refine ⟨tail, ?_⟩
  have zip : itemSchedules plan.items.zipIdx = schedule plan := by
    have hm := congrArg (List.map rowSchedule) (List.zipIdx_map_fst 0 plan.items)
    rw [List.map_map] at hm
    exact congrArg List.flatten hm
  simpa [zip] using ht

theorem schedule_metrics (send q plan) :
    Hash.calls (build send q plan).spent ≤ Hash.calls (schedule plan) ∧
    Hash.bytes (build send q plan).spent ≤ Hash.bytes (schedule plan) ∧
    Hash.blocks (build send q plan).spent ≤ Hash.blocks (schedule plan) := by
  obtain ⟨tail, h⟩ := build_prefix send q plan
  rw [h]
  exact Hash.prefix_bounds _ _

theorem build_metrics (send q plan) :
    Hash.calls (build send q plan).spent ≤ Hash.calls (build send q plan).limit ∧
    Hash.bytes (build send q plan).spent ≤ Hash.bytes (build send q plan).limit ∧
    Hash.blocks (build send q plan).spent ≤ Hash.blocks (build send q plan).limit := by
  obtain ⟨tail, h⟩ := (build_bound send q plan).2
  rw [h]
  exact Hash.prefix_bounds _ _

end Zcash.Experimental.NU8.Resources.BlockRoots
