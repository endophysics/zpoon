module

public import Zcash.Experimental.NU8.Resources.LookupWork
public import Zcash.Experimental.NU8.Resources.OldDigest
public import Zcash.Experimental.NU8.Block.Resolver

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.FrameRoots
open Zcash.Experimental.NU8
open Zcash.Network.Historical
open Zcash.Transaction.Digest.V7

structure Run (ε α : Type) where
  result : Except ε α
  spent : List Nat
  limit : List Nat

/-- Source-derived root schedule, before the frame's branch, selection and
later inventory checks. Legacy frames compute identity only. -/
def lengths (p : Coins.Parameters) (x : Coins.Occurrence) : List Nat :=
  if Coins.modernFrameAt x.source then
    match Zcash.Transaction.Digest.V7.decode p.budget x.source with
    | .error _ => []
    | .ok view => Hash.planLengths (Build.plan (fields view) none)
  else
    match Zcash.Transaction.V5.decodeExact x.source with
    | .ok v => OldDigest.lengths (Zcash.Transaction.Identity.V5.tree v)
    | .error _ =>
      match Zcash.Transaction.V6.decodeExact x.source with
      | .ok v => OldDigest.lengths (Zcash.Transaction.Identity.V6.tree v)
      | .error _ => []

/-- The concrete local provider cannot fail after the preflight succeeds.
Its attempt journal therefore exhausts the plan, while a preflight refusal
makes no BLAKE calls. -/
theorem concrete_attempts (scope : Scope) (plan : Plan) (budget : Nat) :
    (Hash.Attempts.run concreteExchange scope plan budget).lengths =
      if Fits plan budget then Hash.planLengths plan else [] := by
  by_cases fit : Fits plan budget
  · obtain ⟨result, success, _⟩ := Hash.concretePlan_lengths scope plan budget fit
    have resultEq := Hash.Attempts.run_erasure concreteExchange scope plan budget
    have ran : (Hash.Attempts.execute (Staged.checked concreteExchange) scope plan).result =
        .ok result := by
      simpa [Hash.Attempts.run, fit, concretePlan] using resultEq.trans success
    simpa [Hash.Attempts.run, fit] using
      ((Hash.Attempts.execute_valid (Staged.checked concreteExchange) scope plan).2 result ran).1
  · simp [Hash.Attempts.run, fit]

/-- The old direct evaluator is charged in the evaluator's child-first order. -/
theorem old_actual (node : Zcash.Transaction.Digest.V5.Node) :
    OldDigest.actualLengths Zcash.Primitives.Blake2b256.hash node = OldDigest.lengths node :=
  OldDigest.actualLengths_eq _ _

def read (p : Coins.Parameters) (x : Coins.Occurrence) : Run String Coins.Frame :=
  let result := Coins.readFrame p x
  ⟨result, match result with | .error _ => [] | .ok _ => lengths p x, lengths p x⟩

/-- The measured V7 work is exactly the local provider's attempt journal,
including refusal before any call. -/
theorem read_modern (p : Coins.Parameters) (x : Coins.Occurrence)
    (modern : Coins.modernFrameAt x.source) :
    (read p x).spent =
      match Zcash.Transaction.Digest.V7.decode p.budget x.source with
      | .error _ => []
      | .ok view =>
        if Agrees (some p.epoch) view.envelope.header.branch then
          (Hash.Attempts.run concreteExchange (Coins.rootsQuery p x).scope
            (Build.plan (fields view) none) p.budget).lengths
        else [] := by
  cases dec : Zcash.Transaction.Digest.V7.decode p.budget x.source with
  | error e =>
    simp [read, Coins.readFrame, modern, concrete, construct, Coins.rootsQuery, dec,
      Except.mapError, bind, Except.bind]
  | ok view =>
    by_cases agree : Agrees (some p.epoch) view.envelope.header.branch
    · by_cases fit : Fits (Build.plan (fields view) none) p.budget
      · obtain ⟨result, success, _⟩ :=
          Hash.concretePlan_lengths (Coins.rootsQuery p x).scope (Build.plan (fields view) none) p.budget fit
        simp only [Coins.rootsQuery] at success
        simp [read, Coins.readFrame, modern, concrete, construct, Coins.rootsQuery,
          dec, agree, resolve, evaluate, success, lengths, concrete_attempts, fit,
          Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [read, Coins.readFrame, modern, concrete, construct, Coins.rootsQuery,
          dec, agree, resolve, evaluate, concretePlan, runPlan, fit, concrete_attempts,
          Except.mapError, bind, Except.bind]
    · simp [read, Coins.readFrame, modern, concrete, construct, Coins.rootsQuery,
        dec, agree, Except.mapError, bind, Except.bind]

/-- The legacy branch executes exactly one identity tree after its budget,
selection and branch checks; it never computes authorization roots. -/
theorem read_old (p : Coins.Parameters) (x : Coins.Occurrence)
    (old : Coins.modernFrameAt x.source = false) :
    (read p x).spent =
      if ¬ x.source.remaining ≤ p.budget then [] else
      match Zcash.Transaction.V5.decodeExact x.source with
      | .ok v =>
        if x.selection ≠ .all ∨ p.epoch = 0 ∨ v.branchId.toNat ≠ p.epoch then []
        else OldDigest.actualLengths Zcash.Primitives.Blake2b256.hash (Zcash.Transaction.Identity.V5.tree v)
      | .error _ =>
        match Zcash.Transaction.V6.decodeExact x.source with
        | .ok v =>
          if x.selection ≠ .all ∨ p.epoch = 0 ∨ v.branchId.toNat ≠ p.epoch then []
          else OldDigest.actualLengths Zcash.Primitives.Blake2b256.hash (Zcash.Transaction.Identity.V6.tree v)
        | .error _ => [] := by
  by_cases budget : x.source.remaining ≤ p.budget
  · cases h5 : Zcash.Transaction.V5.decodeExact x.source with
    | ok v =>
      by_cases selection : x.selection = .all <;>
      by_cases branch : p.epoch = 0 ∨ v.branchId.toNat ≠ p.epoch <;>
      simp [read, Coins.readFrame, old, budget, h5, selection, branch,
        lengths, old_actual, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    | error e =>
      cases h6 : Zcash.Transaction.V6.decodeExact x.source with
      | error e =>
        simp [read, Coins.readFrame, old, budget, h5, h6, throw, throwThe, MonadExceptOf.throw]
      | ok v =>
        by_cases selection : x.selection = .all <;>
        by_cases branch : p.epoch = 0 ∨ v.branchId.toNat ≠ p.epoch <;>
        simp [read, Coins.readFrame, old, budget, h5, h6, selection, branch,
          lengths, old_actual, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [read, Coins.readFrame, old, budget, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

def schedules (p : Coins.Parameters) (xs : List Coins.Occurrence) : List Nat :=
  xs.flatMap (lengths p)

def inspectRows (p : Coins.Parameters) : Nat → List Block.Row → Run Block.Resolver.Error Unit
  | _, [] => ⟨.ok (), [], []⟩
  | i, r :: rs =>
    let limit := lengths p (Block.Resolver.occurrence r) ++ schedules p (rs.map Block.Resolver.occurrence)
    if !Block.Resolver.capable r then ⟨.error (.unsupported i), [], limit⟩
    else if r.ordinal != i then ⟨.error (.order i), [], limit⟩
    else
      let a := read p (Block.Resolver.occurrence r)
      match a.result with
      | .error e => ⟨.error (.frame i e), a.spent, limit⟩
      | .ok f =>
        if f.txid != r.txid || !Block.Resolver.sameRoots r f then
          ⟨.error (.identity i), a.spent, limit⟩
        else
          let b := inspectRows p (i + 1) rs
          ⟨b.result, a.spent ++ b.spent, limit⟩

def request (b : Block.Result) (ctx : Block.Context) (parent : Coins.Parent)
    (funding : Fees.Scope) (job budget : Nat) : Run Block.Resolver.Error Coins.Request :=
  let p : Coins.Parameters := ⟨ctx.epoch, job, budget⟩
  let limit := schedules p (b.rows.map Block.Resolver.occurrence)
  if ctx.mode ≠ .historyAuthorization ∨ parent.economics.cut ≠ ctx.cut ∨
      b.view.header.parentHash.toWireBytes ≠ ctx.cut.parentId then
    ⟨.error .context, [], limit⟩
  else
    let r := inspectRows p 0 b.rows
    ⟨r.result.map (fun _ => ⟨parent, p, funding, Block.Resolver.manifest b⟩), r.spent, limit⟩

def walk (co : Consensus) (h : Nat) (p : Coins.Parameters) (parent : Coins.Ids) :
    Nat → Coins.Ids → Coins.Table → List Coins.Occurrence → Run String (List Coins.Resolved × Coins.Table)
  | _, _, t, [] => ⟨.ok ([],t), [], []⟩
  | i, seen, t, x :: xs =>
    let limit := schedules p (x :: xs)
    if x.ordinal ≠ i then ⟨.error "ordinal", [], limit⟩ else
    let a := read p x
    match a.result with
    | .error e => ⟨.error e, a.spent, limit⟩
    | .ok f =>
      let step := LookupWork.frame co h i parent seen t f
      match step.result with
      | .error e => ⟨.error e, a.spent, limit⟩
      | .ok (row,u) =>
        let b := walk co h p parent (i+1) (seen.insert f.txid) u xs
        ⟨b.result.map (fun (rows,last) => (row :: rows,last)), a.spent ++ b.spent, limit⟩

def loaded (co : Consensus) (q : Coins.Request) : Run String (List Coins.Resolved × Coins.Table) :=
  let limit := schedules q.parameters q.transactions
  match Coins.load co q.parent.economics.cut q.parent.entries with
  | .error e => ⟨.error e, [], limit⟩
  | .ok t => walk co q.parent.economics.cut.height q.parameters (Coins.retainedIds q.parent) 0 ∅ t q.transactions

@[simp] theorem inspectRows_limit (p : Coins.Parameters) (i : Nat) (rs : List Block.Row) :
    (inspectRows p i rs).limit = schedules p (rs.map Block.Resolver.occurrence) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [inspectRows, schedules, List.map_cons, List.flatMap_cons]
    repeat' split
    all_goals rfl

@[simp] theorem walk_limit (co : Consensus) (h : Nat) (p : Coins.Parameters) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (xs : List Coins.Occurrence) :
    (walk co h p parent i seen t xs).limit = schedules p xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [walk, schedules, List.flatMap_cons]
    repeat' split
    all_goals rfl

theorem inspectRows_bound (p : Coins.Parameters) (i : Nat) (rs : List Block.Row) :
    (inspectRows p i rs).result = Block.Resolver.inspectRows p i rs ∧
    ∃ tail, (inspectRows p i rs).limit = (inspectRows p i rs).spent ++ tail := by
  induction rs generalizing i with
  | nil => exact ⟨rfl, ⟨[], rfl⟩⟩
  | cons r rs ih =>
    simp only [inspectRows, Block.Resolver.inspectRows, Block.Resolver.inspect,
      bind, Except.bind, schedules]
    split
    · exact ⟨rfl, ⟨lengths p (Block.Resolver.occurrence r) ++ (rs.map Block.Resolver.occurrence).flatMap (lengths p), rfl⟩⟩
    split
    · exact ⟨rfl, ⟨lengths p (Block.Resolver.occurrence r) ++ (rs.map Block.Resolver.occurrence).flatMap (lengths p), rfl⟩⟩
    simp only [read]
    cases hr : Coins.readFrame p (Block.Resolver.occurrence r) with
    | error e => simp [Except.mapError]
    | ok f =>
      simp only [Except.mapError]
      split
      · exact ⟨rfl, ⟨(rs.map Block.Resolver.occurrence).flatMap (lengths p), rfl⟩⟩
      · obtain ⟨eq, tail, ht⟩ := ih (i+1)
        rw [inspectRows_limit] at ht
        constructor
        · exact eq
        · refine ⟨tail, ?_⟩
          simpa [schedules, List.append_assoc] using congrArg (fun z => lengths p (Block.Resolver.occurrence r) ++ z) ht

theorem walk_bound (co : Consensus) (h : Nat) (p : Coins.Parameters) (parent : Coins.Ids)
    (i : Nat) (seen : Coins.Ids) (t : Coins.Table) (xs : List Coins.Occurrence) :
    (walk co h p parent i seen t xs).result =
      (LookupWork.walk co h (Coins.readFrame p) parent i seen t xs).result ∧
    ∃ tail, (walk co h p parent i seen t xs).limit = (walk co h p parent i seen t xs).spent ++ tail := by
  induction xs generalizing i seen t with
  | nil => exact ⟨rfl, ⟨[], rfl⟩⟩
  | cons x xs ih =>
    simp only [walk, LookupWork.walk, schedules, List.flatMap_cons]
    split
    · exact ⟨rfl, ⟨lengths p x ++ xs.flatMap (lengths p), rfl⟩⟩
    simp only [read]
    cases hr : Coins.readFrame p x with
    | error e => simp
    | ok f =>
      cases hs : (LookupWork.frame co h i parent seen t f).result with
      | error e => simp [hs]
      | ok pair =>
        obtain ⟨row,u⟩ := pair
        simp only [hs]
        obtain ⟨eq, tail, ht⟩ := ih (i+1) (seen.insert f.txid) u
        rw [walk_limit] at ht
        constructor
        · simp only [eq]
        · refine ⟨tail, ?_⟩
          simpa [schedules, List.append_assoc] using
            congrArg (fun z => lengths p x ++ z) ht

/-- Reservation covers every original row, independently of context and all
subsequent row checks. -/
theorem request_limit (b : Block.Result) (ctx : Block.Context) (parent : Coins.Parent)
    (funding : Fees.Scope) (job budget : Nat) :
    (request b ctx parent funding job budget).limit =
      schedules ⟨ctx.epoch, job, budget⟩ (b.rows.map Block.Resolver.occurrence) := by
  simp only [request]
  split <;> rfl

/-- Reservation is independent of parent loading and inventory validation. -/
theorem loaded_limit (co : Consensus) (q : Coins.Request) :
    (loaded co q).limit = schedules q.parameters q.transactions := by
  simp only [loaded]
  split
  · rfl
  · exact walk_limit ..

theorem request_bound (b : Block.Result) (ctx : Block.Context) (parent : Coins.Parent)
    (funding : Fees.Scope) (job budget : Nat) :
    let r := request b ctx parent funding job budget
    r.result = Block.Resolver.request b ctx parent funding job budget ∧
    (∃ tail, r.limit = r.spent ++ tail) ∧
    Hash.calls r.spent ≤ Hash.calls r.limit ∧
    Hash.bytes r.spent ≤ Hash.bytes r.limit ∧
    Hash.blocks r.spent ≤ Hash.blocks r.limit := by
  let p : Coins.Parameters := ⟨ctx.epoch, job, budget⟩
  have inv := inspectRows_bound p 0 b.rows
  have lim := inspectRows_limit p 0 b.rows
  have pref : ∃ tail, (request b ctx parent funding job budget).limit =
      (request b ctx parent funding job budget).spent ++ tail := by
    simp only [request]
    split
    · exact ⟨schedules ⟨ctx.epoch, job, budget⟩ (b.rows.map Block.Resolver.occurrence), rfl⟩
    · obtain ⟨tail, ht⟩ := inv.2
      exact ⟨tail, by simpa [p, lim] using ht⟩
  have erasure : (request b ctx parent funding job budget).result =
      Block.Resolver.request b ctx parent funding job budget := by
    simp only [request, Block.Resolver.request]
    split
    · rfl
    · simp only [← inv.1, p, bind, Except.bind]
      cases (inspectRows ⟨ctx.epoch, job, budget⟩ 0 b.rows).result <;> rfl
  obtain ⟨tail, ht⟩ := pref
  refine ⟨erasure, ⟨tail, ht⟩, ?_⟩
  rw [ht]
  exact Hash.prefix_bounds _ _

theorem loaded_bound (co : Consensus) (q : Coins.Request) :
    let r := loaded co q
    r.result = (WalkCoins.loaded co q.parent.economics.cut (Coins.readFrame q.parameters)
      q.parent q.transactions).result ∧
    (∃ tail, r.limit = r.spent ++ tail) ∧
    Hash.calls r.spent ≤ Hash.calls r.limit ∧
    Hash.bytes r.spent ≤ Hash.bytes r.limit ∧
    Hash.blocks r.spent ≤ Hash.blocks r.limit := by
  have pref : ∃ tail, (loaded co q).limit = (loaded co q).spent ++ tail := by
    simp only [loaded]
    split
    · exact ⟨schedules q.parameters q.transactions, rfl⟩
    · exact (walk_bound ..).2
  have erasure : (loaded co q).result =
      (WalkCoins.loaded co q.parent.economics.cut (Coins.readFrame q.parameters)
        q.parent q.transactions).result := by
    rw [WalkCoins.loaded_result]
    simp only [loaded, bind, Except.bind]
    cases hl : Coins.load co q.parent.economics.cut q.parent.entries with
    | error e => simp
    | ok t =>
      exact (walk_bound ..).1.trans (LookupWork.walk_result ..)
  obtain ⟨tail, ht⟩ := pref
  refine ⟨erasure, ⟨tail, ht⟩, ?_⟩
  rw [ht]
  exact Hash.prefix_bounds _ _

end Zcash.Experimental.NU8.Resources.FrameRoots
