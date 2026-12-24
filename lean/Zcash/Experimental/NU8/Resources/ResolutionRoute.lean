module

import all Zcash.Experimental.NU8.Economics.Exec
public import Zcash.Experimental.NU8.Resources.WalkCoins
public import Zcash.Experimental.NU8.Resources.SourceWalk
public import Zcash.Experimental.NU8.Acceptance.Digest
public import Zcash.Experimental.NU8.Economics.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.ResolutionRoute

open Zcash.Experimental.NU8 Zcash.Primitives Zcash.Network.Historical

/-- An operation is one coin-map lookup/erase/insert, one identity-set
membership probe, or one parent identity-list visit/insertion. It does not
include frame decoding, signatures, tree comparisons, or allocation. -/
structure Meter (ε α : Type) where
  result : Except ε α
  operations : Nat

def lift (x : Except ε α) : Meter ε α := ⟨x, 0⟩

def chain (x : Meter ε α) (f : α → Meter ε β) : Meter ε β :=
  match x.result with
  | .error e => ⟨.error e, x.operations⟩
  | .ok a => let y := f a; ⟨y.result, x.operations + y.operations⟩

def mapError (x : Meter ε α) (f : ε → δ) : Meter δ α :=
  ⟨x.result.mapError f, x.operations⟩

theorem bind_result (x : Meter ε α) (f : α → Meter ε β) :
    (chain x f).result = x.result.bind (fun a => (f a).result) := by
  cases h : x.result <;> simp [chain, h, Except.bind]

/-- Slot extents are selected from the source lists of every readable frame,
including occurrences beyond a failed walk prefix. -/
def sourceSlots (read : Coins.Occurrence → Except String Coins.Frame) :
    List Coins.Occurrence → Nat
  | [] => 0
  | x :: xs =>
    (match read x with
     | .error _ => 0
     | .ok f => 2 * WalkCoins.inputSourceSlots f + WalkCoins.outputSourceSlots f) +
      sourceSlots read xs

theorem sourceSlots_eq (read : Coins.Occurrence → Except String Coins.Frame)
    (xs : List Coins.Occurrence) : sourceSlots read xs = WalkCoins.slots read xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : read x <;>
      simp [sourceSlots, WalkCoins.slots, h, ih, WalkCoins.inputSourceSlots_eq,
        WalkCoins.outputSourceSlots_eq]

def coinBudget (q : Coins.Request) : Nat :=
  4 * q.parent.entries.length +
    3 * q.transactions.length + sourceSlots (Coins.readFrame q.parameters) q.transactions

/-- Meter the actual parent load and ordered coin walk after the same funding
and epoch guards as `Coins.analyze`. -/
def coins (p : Profile) (q : Coins.Request) : Meter String Coins.Proposal :=
  if q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Authorization.Registered then
    let q := Authorization.normalize q
    let base := q.parent.economics
    chain (lift (Fees.selectFunding p base.cut q.funding)) fun funding =>
    chain (lift (Fees.enforce (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) "branch")) fun _ =>
      let w := WalkCoins.loaded p.consensus base.cut (Coins.readFrame q.parameters) q.parent q.transactions
      let identities := match (State.loadRun p.consensus base.cut q.parent.entries).result with
        | .error _ => 0
        | .ok _ => 2 * q.parent.entries.length
      let ops := w.counts.coinOps + w.counts.identities + identities
      ⟨(do let (rows, inventory) ← w.result
           let signatures ← rows.mapM (Coins.sign q.parameters)
           let economics ← Coins.assess p base funding rows
           return ⟨inventory, rows, signatures, economics⟩), ops⟩
  else lift (.error "epoch")

theorem coins_result (p : Profile) (q : Coins.Request) :
    (coins p q).result = (Authorization.submit p q).2 := by
  by_cases guard : q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Authorization.Registered
  · simp only [coins, Authorization.submit, guard, true_and, ↓reduceIte, Coins.submit, Coins.analyze,
      bind_result, lift, WalkCoins.loaded_result]
    cases Fees.selectFunding p (Authorization.normalize q).parent.economics.cut (Authorization.normalize q).funding <;>
      simp [bind_result, lift, bind, Except.bind]
    split <;> try simp_all [bind, Except.bind] <;> try rfl
    cases h : Coins.load p.consensus (Authorization.normalize q).parent.economics.cut
      (Authorization.normalize q).parent.entries <;> simp [h, bind, Except.bind]
  · simp [coins, Authorization.submit, guard, lift]

theorem coins_bound (p : Profile) (q : Coins.Request) :
    (coins p q).operations ≤ coinBudget (Authorization.normalize q) := by
  by_cases guard : q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Authorization.Registered
  · simp only [coins, guard, true_and, ↓reduceIte, chain, lift]
    split
    · simp [coinBudget, sourceSlots_eq]
    · split
      · simp [coinBudget, sourceSlots_eq]
      · have w := WalkCoins.loaded_bounds p.consensus (Authorization.normalize q).parent.economics.cut
            (Coins.readFrame (Authorization.normalize q).parameters)
            (Authorization.normalize q).parent (Authorization.normalize q).transactions
        simp only at w
        split
        · simp only [coinBudget, sourceSlots_eq]; omega
        · simp only [Nat.zero_add, coinBudget, sourceSlots_eq]
          change (WalkCoins.loaded p.consensus (Authorization.normalize q).parent.economics.cut
              (Coins.readFrame (Authorization.normalize q).parameters)
              (Authorization.normalize q).parent (Authorization.normalize q).transactions).counts.coinOps +
            (WalkCoins.loaded p.consensus (Authorization.normalize q).parent.economics.cut
              (Coins.readFrame (Authorization.normalize q).parameters)
              (Authorization.normalize q).parent (Authorization.normalize q).transactions).counts.identities +
              2 * (Authorization.normalize q).parent.entries.length ≤
            4 * (Authorization.normalize q).parent.entries.length +
              3 * (Authorization.normalize q).transactions.length +
                WalkCoins.slots (Coins.readFrame (Authorization.normalize q).parameters)
                  (Authorization.normalize q).transactions
          omega
  · simp [coins, guard, lift, coinBudget, sourceSlots_eq]

/-- All pre-coin stages execute in their maintained order. -/
def resolve (q : Policy.Request) (f : Policy.Flight) (build : Policy.Builder) : Meter Policy.Failure Policy.Prepared :=
  chain (lift (if q.parent.economics.cut ≠ f.context.block.cut then .error (.resolver "context") else .ok ())) fun _ =>
  chain (lift ((build f.plan).mapError (fun _ => .header "provider"))) fun b =>
  chain (lift ((Block.check Zcash.Primitives.Blake2b256.Model.hash f.context.block b).mapError (fun _ => .header "commitments"))) fun checked =>
  chain (lift (if ¬(b.rows.map Block.Row.txid).Nodup then .error (.header "duplicate") else .ok ())) fun _ =>
  chain (lift ((Block.Resolver.request b f.context.block q.parent q.funding q.input.job q.input.budget).mapError
    (fun e => .resolver (match e with | .context => "context" | _ => "inventory")))) fun r =>
  chain (mapError (coins f.context.profile r) .resolver) fun out =>
  lift (.ok ⟨f,b,checked,r,out⟩)

theorem resolve_result (q : Policy.Request) (f : Policy.Flight) (build : Policy.Builder) :
    (resolve q f build).result = Policy.resolve q f build := by
  by_cases ctx : q.parent.economics.cut = f.context.block.cut
  · cases hb : build f.plan with
    | error e =>
      simp [resolve, bind_result, lift, mapError, coins_result, Policy.resolve,
        ctx, hb, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
    | ok b =>
      cases hc : Block.check Zcash.Primitives.Blake2b256.Model.hash f.context.block b with
      | error e =>
        simp [resolve, bind_result, lift, mapError, coins_result, Policy.resolve,
          ctx, hb, hc, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
      | ok checked =>
        by_cases nd : (b.rows.map Block.Row.txid).Nodup
        · cases hr : Block.Resolver.request b f.context.block q.parent q.funding q.input.job q.input.budget with
          | error e =>
            cases e <;>
              simp [resolve, bind_result, lift, mapError, coins_result, Policy.resolve,
                ctx, hb, hc, nd, hr, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
          | ok r =>
            cases ha : (Authorization.submit f.context.profile r).2 <;>
              simp [resolve, bind_result, lift, mapError, coins_result, Policy.resolve,
                ctx, hb, hc, nd, hr, ha, bind, Except.bind, Except.mapError, throw, throwThe,
                MonadExceptOf.throw, pure, Except.pure]
        · simp [resolve, bind_result, lift, mapError, coins_result, Policy.resolve,
            ctx, hb, hc, nd, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
  · simp [resolve, bind_result, lift, mapError, coins_result, Policy.resolve,
      ctx, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]

/-- Source budget is selected at the request boundary, before the coin walk.
Earlier failures have no coin work. -/
def resolveBudget (q : Policy.Request) (f : Policy.Flight) (build : Policy.Builder) : Nat :=
  if q.parent.economics.cut ≠ f.context.block.cut then 0 else
  match build f.plan with
  | .error _ => 0
  | .ok b =>
    match Block.check Zcash.Primitives.Blake2b256.Model.hash f.context.block b with
    | .error _ => 0
    | .ok _ =>
      if ¬(b.rows.map Block.Row.txid).Nodup then 0 else
      match Block.Resolver.request b f.context.block q.parent q.funding q.input.job q.input.budget with
      | .error _ => 0
      | .ok r => coinBudget (Authorization.normalize r)

theorem resolve_bound (q : Policy.Request) (f : Policy.Flight) (build : Policy.Builder) :
    (resolve q f build).operations ≤ resolveBudget q f build := by
  by_cases ctx : q.parent.economics.cut = f.context.block.cut
  · cases hb : build f.plan with
    | error e => simp [resolve, resolveBudget, chain, lift, ctx, hb, Except.mapError]
    | ok b =>
      cases hc : Block.check Zcash.Primitives.Blake2b256.Model.hash f.context.block b with
      | error e => simp [resolve, resolveBudget, chain, lift, ctx, hb, hc, Except.mapError]
      | ok checked =>
        by_cases nd : (b.rows.map Block.Row.txid).Nodup
        · cases hr : Block.Resolver.request b f.context.block q.parent q.funding q.input.job q.input.budget with
          | error e =>
            cases e <;> simp [resolve, resolveBudget, chain, lift, ctx, hb, hc, nd, hr, Except.mapError]
          | ok r =>
            have cb := coins_bound f.context.profile r
            cases ha : (coins f.context.profile r).result <;>
              simpa [resolve, resolveBudget, chain, lift, mapError, ctx, hb, hc, nd, hr,
                ha, Except.mapError] using cb
        · simp [resolve, resolveBudget, chain, lift, ctx, hb, hc, nd, Except.mapError]
  · simp [resolve, resolveBudget, chain, lift, ctx]

/-- Instrumented economic candidate preparation; failure preserves all
operations accumulated before the failure. -/
@[no_expose] def run (sha : Sha256.Interpretation) (q : Acceptance.Scope) : Meter Acceptance.Failure Economics.Candidate :=
  chain (lift (Economics.plan q.before)) fun schedule =>
  chain (mapError (chain (lift (SourceWalk.run (q.request schedule.scope).deployment q.input).result) fun f =>
      resolve (q.request schedule.scope) f (Policy.stagedBuilder (Acceptance.Digest.send sha) q.input)) Economics.classify) fun p =>
  lift (.ok (Economics.Candidate.mk q schedule p (Economics.recoveryJob p)))

def budget (sha : Sha256.Interpretation) (q : Acceptance.Scope) : Nat :=
  match Economics.plan q.before with
  | .error _ => 0
  | .ok schedule =>
    match Policy.preflight (q.request schedule.scope).deployment q.input with
    | .error _ => 0
    | .ok f => resolveBudget (q.request schedule.scope) f (Policy.stagedBuilder (Acceptance.Digest.send sha) q.input)

theorem erases (sha : Sha256.Interpretation) (q : Acceptance.Scope) :
    (run sha q).result = Economics.staged (Acceptance.Digest.send sha) q := by
  cases hs : Economics.plan q.before with
  | error e =>
    simp [run, chain, lift, hs, Economics.staged, Economics.prepareWith,
      bind, Except.bind]
  | ok schedule =>
    cases hf : Policy.preflight (q.request schedule.scope).deployment q.input with
    | error e =>
      simp only [Acceptance.Scope.request] at hf
      simp [run, SourceWalk.run_result, chain, lift, mapError, hs, hf, Economics.staged, Economics.prepareWith,
        Policy.prepare, bind, Except.bind, Except.mapError, Acceptance.Scope.request]
    | ok f =>
      have rr := resolve_result (q.request schedule.scope) f
        (Policy.stagedBuilder (Acceptance.Digest.send sha) q.input)
      cases hr : (resolve (q.request schedule.scope) f
          (Policy.stagedBuilder (Acceptance.Digest.send sha) q.input)).result <;>
        simp only [Acceptance.Scope.request] at hf hr rr <;>
        simp [run, SourceWalk.run_result, chain, lift, mapError, hs, hf, hr, ← rr, Economics.staged,
          Economics.prepareWith, Policy.prepare, bind, Except.bind, Except.mapError,
          Acceptance.Scope.request, pure, Except.pure]

theorem bound (sha : Sha256.Interpretation) (q : Acceptance.Scope) :
    (run sha q).operations ≤ budget sha q := by
  cases hs : Economics.plan q.before with
  | error e => simp [run, budget, chain, lift, hs]
  | ok schedule =>
    cases hf : Policy.preflight (q.request schedule.scope).deployment q.input with
    | error e => simp [run, SourceWalk.run_result, budget, chain, lift, mapError, hs, hf, Except.mapError]
    | ok f =>
      have rb := resolve_bound (q.request schedule.scope) f
        (Policy.stagedBuilder (Acceptance.Digest.send sha) q.input)
      cases hr : (resolve (q.request schedule.scope) f
          (Policy.stagedBuilder (Acceptance.Digest.send sha) q.input)).result <;>
        simpa [run, SourceWalk.run_result, budget, chain, lift, mapError, hs, hf, hr, Except.mapError] using rb

end Zcash.Experimental.NU8.Resources.ResolutionRoute
