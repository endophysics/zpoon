module

import all Zcash.Experimental.NU8.Economics.Exec
public import Zcash.Experimental.NU8.Resources.BlockRoots
public import Zcash.Experimental.NU8.Resources.FrameRoots
public import Zcash.Experimental.NU8.Resources.LookupWork
public import Zcash.Experimental.NU8.Resources.ResolutionRoute
public import Zcash.Experimental.NU8.Resources.SigningWork
public import Zcash.Experimental.NU8.Resources.PreflightWork

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PreparationWork
open Zcash.Network.Historical

inductive RootSite where
  | projection | inspection | resolution
  deriving DecidableEq

inductive Measure where
  | calls | bytes | blocks

def weigh (xs : List Nat) : Measure → Nat
  | .calls => Hash.calls xs
  | .bytes => Hash.bytes xs
  | .blocks => Hash.blocks xs

inductive Axis where
  | preflight (u : PreflightWork.Unit)
  | comparedKeyBits
  | roots (site : RootSite) (unit : Measure)
  | signing (u : SigningWork.Axis)

abbrev Cost := Axis → Nat
def zero : Cost := fun _ => 0
def add (a b : Cost) : Cost := fun i => a i + b i
def Below (a b : Cost) := ∀ i, a i ≤ b i

/-- The ceiling of each stage is selected on entry, before running that
stage. No later stage or successful block is needed for an earlier error. -/
structure Run (ε α : Type) where
  result : Except ε α
  spent : Cost
  ceiling : Cost
  bound : Below spent ceiling

def lift (x : Except ε α) : Run ε α := ⟨x,zero,zero,fun _ => Nat.le_refl _⟩

def chain (x : Run ε α) (next : α → Run ε β) : Run ε β :=
  match x.result with
  | .error e => ⟨.error e,x.spent,x.ceiling,x.bound⟩
  | .ok v =>
    let y := next v
    ⟨y.result,add x.spent y.spent,add x.ceiling y.ceiling,fun i => Nat.add_le_add (x.bound i) (y.bound i)⟩

theorem chain_result (x : Run ε α) (next : α → Run ε β) :
    (chain x next).result = x.result.bind (fun v => (next v).result) := by
  cases h : x.result <;> simp [chain,h,Except.bind]

def classify (x : Run ε α) (f : ε → δ) : Run δ α :=
  ⟨x.result.mapError f,x.spent,x.ceiling,x.bound⟩

def account (site : RootSite) (xs : List Nat) (bits : Nat) : Cost
  | .roots s m => if s = site then weigh xs m else 0
  | .comparedKeyBits => bits
  | _ => 0

theorem account_bound {xs ys a b} (site) (schedule : ∃ tail, ys = xs ++ tail) (bits : a ≤ b) :
    Below (account site xs a) (account site ys b) := by
  obtain ⟨tail,rfl⟩ := schedule
  intro i
  cases i with
  | roots s m =>
    simp only [account]
    split
    · have h := Hash.prefix_bounds xs tail
      cases m with
      | calls => exact h.1
      | bytes => exact h.2.1
      | blocks => exact h.2.2
    · exact Nat.le_refl _
  | comparedKeyBits => exact bits
  | _ => exact Nat.le_refl _

def built (send : Block.Staged.ShaExchange) (q : Block.Input) (plan : Block.Plan) :
    Run Block.Error Block.Result :=
  let r := BlockRoots.build send q plan
  ⟨r.result,account .projection r.spent 0,account .projection (BlockRoots.schedule plan) 0,
    account_bound _ (BlockRoots.build_prefix send q plan) (Nat.le_refl 0)⟩

def inspected (b : Block.Result) (ctx : Block.Context) (q : Policy.Request) :
    Run Block.Resolver.Error Coins.Request :=
  let r := FrameRoots.request b ctx q.parent q.funding q.input.job q.input.budget
  ⟨r.result,account .inspection r.spent 0,account .inspection r.limit 0,
    account_bound _ (FrameRoots.request_bound ..).2.1 (Nat.le_refl 0)⟩

/-- Two projections of the same walk, not two calls to the resolver. -/
theorem same_walk (co q) : (LookupWork.run co q).result = (FrameRoots.loaded co q).result :=
  (LookupWork.bound ..).1.trans (FrameRoots.loaded_bound ..).1.symm

def lookups (p : Profile) (q : Coins.Request) : Run String (List Coins.Resolved × Coins.Table) :=
  let r := LookupWork.run p.consensus q
  let f := FrameRoots.loaded p.consensus q
  ⟨r.result,account .resolution f.spent r.bits,account .resolution f.limit (LookupWork.budget q),
    account_bound _ (FrameRoots.loaded_bound p.consensus q).2.1 (LookupWork.bound p.consensus q).2⟩

def signing (p : Coins.Parameters) (rs : List Coins.Resolved) :
    Run String (List (Option Zcash.Transaction.Digest.V7.Computed)) :=
  let r := SigningWork.scan p rs
  ⟨r.result,fun i => match i with | .signing u => r.spent u | _ => 0,
    fun i => match i with | .signing u => (rs.map fun x => (SigningWork.sign p x).limit u).sum | _ => 0,by
      intro i
      cases i with
      | signing u =>
        have h := SigningWork.scan_bound p rs
        have k := h.2.2 u
        rw [h.2.1] at k
        exact k
      | _ => exact Nat.le_refl _⟩

def resolveCoins (p : Profile) (input : Coins.Request) : Run String Coins.Proposal :=
  if input.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Authorization.Registered then
    let q := Authorization.normalize input
    let base := q.parent.economics
    chain (lift (Fees.selectFunding p base.cut q.funding)) fun funding =>
    chain (lift (Fees.enforce (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) "branch")) fun _ =>
    chain (lookups p q) fun (rows,table) =>
    chain (signing q.parameters rows) fun signatures =>
      lift (do let economics ← Coins.assess p base funding rows
               return ⟨table,rows,signatures,economics⟩)
  else lift (.error "epoch")

theorem coins_result (p q) : (resolveCoins p q).result = (Authorization.submit p q).2 := by
  rw [← ResolutionRoute.coins_result]
  by_cases e : q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Authorization.Registered
  · unfold resolveCoins ResolutionRoute.coins
    rw [ite_eq_left e,ite_eq_left e]
    simp only [chain_result,ResolutionRoute.bind_result,lift,ResolutionRoute.lift,lookups,signing,
      (LookupWork.bound ..).1,(SigningWork.scan_bound ..).1,bind,Except.bind]
    repeat' first | rfl | split
  · simp [resolveCoins,ResolutionRoute.coins,e,lift,ResolutionRoute.lift]

def flight (q : Policy.Request) : Run Policy.Failure Policy.Flight :=
  let r := PreflightWork.run q.deployment q.input
  ⟨r.result,fun i => match i with | .preflight u => r.spent u | _ => 0,
    fun i => match i with | .preflight u => PreflightWork.budget q.deployment q.input u | _ => 0,by
      intro i
      cases i <;> first | exact Nat.le_refl _ | exact (PreflightWork.bound _ _).2 _⟩

def resolve (q : Policy.Request) (f : Policy.Flight) (send : Block.Staged.ShaExchange) :
    Run Policy.Failure Policy.Prepared :=
  chain (lift (if q.parent.economics.cut ≠ f.context.block.cut then .error (.resolver "context") else .ok ())) fun _ =>
  chain (classify (built send q.input f.plan) (fun _ => .header "provider")) fun b =>
  chain (lift ((Block.check Zcash.Primitives.Blake2b256.Model.hash f.context.block b).mapError
    (fun _ => .header "commitments"))) fun checked =>
  chain (lift (if ¬(b.rows.map Block.Row.txid).Nodup then .error (.header "duplicate") else .ok ())) fun _ =>
  chain (classify (inspected b f.context.block q)
    (fun e => .resolver (match e with | .context => "context" | _ => "inventory"))) fun r =>
  chain (classify (resolveCoins f.context.profile r) .resolver) fun out =>
    lift (.ok ⟨f,b,checked,r,out⟩)

theorem resolve_result (q f send) :
    (resolve q f send).result = Policy.resolve q f (Policy.stagedBuilder send q.input) := by
  rw [← ResolutionRoute.resolve_result]
  simp only [resolve,chain_result,lift,classify,coins_result,built,inspected,
    (BlockRoots.build_bound ..).1,(FrameRoots.request_bound ..).1,ResolutionRoute.resolve,
    ResolutionRoute.bind_result,ResolutionRoute.lift,ResolutionRoute.mapError,ResolutionRoute.coins_result]
  rfl

@[no_expose] def run (send : Block.Staged.ShaExchange) (q : Acceptance.Scope) :
    Run Acceptance.Failure Economics.Candidate :=
  chain (lift (Economics.plan q.before)) fun schedule =>
    let request := q.request schedule.scope
    chain (classify (chain (flight request) fun f => resolve request f send)
      Economics.classify) fun p =>
      lift (.ok (Economics.Candidate.mk q schedule p (Economics.recoveryJob p)))

theorem bound (send q) : (run send q).result = Economics.staged send q ∧
    Below (run send q).spent (run send q).ceiling := by
  refine ⟨?_,(run send q).bound⟩
  simp only [run,chain_result,lift,classify,flight,(PreflightWork.bound ..).1,resolve_result,
    Economics.staged,Economics.prepareWith,Policy.prepare,bind,Except.bind,pure,Except.pure]
  rfl

end Zcash.Experimental.NU8.Resources.PreparationWork
