module

import all Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Validation.Historical.NoteTreeStaged
public import Zcash.Experimental.NU8.ShieldedState.TreeProofs
public import Zcash.Experimental.NU8.Resources.Vector

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.TreeRoute

open Zcash.Validation.Historical
open Zcash.Pools.Orchard.NoteTree (Plan Call)
open Zcash.Experimental.NU8.ShieldedState

/-- The count is issued exchanges, including the exchange that refuses or
returns a malformed reply. A rejected local request costs no exchange. -/
structure Metered (ε β : Type) where
  result : Except ε β
  exchanges : Nat

def rounds (limit : ε) (resolve : Nat → Call α ρ d → Metered ε α) :
    Nat → Nat → Plan α ρ d β → Metered ε β
  | _, _, .done result => ⟨.ok result, 0⟩
  | 0, _, .call _ _ => ⟨.error limit, 0⟩
  | fuel + 1, round, .call call resume =>
    let one := resolve round call
    match one.result with
    | .error e => ⟨.error e, one.exchanges⟩
    | .ok node =>
      let rest := rounds limit resolve fuel (round + 1) (resume node)
      ⟨rest.result, one.exchanges + rest.exchanges⟩

theorem rounds_erases (limit : ε) (resolve : Nat → Call α ρ d → Metered ε α)
    (fuel round : Nat) (program : Plan α ρ d β) :
    (rounds limit resolve fuel round program).result =
      TreeRounds.run (m := Id) limit (fun i c => (resolve i c).result) fuel round program := by
  induction fuel generalizing round program with
  | zero => cases program <;> rfl
  | succ fuel ih =>
    cases program with
    | done => rfl
    | call call resume =>
      cases h : (resolve round call).result with
      | error e => simp [rounds, TreeRounds.run, h, bind, pure]
      | ok node => simp [rounds, TreeRounds.run, h, bind, ih]

/-- All prefixes, including a failed exchange, are bounded by the ideal plan
cost. Truth applies only to replies which passed association and shape checks. -/
theorem rounds_bound (merge : Fin d → α → α → α) (limit : ε)
    (resolve : Nat → Call α ρ d → Metered ε α)
    (unit : ∀ i c, (resolve i c).exchanges ≤ 1)
    (truth : ∀ i c node, (resolve i c).result = .ok node →
      node = merge c.level c.left c.right)
    (fuel round : Nat) (program : Plan α ρ d β) :
    (rounds limit resolve fuel round program).exchanges ≤ Plan.cost merge program := by
  induction fuel generalizing round program with
  | zero => cases program <;> simp [rounds, Plan.cost]
  | succ fuel ih =>
    cases program with
    | done => simp [rounds, Plan.cost]
    | call call resume =>
      have u := unit round call
      cases h : (resolve round call).result with
      | error e => simp only [rounds, h, Plan.cost]; omega
      | ok node =>
        have eq := truth round call node h
        subst node
        have rest := ih (round + 1) (resume (merge call.level call.left call.right))
        simp only [rounds, h, Plan.cost]
        omega

def saplingResolve (exchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (context : SaplingTreeStaged.Context) (round : Nat) (call : SaplingTreeStaged.CompressionCall) :
    Metered SaplingTreeStaged.Error Zcash.Pools.Sapling.NoteTree.Node :=
  match SaplingTreeStaged.checkRequest context round call with
  | .error e => ⟨.error e, 0⟩
  | .ok request => ⟨(exchange request).bind (SaplingTreeStaged.checkReply request), 1⟩

def modernResolve (exchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (context : NoteTreeStaged.Context) (round : Nat) (call : NoteTreeStaged.CompressionCall) :
    Metered NoteTreeStaged.Error Zcash.Pools.Orchard.NoteTree.Node :=
  match NoteTreeStaged.checkRequest context round call with
  | .error e => ⟨.error e, 0⟩
  | .ok request => ⟨(exchange request).bind (NoteTreeStaged.checkReply request), 1⟩

def sapling (exchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (context : SaplingTreeStaged.Context) (inputs : Trees.Inputs) :=
  rounds .roundLimit (saplingResolve exchange context) SaplingTreeStaged.maxRounds 0 (Trees.saplingPlan inputs)

def modern (exchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (context : NoteTreeStaged.Context) (inputs : Trees.Inputs) :=
  rounds .roundLimit (modernResolve exchange context) NoteTreeStaged.maxRounds 0 (Trees.modernPlan inputs)

theorem sapling_erases (exchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (context : SaplingTreeStaged.Context) (inputs : Trees.Inputs) :
    (sapling exchange context inputs).result =
      SaplingTreeStaged.run (m := Id) exchange context (Trees.saplingPlan inputs) := by
  rw [sapling, rounds_erases]
  congr 1
  funext i c
  simp [SaplingTreeStaged.resolve, saplingResolve, bind, pure]
  split <;> simp_all

theorem modern_erases (exchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (context : NoteTreeStaged.Context) (inputs : Trees.Inputs) :
    (modern exchange context inputs).result =
      NoteTreeStaged.run (m := Id) exchange context (Trees.modernPlan inputs) := by
  rw [modern, rounds_erases]
  congr 1
  funext i c
  simp [NoteTreeStaged.resolve, modernResolve, bind, pure]
  split <;> simp_all

theorem sapling_bound (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (exchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (context : SaplingTreeStaged.Context) (inputs : Trees.Inputs)
    (truth : ∀ i c node, (saplingResolve exchange context i c).result = .ok node →
      node = Zcash.Pools.Sapling.NoteTree.combine pedersen c.level c.left c.right) :
    (sapling exchange context inputs).exchanges ≤
      32 * (3 + inputs.sapling.leaves.length) := by
  have b := rounds_bound (Zcash.Pools.Sapling.NoteTree.combine pedersen) .roundLimit
    (saplingResolve exchange context) (by intro i c; simp [saplingResolve]; split <;> simp)
    truth SaplingTreeStaged.maxRounds 0 (Trees.saplingPlan inputs)
  have p := Trees.sapling_plan_cost pedersen inputs
  exact Nat.le_trans b (by simpa [Zcash.Pools.Sapling.NoteTree.depth] using p)

theorem modern_bound (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (exchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (context : NoteTreeStaged.Context) (inputs : Trees.Inputs)
    (truth : ∀ i c node, (modernResolve exchange context i c).result = .ok node →
      node = Zcash.Pools.Orchard.NoteTree.combine sinsemilla c.level c.left c.right) :
    (modern exchange context inputs).exchanges ≤
      32 * (5 + inputs.orchard.leaves.length + inputs.ironwood.leaves.length) := by
  have b := rounds_bound (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) .roundLimit
    (modernResolve exchange context) (by intro i c; simp [modernResolve]; split <;> simp)
    truth NoteTreeStaged.maxRounds 0 (Trees.modernPlan inputs)
  have p := Trees.modern_plan_cost sinsemilla inputs
  exact Nat.le_trans b (by simpa [Zcash.Pools.Orchard.NoteTree.depth] using p)

theorem sapling_truth (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (exchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (truth : SaplingTreeStaged.Truthful pedersen exchange)
    (context : SaplingTreeStaged.Context) (round : Nat) (call : SaplingTreeStaged.CompressionCall)
    (node : Zcash.Pools.Sapling.NoteTree.Node)
    (sent : (saplingResolve exchange context round call).result = .ok node) :
    node = Zcash.Pools.Sapling.NoteTree.combine pedersen call.level call.left call.right := by
  cases check : SaplingTreeStaged.checkRequest context round call with
  | error e => simp [saplingResolve, check] at sent
  | ok request =>
    have site : request.call = call := by
      unfold SaplingTreeStaged.checkRequest at check
      split at check <;> cases check <;> rfl
    cases reply : exchange request with
    | error e => simp [saplingResolve, check, reply, Except.bind] at sent
    | ok replies =>
      have received : SaplingTreeStaged.checkReply request replies = .ok node := by
        simpa [saplingResolve, check, reply, Except.bind] using sent
      match replies with
      | [r] =>
        by_cases same : r.echo = request
        · have value := truth request [r] reply r (by simp) same
          rw [site] at value
          simpa [SaplingTreeStaged.checkReply, same, value,
            Zcash.Pools.Sapling.NoteTree.combine] using received.symm
        · simp [SaplingTreeStaged.checkReply, same] at received
      | [] | _ :: _ :: _ => cases received

theorem modern_truth (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (exchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (truth : NoteTreeStaged.Truthful sinsemilla exchange)
    (context : NoteTreeStaged.Context) (round : Nat) (call : NoteTreeStaged.CompressionCall)
    (node : Zcash.Pools.Orchard.NoteTree.Node)
    (sent : (modernResolve exchange context round call).result = .ok node) :
    node = Zcash.Pools.Orchard.NoteTree.combine sinsemilla call.level call.left call.right := by
  cases check : NoteTreeStaged.checkRequest context round call with
  | error e => simp [modernResolve, check] at sent
  | ok request =>
    have site : request.call = call := by
      unfold NoteTreeStaged.checkRequest at check
      split at check <;> cases check <;> rfl
    cases reply : exchange request with
    | error e => simp [modernResolve, check, reply, Except.bind] at sent
    | ok replies =>
      have received : NoteTreeStaged.checkReply request replies = .ok node := by
        simpa [modernResolve, check, reply, Except.bind] using sent
      match replies with
      | [r] =>
        by_cases same : r.echo = request
        · have value := truth request [r] reply r (by simp) same
          rw [site] at value
          simpa [NoteTreeStaged.checkReply, same, value,
            Zcash.Pools.Orchard.NoteTree.combine, Zcash.Pools.Orchard.NoteTree.compress] using received.symm
        · simp [NoteTreeStaged.checkReply, same] at received
      | [] | _ :: _ :: _ => cases received

/-- Production sequencing: the second channel is reached only after the
first channel and its construction result both succeed. -/
def run (se : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (me : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context) (inputs : Trees.Inputs) :
    Except Trees.RunError (Triple Zcash.Validation.Historical.TreeState) × Nat × Nat :=
  let s := sapling se sc inputs
  match s.result with
  | .error e => (.error (.saplingProvider e), s.exchanges, 0)
  | .ok (.error e) => (.error (.construction e), s.exchanges, 0)
  | .ok (.ok tree) =>
    let m := modern me mc inputs
    match m.result with
    | .error e => (.error (.modernProvider e), s.exchanges, m.exchanges)
    | .ok (.error e) => (.error (.construction e), s.exchanges, m.exchanges)
    | .ok (.ok (orchard, ironwood)) => (.ok ⟨tree, orchard, ironwood⟩, s.exchanges, m.exchanges)

theorem run_erases (se : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (me : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context) (inputs : Trees.Inputs) :
    (run se me sc mc inputs).1 = Trees.run (m := Id) se me sc mc inputs := by
  simp only [run, Trees.run, sapling_erases, modern_erases]
  cases (SaplingTreeStaged.run (m := Id) se sc (Trees.saplingPlan inputs)) with
  | error e => rfl
  | ok r =>
    cases r with
    | error e => rfl
    | ok s =>
      cases (NoteTreeStaged.run (m := Id) me mc (Trees.modernPlan inputs)) with
      | error e => rfl
      | ok r => cases r <;> rfl

theorem source_bound
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (se : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (me : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (st : SaplingTreeStaged.Truthful pedersen se) (mt : NoteTreeStaged.Truthful sinsemilla me)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    {s : State} {rows : List Events} {inputs : Trees.Inputs}
    (prepared : Trees.prepare s rows = .ok inputs) :
    (run se me sc mc inputs).2.1 ≤ 32 * (3 + (commitments .sapling rows).length) ∧
    (run se me sc mc inputs).2.2 ≤
      32 * (5 + (commitments .orchard rows).length + (commitments .ironwood rows).length) := by
  have sources := Trees.prepare_sources prepared
  have sl : inputs.sapling.leaves.length = (commitments .sapling rows).length := by
    simpa using congrArg List.length sources.1
  have ol : inputs.orchard.leaves.length = (commitments .orchard rows).length := by
    simpa using congrArg List.length sources.2.2.2.2.2.2.1
  have il : inputs.ironwood.leaves.length = (commitments .ironwood rows).length := by
    simpa using congrArg List.length sources.2.2.2.2.2.2.2.2.2.2.1
  have sb := sapling_bound pedersen se sc inputs (sapling_truth pedersen se st sc)
  have mb := modern_bound sinsemilla me mc inputs (modern_truth sinsemilla me mt mc)
  rw [sl] at sb
  rw [ol, il] at mb
  simp only [run]
  split <;> simp_all
  split <;> simp_all
 end Zcash.Experimental.NU8.Resources.TreeRoute
