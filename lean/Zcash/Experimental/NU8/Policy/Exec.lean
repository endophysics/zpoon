module

public import Zcash.Experimental.NU8.Policy.Preflight
public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Experimental.NU8.Authorization.LegacyExec
public import Zcash.Experimental.NU8.Authorization.PQ.Coverage

@[expose] public section

namespace Zcash.Experimental.NU8.Policy
open Zcash.Types Zcash.Primitives Zcash.Experimental.NU8.Authorization

structure Request where
  deployment : Deployment
  input : Block.Input
  parent : Coins.Parent
  funding : Fees.Scope

def Request.ofState (state : Zcash.Validation.Historical.State) (stop : Option Nat)
    (input : Block.Input) (parent : Coins.Parent) (funding : Fees.Scope) : Request :=
  ⟨⟨Retained.ofState state, stop⟩, input, parent, funding⟩

/-- Internal work shared with the state adapter. It contains a provisional
resolver table. It is not the public result and is never the published cut. -/
structure Prepared where
  flight : Flight
  block : Block.Result
  header : Block.Checked
  request : Coins.Request
  proposal : Coins.Proposal

structure Answers where
  legacy : Legacy.Transcript
  pq : PQ.Transcript

structure PolicyChecked where
  context : Context
  fingerprint : Hash32
  headerId : Hash32
  charges : Charges

def PolicyChecked.obligations (_ : PolicyChecked) := outstanding

abbrev Builder := Block.Plan → Except Block.Error Block.Result

def pureBuilder (sha : Sha256.Interpretation) (q : Block.Input) : Builder :=
  Block.construct sha Blake2b256.Model.hash q.job

def stagedBuilder (send : Block.Staged.ShaExchange) (q : Block.Input) : Builder :=
  Block.Staged.build (Block.Staged.shaChannel q.job send)
    (Block.Staged.blakeChannel q.job Block.Staged.localBlake) q.job

def checkUniqueFrom : Nat → Coins.Ids → List Block.Row → Except Failure Unit
  | _, _, [] => .ok ()
  | i, seen, r :: rs =>
    if r.txid ∈ seen then .error (.resolver (.rule (.transaction i .duplicate)))
    else checkUniqueFrom (i + 1) (seen.insert r.txid) rs

def checkUnique (rows : List Block.Row) : Except Failure Unit :=
  checkUniqueFrom 0 ∅ rows

private theorem checkUniqueFrom_iff (i : Nat) (seen : Coins.Ids) (rs : List Block.Row) :
    checkUniqueFrom i seen rs = .ok () ↔
      (rs.map Block.Row.txid).Nodup ∧ ∀ r ∈ rs, r.txid ∉ seen := by
  induction rs generalizing i seen with
  | nil => simp [checkUniqueFrom]
  | cons r rs ih =>
    simp only [checkUniqueFrom, List.map_cons, List.nodup_cons,
      List.mem_cons, forall_eq_or_imp]
    by_cases found : r.txid ∈ seen
    · simp [found]
    · simp only [found, ↓reduceIte, ih, Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
        not_or, not_false_eq_true, true_and, List.mem_map, not_exists, not_and]
      constructor
      · rintro ⟨nodup, all⟩
        exact ⟨⟨fun row mem eq => (all row mem).1 eq.symm, nodup⟩, fun row mem => (all row mem).2⟩
      · rintro ⟨⟨fresh,nodup⟩,all⟩
        exact ⟨nodup, fun row mem => ⟨fun eq => fresh row mem eq.symm, all row mem⟩⟩

theorem checkUnique_iff (rs : List Block.Row) (u : Unit) :
    checkUnique rs = .ok u ↔ (rs.map Block.Row.txid).Nodup := by
  cases u
  simp [checkUnique, checkUniqueFrom_iff]

/-- Shared post-preflight consumer. The parameters of `Resolver.request`,
including the selection of every signing site, do not come from a caller. -/
def resolve (q : Request) (f : Flight) (build : Builder) : Except Failure Prepared := do
  if q.parent.economics.cut ≠ f.context.block.cut then throw .resolverContext
  let b ← (build f.plan).mapError (fun _ => .buildProvider)
  let checked ← (Block.check Blake2b256.Model.hash f.context.block b).mapError .header
  checkUnique b.rows
  let r ← (Block.Resolver.request b f.context.block q.parent q.funding q.input.job q.input.budget).mapError
    .resolverRequest
  let out ← (Authorization.submit f.context.profile r).2.mapError .resolver
  return ⟨f,b,checked,r,out⟩

def prepare (q : Request) (build : Builder) : Except Failure Prepared :=
  preflight q.deployment q.input >>= fun f => resolve q f build

/-- No final authorization answers are needed to start candidate preparation. -/
def prepareState (sha : Sha256.Interpretation) (state : Zcash.Validation.Historical.State)
    (stop : Option Nat) (input : Block.Input) (parent : Coins.Parent) (funding : Fees.Scope) :=
  prepare (.ofState state stop input parent funding) (pureBuilder sha input)

def legacyError : Legacy.Error → Failure
  | .script tx input cause => .authorization (.legacyScript tx input cause)
  | e => .authorization (.legacyAssociation e)

def pqError : PQ.Error → Failure
  | .unsupported => .authorization .unsupported
  | .script tx input cause => .authorization (.pqScript tx input cause)
  | e => .authorization (.pqAssociation e)

/-- Replay on the proposal for which the work was collected. No second
resolution or separately supplied cost is permitted on this path. -/
def finish (p : Prepared) (build : PQ.Build) (a : Answers) : Except Failure PolicyChecked := do
  let profile := p.flight.context.profile
  let _ ← (Legacy.finish profile p.request p.proposal a.legacy).mapError legacyError
  let pq ← (PQ.finish ⟨Legacy.binding profile p.request,build⟩ p.proposal a.pq).mapError pqError
  let cost ← (charge p.flight.context.source p.flight.transactions p.proposal pq.records).mapError .resource
  return ⟨p.flight.context,p.block.fingerprint,p.block.headerId,cost⟩

def retain (q : Request) (outcome : Except Failure PolicyChecked) := (q.parent, outcome)

def submitWith (builder : Builder) (q : Request) (build : PQ.Build) (a : Answers) :
    Coins.Parent × Except Failure PolicyChecked :=
  retain q (prepare q builder >>= fun p => finish p build a)

def submit (sha : Sha256.Interpretation) (q : Request) := submitWith (pureBuilder sha q.input) q

def staged (send : Block.Staged.ShaExchange) (q : Request) := submitWith (stagedBuilder send q.input) q

/-- A new job even after refusal. A caller resuming a retained session passes
its next generation, not a transaction-supplied branch or an earlier job. -/
def attempt (next : Nat) (send : Block.Staged.ShaExchange) (q : Request) (build : PQ.Build) (a : Answers) :=
  (next + 1, staged send {q with input := {q.input with job := next}} build a)

end Zcash.Experimental.NU8.Policy
