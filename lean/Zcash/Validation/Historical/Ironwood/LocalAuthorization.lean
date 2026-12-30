module

public import Zcash.Validation.Historical.Ironwood.Input
public import Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Validation.Historical.Pallas.Realization
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Historical Zcash.Primitives.Ironwood Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization

/-- Comparison retains the native authorization inventory. Local-only mode
replaces only the covered proof role, not the signatures. -/
inductive ProofMode where
  | native | localOnly | compare
  deriving DecidableEq, BEq

def ProofMode.isFlag (flag : String) : Bool :=
  flag == "--local-ironwood" || flag == "--compare-ironwood"

def ProofMode.select : List String → Option ProofMode
  | [] => some .native
  | ["--local-ironwood"] => some .localOnly
  | ["--compare-ironwood"] => some .compare
  | _ => none

def ProofMode.name : ProofMode → String
  | .native => "native"
  | .localOnly => "local-ironwood"
  | .compare => "compare-ironwood"

def ProofMode.receiptMode (mode : ProofMode) (localSapling : Bool) : MixedBlockValidation.ReceiptMode :=
  match mode with
  | .localOnly => .actionLocal localSapling
  | _ => if localSapling then .localOnly else .native

namespace LocalAuthorization

/-- The selected checker is an explicit index so an unrelated checker cannot
justify the installed deployment's formal proof conclusion. -/
inductive Verdict where
  | accepted | invalid | unsupported
  deriving DecidableEq, BEq

inductive Error where
  | source (job : Job)
  | invalid (job : Job)
  | unsupported (job : Job)
  | disagreement (job : Job)
  deriving DecidableEq

/-- In a covered era each aggregate authorization job contributes exactly one
local proof; in earlier eras the original native jobs are unchanged. -/
def covered (era : Era) (job : Job) : Bool :=
  match job.kind with
  | .orchardVerify | .ironwoodVerify => era.hasIronwood
  | _ => false

def jobs (scope : MixedBlockValidation.Prepared) : List Job :=
  scope.prepared.jobs.filter (covered scope.prepared.era)

structure Site (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) where
  source : Occurrence
  plan : Plan
  kind : source.job.kind = source.pool.jobKind
  scheduled : source.job ∈ scope.prepared.jobs
  atTx : scope.commitments.projection.view.transactions[source.job.txIndex]? = some source.transaction.supported
  region : source.transaction.region source.pool = some source.component
  tail : source.component.tail = some source.tail
  revision : source.pool.revision scope.prepared.era = some .postNu63
  postNu63 : source.revision = .postNu63
  constructed : ∃ checked, buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
    Zcash.Primitives.Blake2b256.hash source = .ok checked ∧ checked.val = plan
  ran : check (input source plan) = .accepted

/-- Separate signature semantics. Neither role uses the aggregate proof
verdict. A provider interpretation must apply to the exact residual job. -/
structure Site.Signatures {check scope} (site : Site check scope) (algorithms : Algorithms) : Prop where
  spends : ∀ use ∈ site.plan.actions, algorithms.spendSignature use.inputs.rk site.plan.message
    (use.signature.extract site.source.transaction.bytes)
  binding : algorithms.bindingSignature site.plan.bindingKey site.plan.message site.source.bindingSignature

private def jobPool (job : Job) : Option {pool : Pool // job.kind = pool.jobKind} :=
  match job.kind with
  | .orchardVerify => some ⟨.orchard, rfl⟩
  | .ironwoodVerify => some ⟨.ironwood, rfl⟩
  | _ => none

private def modern (view : Zcash.Transaction.Supported.View) : Option {tx : TxView // tx.supported = view} :=
  match view with
  | .v5 tx => some ⟨.v5 tx, rfl⟩
  | .v6 tx => some ⟨.v6 tx, rfl⟩
  | _ => none

private def checkSite (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) (job : Job)
    (scheduled : job ∈ scope.prepared.jobs) : Except Error {site : Site check scope // site.source.job = job} := do
  let some pool := jobPool job | throw (.source job)
  match atView : scope.commitments.projection.view.transactions[job.txIndex]? with
  | none => throw (.source job)
  | some original =>
    let some tx := modern original | throw (.source job)
    match region : tx.val.region pool.val with
    | none => throw (.source job)
    | some component =>
      match tail : component.tail with
      | none => throw (.source job)
      | some auth =>
        if policy : pool.val.revision scope.prepared.era = some .postNu63 then
          let source : Occurrence := ⟨job, pool.val, .postNu63, tx.val, component, auth⟩
          match built : buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
              Zcash.Primitives.Blake2b256.hash source with
          | .error _ => throw (.source job)
          | .ok plan =>
            match ran : check (input source plan.val) with
            | .unsupported => throw (.unsupported job)
            | .invalid => throw (.invalid job)
            | .accepted =>
              pure ⟨⟨source, plan.val, pool.property, scheduled, atView.trans (congrArg some tx.property.symm), region, tail,
                policy, rfl, ⟨plan, built, rfl⟩, ran⟩, rfl⟩
        else throw (.unsupported job)

private def collect (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :
    (planned : List Job) → (∀ job ∈ planned, job ∈ scope.prepared.jobs) →
      Except Error {sites : List (Site check scope) // sites.map (·.source.job) = planned}
  | [], _ => .ok ⟨[], rfl⟩
  | job :: rest, scheduled => do
    let first ← checkSite check scope job (scheduled job (by simp))
    let later ← collect check scope rest (fun job mem => scheduled job (List.mem_cons_of_mem _ mem))
    return ⟨first.val :: later.val, by simp only [List.map_cons, first.property, later.property]⟩

/-- Ordered and exhaustive; no receipt or serialized claim is an input. -/
abbrev Inventory (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :=
  {sites : List (Site check scope) // sites.map (·.source.job) = jobs scope}

@[no_expose]
def run (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) : Except Error (Inventory check scope) :=
  collect check scope (jobs scope) (fun _ mem => (List.mem_filter.mp mem).1)

def compareError : Error → Error
  | .invalid job => .disagreement job
  | error => error

theorem Inventory.siteJob {check scope} (inventory : Inventory check scope) {site : Site check scope}
    (atSite : site ∈ inventory.val) : site.source.job ∈ jobs scope :=
  inventory.property ▸ List.mem_map_of_mem atSite

theorem Inventory.atJob {check scope} (inventory : Inventory check scope) {i : Nat} {job : Job}
    (atJob : (jobs scope)[i]? = some job) :
    ∃ site, inventory.val[i]? = some site ∧ site.source.job = job := by
  rw [← inventory.property, List.getElem?_map] at atJob
  cases h : inventory.val[i]? with
  | none => simp [h] at atJob
  | some site => exact ⟨site, rfl, by simpa [h] using atJob⟩

end LocalAuthorization
end Zcash.Validation.Historical.Ironwood
