module

public import Zcash.Validation.Historical.Ironwood.Input
public import Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Validation.Historical.Pallas.Realization
public import Zcash.Validation.Historical.RedPallas.InputCheck
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Historical Zcash.Primitives.Ironwood Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization

/-- Comparison retains the native inventory. Proof-only mode replaces the
covered proof role; full-local mode replaces both proof and signatures. -/
inductive ProofMode where
  | native | localOnly | compare | fullLocal
  deriving DecidableEq, BEq

def ProofMode.isFlag (flag : String) : Bool :=
  flag == "--local-ironwood" || flag == "--compare-ironwood" || flag == "--local-action-authorization"

def ProofMode.select : List String → Option ProofMode
  | [] => some .native
  | ["--local-ironwood"] => some .localOnly
  | ["--compare-ironwood"] => some .compare
  | ["--local-action-authorization"] => some .fullLocal
  | _ => none

def ProofMode.name : ProofMode → String
  | .native => "native"
  | .localOnly => "local-ironwood"
  | .compare => "compare-ironwood"
  | .fullLocal => "local-action-authorization"

def ProofMode.receiptMode (mode : ProofMode) (localSapling : Bool) : MixedBlockValidation.ReceiptMode :=
  match mode with
  | .localOnly => .actionLocal localSapling
  | .fullLocal => .actionFull localSapling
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
  | invalidSignature (job : Job) (failure : RedPallas.Failure)
  | unsupported (job : Job)
  | disagreement (job : Job)
  deriving DecidableEq

/-- In a covered era each aggregate authorization job contributes exactly one
local proof; in earlier eras the original native jobs are unchanged. -/
abbrev covered := MixedBlockValidation.coveredActionJob

def jobs (scope : MixedBlockValidation.Prepared) : List Job :=
  scope.prepared.jobs.filter (covered scope.prepared.era)

structure CheckedOccurrence (check : Input → Verdict) (full : Bool) (source : Occurrence) where
  plan : Plan
  constructed : ∃ checked, buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
    Zcash.Primitives.Blake2b256.hash source = .ok checked ∧ checked.val = plan
  ran : check (input source plan) = .accepted
  signed : full = true → RedPallas.verifyInputs (Pallas.readback source plan) = .ok ()

/-- Verify the same locally built plan for both roles. Source/deployment
selection is done by the owning adapter; this operation consumes no receipt. -/
@[no_expose]
def checkOccurrence (check : Input → Verdict) (full : Bool) (source : Occurrence) :
    Except Error (CheckedOccurrence check full source) :=
  match built : buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
      Zcash.Primitives.Blake2b256.hash source with
  | .error _ => .error (.source source.job)
  | .ok plan =>
    match ran : check (input source plan.val) with
    | .unsupported => .error (.unsupported source.job)
    | .invalid => .error (.invalid source.job)
    | .accepted =>
      if enabled : full = true then
        match signed : RedPallas.verifyPlan source plan.val with
        | .error failure => .error (.invalidSignature source.job failure)
        | .ok () =>
          .ok ⟨plan.val, ⟨plan, built, rfl⟩, ran, fun _ => (RedPallas.verifyPlan_eq source plan.val).symm.trans signed⟩
      else .ok ⟨plan.val, ⟨plan, built, rfl⟩, ran, fun eq => False.elim (enabled eq)⟩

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
  signatureCheck : Option (PLift (RedPallas.verifyInputs (Pallas.readback source plan) = .ok ()))

/-- The selected site itself carries successful verification, not a native
receipt or a second message, key, or signature vector. -/
def Site.Full {check scope} (site : Site check scope) : Prop :=
  site.signatureCheck.isSome = true

theorem Site.signatureVerified {check scope} (site : Site check scope) (full : site.Full) :
    RedPallas.verifyInputs (Pallas.readback site.source site.plan) = .ok () := by
  cases h : site.signatureCheck with
  | none => simp [Site.Full, h] at full
  | some signed => exact signed.down

/-- Separate signature semantics, independent of the aggregate proof
verdict. Derive these locally on the full route; the proof-only route
requires an interpretation of the exact native residual job. -/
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

@[no_expose]
def checkSite (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared) (job : Job)
    (scheduled : job ∈ scope.prepared.jobs) :
    Except Error {site : Site check scope // site.source.job = job ∧ (full = true → site.Full)} := do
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
          let checked ← checkOccurrence check full source
          let sigs := if enabled : full = true then some (PLift.up (checked.signed enabled)) else none
          pure ⟨⟨source, checked.plan, pool.property, scheduled, atView.trans (congrArg some tx.property.symm),
            region, tail, policy, rfl, checked.constructed, checked.ran, sigs⟩,
            rfl, fun enabled => by simp [Site.Full, sigs, enabled]⟩
        else throw (.unsupported job)

private def collect (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared) :
    (planned : List Job) → (∀ job ∈ planned, job ∈ scope.prepared.jobs) →
      Except Error {sites : List (Site check scope) // sites.map (·.source.job) = planned ∧
        (full = true → ∀ site ∈ sites, site.Full)}
  | [], _ => .ok ⟨[], rfl, by simp⟩
  | job :: rest, scheduled => do
    let first ← checkSite check full scope job (scheduled job (by simp))
    let later ← collect check full scope rest (fun job mem => scheduled job (List.mem_cons_of_mem _ mem))
    return ⟨first.val :: later.val, by simp only [List.map_cons, first.property.1, later.property.1], by
      intro enabled site member
      rcases List.mem_cons.mp member with rfl | inLater
      · exact first.property.2 enabled
      · exact later.property.2 enabled site inLater⟩

/-- Ordered and exhaustive; no receipt or serialized claim is an input. -/
abbrev Inventory (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :=
  {sites : List (Site check scope) // sites.map (·.source.job) = jobs scope}

def Inventory.Full {check scope} (inventory : Inventory check scope) : Prop :=
  ∀ site ∈ inventory.val, site.Full

/-- Collect the ordered original occurrence list, requesting signatures only
for full-local execution. The check and the returned evidence share one plan. -/
@[no_expose]
def runFor (full : Bool) (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :
    Except Error (Inventory check scope) :=
  (collect check full scope (jobs scope) (fun _ mem => (List.mem_filter.mp mem).1)).map
    (fun checked => ⟨checked.val, checked.property.1⟩)

@[inline]
def run (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) : Except Error (Inventory check scope) :=
  runFor false check scope

theorem runFor_proofOnly (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :
    runFor false check scope = run check scope := rfl

theorem runFor_full {check scope inventory} (done : runFor true check scope = .ok inventory) :
    inventory.Full := by
  unfold runFor at done
  cases h : collect check true scope (jobs scope) (fun _ mem => (List.mem_filter.mp mem).1) with
  | error error => simp [h, Except.map] at done
  | ok checked =>
    simp [h, Except.map] at done
    subst inventory
    exact checked.property.2 rfl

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
