module

public import Zcash.Validation.Seeded.Spec
public import Zcash.Pools.Transparent.Exec

@[expose] public section

namespace Zcash.Validation.Seeded

open Zcash.Types Zcash.Pools.Transparent Zcash.Primitives.Transparent

/-- Resolve the input wire package before crossing into transparent validation. -/
def selectedMaturityPolicy (package : UInt8) : Except KernelError MaturityPolicy :=
  match Zcash.Upgrades.Seeded.selectMaturityPolicy package with
  | some policy => .ok policy
  | none => .error .unsupported

/-- The acceptance proof must use this actual checked state preparation under
the exact policy supplied to transparent validation. -/
def ExecutedPreparation : StatePreparation :=
  fun policy input prepared => prepareState policy input = .ok prepared

/-- Prepare a canonical plan with an already-resolved transparent policy. -/
def prepareWith (policy : MaturityPolicy) (input : PreparationInput) :
    Except KernelError Plan := do
  let prepared ← prepareState policy input
  canonicalPlan input prepared

/-- Resolve package selection once, then prepare using that exact policy. -/
def prepare (input : PreparationInput) : Except KernelError Plan := do
  let policy ← selectedMaturityPolicy input.package
  prepareWith policy input

/-- Resolve the wire package before applying the transparent coinbase helper. -/
def checkSelectedCoinbaseSpend (network package : UInt8) (height : UInt32) (utxo : Utxo)
    (hasTransparentOutputs : Bool) : Except KernelError Unit := do
  let policy ← selectedMaturityPolicy package
  checkCoinbaseSpend policy network height utxo hasTransparentOutputs

/--
`checkResults` is reached only after `finalize` has selected a canonical plan.
The refinement proves canonical job IDs injective, so this index performs one
full `Job` equality per result rather than rescanning every request.
-/
abbrev ExpectedJobIndex := Std.TreeMap Nat Job
abbrev ResultCountIndex := Std.TreeMap Nat Nat

structure ResultScan where
  counts : ResultCountIndex
  unexpected : Bool
  primitiveFailed : Bool
  rootResult : Option PrimitiveResult

/-- Empty indexed scan state: no result has been counted, rejected, or cached. -/
def emptyResultScan : ResultScan :=
  { counts := ∅
    unexpected := false
    primitiveFailed := false
    rootResult := none }

def expectedJobIndex (jobs : List Job) : ExpectedJobIndex :=
  jobs.foldr (fun job index => index.insert job.id.toNat job) ∅

def countAt (counts : ResultCountIndex) (id : Nat) : Nat :=
  match counts.get? id with
  | none => 0
  | some count => count

def scanOne (expected : ExpectedJobIndex) (result : PrimitiveResult) (state : ResultScan) :
    ResultScan :=
  let id := result.job.id.toNat
  match expected.get? id with
  | none =>
      { state with unexpected := true }
  | some job =>
      if result.job = job then
        let counts := state.counts.insert id (countAt state.counts id + 1)
        let rootResult :=
          if id = 0 then some result else state.rootResult
        letI : Decidable (PrimitiveOutputAccepted result) := by
          unfold PrimitiveOutputAccepted
          split <;> infer_instance
        if PrimitiveOutputAccepted result then
          { state with
            counts := counts
            rootResult := rootResult }
        else
          { state with
            counts := counts
            primitiveFailed := true
            rootResult := rootResult }
      else
        { state with unexpected := true }

def scanResults (expected : ExpectedJobIndex) : List PrimitiveResult → ResultScan →
    ResultScan
  | [], state => state
  | result :: remaining, state =>
      scanResults expected remaining (scanOne expected result state)

def checkIndexedCoverage (jobs : List Job) (counts : ResultCountIndex) :
    Except KernelError Unit :=
  go jobs
where
  go : List Job → Except KernelError Unit
    | [] => .ok ()
    | job :: remaining =>
        match countAt counts job.id.toNat with
        | 0 => .error .missingResult
        | 1 => go remaining
        | _ + 2 => .error .duplicateResult

def validateResults (jobs : List Job) (results : List PrimitiveResult) : Except KernelError ResultScan := do
  let expected := expectedJobIndex jobs
  let scan := scanResults expected results emptyResultScan
  checkIndexedCoverage jobs scan.counts
  if scan.unexpected then
    .error .unexpectedResult
  else if scan.primitiveFailed then
    .error .primitiveFailed
  else
    .ok scan

def checkResults (jobs : List Job) (results : List PrimitiveResult) : Except KernelError Unit := do
  let _ ← validateResults jobs results
  .ok ()
/--
Recheck the entire canonical plan and consume one successful primitive result for every request.
The root request's 32 bytes are interpreted as a little-endian `Hash32`.
-/
def finalize (input : PreparationInput) (plan : Plan) (results : List PrimitiveResult) :
    Except KernelError AcceptedTransition := do
  let canonical ← prepare input
  if plan = canonical then
    let scan ← validateResults canonical.jobs results
    match scan.rootResult with
    | none => .error .missingResult
    | some rootResult =>
        match Hash32.ofWireBytes rootResult.output with
        | none => .error .primitiveFailed
        | some commitment =>
            pure
              { plan := canonical
                results := results
                commitment := commitment }
  else
    .error .planMismatch

end Zcash.Validation.Seeded
