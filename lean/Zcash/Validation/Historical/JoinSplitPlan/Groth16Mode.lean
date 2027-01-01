module

public import Zcash.Primitives.Historical.Types

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Job Receipt)

/-- The selected verifier owner is independent of signature, tree and other
proof operations. Comparison deliberately retains the original native job. -/
inductive Groth16Mode where
  | native | standalone | compare
  deriving DecidableEq, BEq

namespace Groth16Mode

def name : Groth16Mode → String
  | .native => "native"
  | .standalone => "local"
  | .compare => "compare"

def isFlag (flag : String) : Bool :=
  flag == "--local-sprout-groth16" || flag == "--compare-sprout-groth16"

def select : List String → Option Groth16Mode
  | [] => some .native
  | ["--local-sprout-groth16"] => some .standalone
  | ["--compare-sprout-groth16"] => some .compare
  | _ => none

def external (mode : Groth16Mode) (job : Job) : Bool :=
  mode != .standalone || job.kind != .sproutGroth16

def wireJobs (mode : Groth16Mode) (jobs : List Job) : List Job :=
  if mode = .standalone then jobs.filter (external mode) else jobs

@[simp] theorem wireJobs_native (jobs : List Job) : wireJobs .native jobs = jobs := rfl

@[simp] theorem wireJobs_compare (jobs : List Job) : wireJobs .compare jobs = jobs := rfl

@[simp] theorem wireJobs_standalone (jobs : List Job) :
    wireJobs .standalone jobs = jobs.filter (fun j => j.kind != .sproutGroth16) := rfl

/-- The matching projection on the full internal receipt inventory. -/
def wireReceipts (mode : Groth16Mode) (rows : List Receipt) : List Receipt :=
  match mode with
  | .standalone => rows.filter (fun row => row.job.kind != .sproutGroth16)
  | _ => rows

theorem wireJobs_sublist (mode : Groth16Mode) (jobs : List Job) :
    (mode.wireJobs jobs).Sublist jobs := by
  cases mode <;> simp [List.filter_sublist]

end Groth16Mode
end Zcash.Validation.Historical.JoinSplitPlan
