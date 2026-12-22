module

public import Zcash.Experimental.NU8.Acceptance.Progress

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Pools.Orchard
open Zcash.Validation.Historical (RecoveredOutput)

/-- A mathematical execution of the note algorithm. Each demanded operation
has a well-formed input and a successful result of its specified width. The
primitive interpretation is extensional in the encoded arguments, only at
these demands. No trace, SDK plaintext, projected note or job echo is given. -/
inductive RecoverySteps (p : Recovery.Primitives) : Recovery.Plan α → α → Prop where
  | done (a) : RecoverySteps p (.done a) a
  | ask (op : Recovery.Operation) (next : ByteArray → Recovery.Plan α) (out a)
      (valid : op.Valid) (width : out.size = op.width)
      (value : ∀ other : Recovery.Operation, other.Valid → op.role = other.role →
        op.input = other.input → other.eval (Economics.localPrimitives p) = some out)
      (rest : RecoverySteps p (next out) a) : RecoverySteps p (.request op next) a

theorem RecoverySteps.trace {p program a} (s : RecoverySteps (α := α) p program a) :
    ∃ cs, Economics.TraceRuns p program cs a ∧ Recovery.Truthful (Economics.localPrimitives p) cs := by
  induction s with
  | done a => exact ⟨[], .done a, by simp [Recovery.Truthful]⟩
  | ask op next out a valid width value rest ih =>
    obtain ⟨cs, runs, truth⟩ := ih
    let c : Recovery.Call := ⟨op.role, op.input, out⟩
    refine ⟨c :: cs, .request op next c cs a valid rfl rfl (value op valid rfl rfl) width runs, ?_⟩
    intro d mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact value
    · exact truth d tail

def Recoverable (p : Recovery.Primitives) (raw : ByteArray) (a : WireV5.Action.View) : Prop :=
  a.span.length = 820 ∧ ∃ n, RecoverySteps p (Recovery.plan (a.materialize raw)) n

def RecoverySource (m : Meaning) (p : Policy.Prepared) : Prop :=
  let job := Economics.recoveryJob p
  ∀ a ∈ job.actions, Recoverable m.recovery job.source.bytes a

private theorem realizeRows (p : Recovery.Primitives) (job : Economics.RecoveryJob)
    (i : Nat) (as : List WireV5.Action.View)
    (source : ∀ a ∈ as, Recoverable p job.source.bytes a) :
    ∃ ts os, Economics.CompleteRows p job.source.bytes job.rawSha256 job.branchId i as ts os ∧
      ∀ t ∈ ts, Recovery.Truthful (Economics.localPrimitives p) t.calls := by
  induction as generalizing i with
  | nil => exact ⟨[], [], .nil i, by simp⟩
  | cons a as ih =>
    obtain ⟨width, n, steps⟩ := source a (by simp)
    obtain ⟨cs, runs, truth⟩ := steps.trace
    obtain ⟨ts, os, rows, tail⟩ := ih (i+1) (fun b mem => source b (List.mem_cons_of_mem _ mem))
    let t : Recovery.Trace := ⟨job.rawSha256, job.branchId, i, a.span.extract job.source.bytes,
      cs, n.plaintext⟩
    refine ⟨t :: ts, n.project i :: os, .cons i a as t ts _ os n rfl rfl rfl rfl width runs
      rfl rfl rows, ?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact truth
    · exact tail u rest

theorem RecoverySource.realize {m p} (s : RecoverySource m p) :
    ∃ r : Economics.Replies, r.job = Economics.recoveryJob p ∧
      (let j := Economics.recoveryJob p
       Economics.CompleteRows m.recovery j.source.bytes j.rawSha256 j.branchId 0 j.actions
         r.ironwoodRecovery r.recoveredOutputs) ∧ Economics.truthful m.recovery r := by
  let j := Economics.recoveryJob p
  obtain ⟨ts, os, rows, truth⟩ := realizeRows m.recovery j 0 j.actions s
  exact ⟨⟨j,ts,os⟩, rfl, rows, fun t mem c atCall op _ => truth t mem c atCall op⟩

end Zcash.Experimental.NU8.Acceptance
