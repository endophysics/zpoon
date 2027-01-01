module

public import Zcash.Runtime.Historical.BranchProbe

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.TypedSelection

open Zcash.Chain.Historical Zcash.Runtime
open WorkerPublication (AttemptContext persistAttempt chooseRetained sealSelected)

/-- The selected worker seam. Both transports use `perform` at these actual
checker, replay and mandatory attempt-spool operations. -/
def execute (p : BranchProbe.Providers) (context : AttemptContext) (spool : Report.Attempts)
    (failed : IO.Ref Bool) (run : SelectionProbe.Session) (command : SelectionProbe.Command) :
    IO SelectionProbe.Transition :=
  let wrap := persistAttempt context spool failed
  SelectionProbe.perform (fun n => wrap (BranchProbe.attemptWith p n (BranchProbe.withSelectedState p)))
    (chooseRetained p (BranchProbe.withSelectedState p) wrap) run command

/-- The acknowledged decision is the only result eligible for installation. -/
def runSealed (p : Providers) (context : AttemptContext) (spool : Report.Attempts)
    (failed : IO.Ref Bool) (run : SelectionProbe.Session) (command : SelectionProbe.Command) :
    IO (SelectionProbe.Transition × Bool) :=
  sealSelected spool failed (execute p context spool failed run command)
    (selectionEvidence run.book.current (some run) context.operation
      (historicalOutcome context.invocation context.owner context.operation))

end Zcash.Runtime.Historical.BranchProbe.TypedSelection
