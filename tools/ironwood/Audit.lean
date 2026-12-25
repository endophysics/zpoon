import Zcash.Meta.IronwoodAudit

open Lean

private def entry := `Zcash.Runtime.Ironwood.Main

/-- Inspect the compiled executable's real entry, not a local stand-in which
could still call the checker after the actual comparator stopped calling it. -/
unsafe def main : IO Unit := do
  enableInitializersExecution
  let env ← importModules (loadExts := true) (level := .private)
    #[{module := entry, importAll := true}] {}
  unless (env.getModuleIdxFor? `main).any (fun i => env.header.moduleNames[i]! == entry) do
    throw (IO.userError s!"main is not defined by {entry}")
  Core.CoreM.toIO' (Zcash.Meta.IronwoodAudit.exportClosure entry #[] #[`main] #[
    `Zcash.Validation.Historical.Ironwood.Replay.run,
    `Zcash.Validation.Historical.Ironwood.Replay.runInput,
    `Zcash.Primitives.Ironwood.Input.check,
    mkPrivateNameCore `Zcash.Validation.Historical.Ironwood.Replay
      `Zcash.Validation.Historical.Ironwood.Replay.supported?])
    {fileName := "IronwoodAudit", fileMap := default} {env}
