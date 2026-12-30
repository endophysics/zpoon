import Lean

open Lean

private def body (env : Environment) (owner n : Name) : IO Expr := do
  let some (.defnInfo info) := env.find? n | throw (IO.userError s!"missing worker definition: {n}")
  unless (env.getModuleIdxFor? n).any (fun i => env.header.moduleNames[i]! == owner) do
    throw (IO.userError s!"unexpected worker declaration owner: {owner}:{n}")
  unless info.safety == .safe && !info.value.hasSorry &&
      (Compiler.getImplementedBy? env n).isNone && (getExternAttrData? env n).isNone &&
      ((Compiler.CSimp.ext.getState env).map.find? n).isNone do
    throw (IO.userError s!"unchecked worker body substitution: {n}")
  return info.value

/-- Read the compiled actor entry. Check the first argument of the actual
session-runner application, not just presence of a checker name in `main`.
The composed finisher body is inspected separately by LocalAdoption. -/
unsafe def main : List String → IO Unit
  | [entry, runnerModule, runnerName] => do
    enableInitializersExecution
    let entry := entry.toName
    let runner := runnerName.toName
    let checkerModule := `Zcash.Validation.Historical.Ironwood.LocalDecision
    let checker := `Zcash.Validation.Historical.Ironwood.LocalDecision.check
    let env ← importModules (loadExts := true) (level := .private)
      #[{module := entry, importAll := true}] {}
    let expr ← body env entry `main
    let session ← body env runnerModule.toName runner
    let _ ← body env checkerModule checker
    let call (accepted : Bool) : Expr → Bool
      | .app (.const n _) arg => n == runner && arg.isConstOf checker == accepted
      | _ => false
    unless (expr.find? (call true)).isSome && (expr.find? (call false)).isNone do
      throw (IO.userError s!"{entry}: expected {runner} applied to {checker}")
    IO.println (Json.arr #[toJson entry.toString, toJson runner.toString, toJson checker.toString,
      toJson expr.hash.toNat, toJson session.hash.toNat]).compress
  | _ => throw (IO.userError "expected actor entry, runner owner and runner declaration")
