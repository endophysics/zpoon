import Lean
import Zcash.Runtime.Historical.MixedBlockProbe

namespace Tests.ConcreteBlakeRuntime
open Lean Elab Command
open Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256

private def visible (name : Name) : Name := (privateToUserName? name).getD name

/-- Follow the actual bodies, not imports or declaration types alone. Lean's
IO and scalar primitives remain trusted, not alternative Zcash hash providers. -/
private def calls (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.defnInfo d) := env.find? n then
      for dep in d.value.getUsedConstants do
        if (`Zcash).isPrefixOf (visible dep) then stack := stack.push dep
  return seen

run_cmd do
  let env ← getEnv
  let used := calls env ``MixedBlockProbe.run
  for n in used do
    let some info := env.find? n | throwError "missing runtime dependency: {n}"
    if info.isUnsafe || (Compiler.getImplementedBy? env n).isSome || (getExternAttrData? env n).isSome then
      throwError "unreviewed Zcash runtime substitution: {n}"
    if let .defnInfo d := info then
      if d.value.hasSorry then throwError "admitted runtime body: {n}"
  let checks := [
    (`Zcash.Runtime.Historical.MixedBlockProbe.serveCheckedHistory,
      [``MixedBlockValidation.prepareExactM, ``MixedBlockValidation.publishState,
       ``SaplingTreePureReplay.concreteExact, ``ConcreteBlake.validateExact,
       `Zcash.Runtime.Historical.MixedBlockProbe.localBatch, `Zcash.Runtime.Historical.MixedBlockProbe.finish]),
    (`Zcash.Runtime.Historical.MixedBlockProbe.localBatch,
      [``ConcreteBlake.exchange, ``Zcash.Runtime.SignatureDigest.envelope]),
    (`Zcash.Runtime.Historical.MixedBlockProbe.finish,
      [``MixedBlockValidation.finishM, ``History.concreteExchange, ``History.Backend.exchange,
       ``ScriptTrace.capture, ``ScriptTrace.Capture.exchange, ``ScriptTrace.Capture.exhausted,
       ``ScriptExecution.checkM, ``SaplingAuthorization.checkM, ``IronwoodRecovery.check,
       ``SaplingTreeValidation.plan, ``SaplingTreeStaged.run, ``MixedBlockValidation.compareSapling,
       ``NoteTreeStaged.run, ``HistoryStaged.run, ``Batch.check]),
    (``ScriptTrace.answer, [``ScriptBackend.Backend.call, ``ScriptBackend.Backend.blake,
       ``ScriptBackend.Backend.localBlake, ``ConcreteBlake.exchange]),
    (``ScriptTrace.Capture.exchange, [``ScriptBackend.Backend.localBlake, ``ConcreteBlake.exchange]),
    (``ScriptBackend.Backend.localBlake, [``ConcreteBlake.exchange]),
    (``History.concreteExchange, [``ConcreteBlake.historyExchange, ``ConcreteBlake.exchange]),
    (``ConcreteBlake.exchange, [``Zcash.Primitives.Blake2b256.hash, ``Compression.compress])]
  for (root, required) in checks do
    let some entry := used.toList.find? (fun n => visible n == root)
      | throwError "checked actor does not reach {root}"
    let deps := (calls env entry).toList.map visible
    for dep in required do
      unless deps.contains dep do throwError "concrete runtime omits {dep} from {root}"
    if [``ConcreteBlake.exchange, ``History.concreteExchange, ``ScriptBackend.Backend.localBlake,
        `Zcash.Runtime.Historical.MixedBlockProbe.localBatch].contains root then
      for forbidden in [``History.Backend.exchange, ``ScriptBackend.Backend.blake,
                         ``Zcash.Runtime.SignatureDigest.exchange] do
        if deps.contains forbidden then throwError "local hash reaches {forbidden}"
    IO.println s!"CONCRETE_BLAKE_RUNTIME {root} -> {required}"
  IO.println "CONCRETE_BLAKE_RUNTIME checked Zcash bodies: no unsafe, extern, implemented_by or sorry"

end Tests.ConcreteBlakeRuntime
