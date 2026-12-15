import Lean
import Zcash.Validation.Historical.MixedBlockValidationExec

open Lean Elab Command
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation

/- The declarations actually elaborated for each finisher must retain the
Sapling plan and its full-state comparison; the staged path must run it. -/
run_cmd do
  let env ← getEnv
  let cases := [(``finish, [``SaplingTreeValidation.plan, ``compareSapling]),
    (``finishM, [``SaplingTreeValidation.plan, ``SaplingTreeStaged.run, ``compareSapling])]
  for (root, needed) in cases do
    let mut seen : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let name := stack.back!
      stack := stack.pop
      if seen.contains name then continue
      seen := seen.insert name
      if let some info := env.find? name then
        for dep in info.getUsedConstantsAsSet do stack := stack.push dep
    for name in needed do
      unless seen.contains name do
        throwError "sapling-finisher {root} omits {name}"
    IO.println s!"sapling-finisher {root}"
