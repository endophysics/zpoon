module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Validation.Historical.ConcreteBlakeProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Primitives.Blake2b256.Compression.Constants
import all Zcash.Primitives.Blake2b256.Compression.Exec
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Spec
import all Zcash.Primitives.Blake2b256.Exec
import all Zcash.Primitives.Blake2b256.Model
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
-- END generated private audit imports

namespace Tests.ConcreteBlakeDependencies

open Lean Elab Command
open Zcash.Validation.Historical
open Zcash.Validation.Historical.ConcreteBlake
open Zcash.Primitives
open Zcash.Primitives.Historical

private meta def dependencies (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut pending := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if let some info := env.find? name then
      for dependency in info.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          pending := pending.push dependency
  return seen

private meta partial def containsAny (names : List Name) (e : Expr) : Bool :=
  match e with
  | .const name _ => names.contains name
  | .app f a => containsAny names f || containsAny names a
  | .lam _ t b _ | .forallE _ t b _ => containsAny names t || containsAny names b
  | .letE _ t v b _ => containsAny names t || containsAny names v || containsAny names b
  | .mdata _ b | .proj _ _ b => containsAny names b
  | _ => false

/-- Inspect every explicit or implicit premise, not the conclusion. -/
private meta partial def forbiddenPremise (names : List Name) (type : Expr) : Bool :=
  match type with
  | .forallE _ domain body _ => containsAny names domain || forbiddenPremise names body
  | .mdata _ body => forbiddenPremise names body
  | _ => false

run_cmd do
  let env ← getEnv
  let forbidden := [``Blake2b256.Interpretation, ``Blake2b256.Batch.Truthful,
    ``HistoricalProviderContract, ``SourceNativeJob, ``ExactNativeMeanings,
    ``CheckedHistory.ExactRemainingNativeMeanings]
  let checks := [
    (``validateExact_source, [``validateExact, ``Blake2b256.hash_eq_model,
      ``MixedBlockValidation.validateExact_success_source, ``MixedBlockValidation.finish,
      ``ScriptExecution.check, ``SaplingAuthorization.check, ``SaplingTreeValidation.plan]),
    (``validateExactM_step, [``validateExactM, ``prepareExactM, ``finishM,
      ``MixedBlockValidation.prepareExactM, ``MixedBlockValidation.finishM]),
    (``Step.mixed, [``exchange_truth, ``history_truth, ``Blake2b256.ideal_hash_truthful,
      ``Blake2b256.hash_eq_model, ``prepareExactM, ``finishM]),
    (``Step.source, [``Step.mixed, ``UtxoProvenance.MixedStepObservation.source,
      ``MixedBlockValidation.staged_success_source]),
    (``staged_success_pure, [``exchange_truth, ``history_truth,
      ``MixedBlockCommitments.Staged.decodeExactM_truthful, ``MixedBlockValidation.finishM_success_truthful,
      ``MixedBlockValidation.finishM, ``ScriptExecution.checkM, ``SaplingAuthorization.checkM]),
    (``Step.checked, [``Step.mixed, ``MixedBlockValidation.finish_scripts,
      ``MixedBlockValidation.finish_sapling, ``MixedBlockValidation.checkHeader_success_source]),
    (``Step.saplingTree, [``Step.mixed, ``MixedBlockValidation.finish_success_plans,
      ``SaplingTreeValidation.plan])]
  for (claim, needed) in checks do
    let some (.thmInfo info) := env.find? claim | throwError "not a theorem: {claim}"
    if forbiddenPremise forbidden info.type then
      throwError "concrete theorem has a forbidden caller premise: {claim}"
    let used := dependencies env claim
    for symbol in needed do
      unless used.contains symbol do throwError "concrete theorem omitted {symbol}: {claim}"
    let axioms ← collectAxioms claim
    for axiomName in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName}: {claim}"
    logInfo m!"CONCRETE_BLAKE_TYPE {claim}: {info.type}"
    IO.println s!"CONCRETE_BLAKE_TYPE_HASH {claim} {info.type.hash}"
    IO.println s!"CONCRETE_BLAKE_AUDIT {claim}; axioms {axioms}"
  -- Audit the public staged constructor too: it may retain SHA/note truth,
  -- but it must not admit a BLAKE interpretation or truth premise.
  let some info := env.find? ``Step.staged | throwError "missing staged constructor"
  if forbiddenPremise forbidden info.type then
    throwError "concrete staged observation regained a covered hash premise"
  logInfo m!"CONCRETE_BLAKE_STAGED_TYPE {info.type}"
  -- Freeze the elaborated public types, including both constructor premises.
  -- This complements the structural walk, which intentionally does not unfold
  -- arbitrary proposition aliases in caller-controlled premise types.
  let typeContract : List (Name × UInt64) := [
    (``validateExact_source, 3216127618), (``validateExactM_step, 4175089618),
    (``Step.mixed, 951922165),
    (``Step.source, 3370660549), (``staged_success_pure, 2194280524),
    (``Step.checked, 2384511729), (``Step.saplingTree, 1922249926),
    (``Step.pure, 3002329548), (``Step.staged, 375688915)]
  for (decl, expected) in typeContract do
    let some ci := env.find? decl | throwError "missing public declaration {decl}"
    unless ci.type.hash == expected do
      throwError "public type contract changed: {decl}; got {ci.type.hash}, expected {expected}"
  IO.println "CONCRETE_BLAKE_TYPE_CONTRACT_OK"
  let synthetic := Expr.forallE `bad (.const ``Blake2b256.Batch.Truthful []) (.sort .zero) .default
  unless forbiddenPremise forbidden synthetic do
    throwError "premise rejection self-test failed"
  IO.println "CONCRETE_BLAKE_PREMISE_REJECTION_OK"

#print axioms Zcash.Validation.Historical.ConcreteBlake.validateExact_source
#print axioms Zcash.Validation.Historical.ConcreteBlake.Step.source
#print axioms Zcash.Validation.Historical.ConcreteBlake.staged_success_pure

end Tests.ConcreteBlakeDependencies
