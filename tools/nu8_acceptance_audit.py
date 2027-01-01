#!/usr/bin/env python3
"""Kernel dependency audit for the opt-in NU8 acceptance route.

This does not build a catalog or prove that a dependency is semantically
necessary. Run after building the requested modules; --core deliberately does
not claim to audit the not-yet-joined full route.
"""
import argparse
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import subprocess
import sys

from lean_artifacts import module_files, require_package
from mutation_module_closure import Closure
from nu8_header_provider import verify as equihash

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Zcash.Experimental.NU8.Acceptance.'
CORE_MODULES = [PREFIX + x for x in ('ReadyProofs', 'Retained', 'State', 'Assembly')]
FULL_MODULES = ['Zcash.Experimental.NU8.Acceptance', 'Zcash.Runtime.NU8WireProofs',
                'Zcash.Runtime.NU8Acceptance', 'Zcash.Runtime.NU8AcceptanceProbe', 'Tests.NU8Witness.Witness']
WITNESS = 'Tests.NU8Witness.'
WITNESS_ROOTS = [WITNESS + name for name in (
    'enabled', 'cbId_eq', 'spendId_eq', 'cbAuth_eq', 'spendAuth_eq', 'combine_eq', 'authPair',
    'oldHash', 'firstHash', 'matchHeader', 'headerReady', 'eligible', 'framing', 'constructible',
    'resolve', 'component', 'walked', 'assessment', 'rows', 'selectedContext', 'resolutionFunding', 'paid',
    'effectsReady', 'extensionEmpty', 'initialMMR', 'initialFidelity',
    'pairFits', 'pairChild', 'cacheReady', 'firstCache', 'facts', 'quiet', 'base', 'active',
    'supplied', 'fromOrigin')]
WIRE_ROOTS = ['Zcash.Runtime.Historical.Protocol.' + x for x in (
    'decodeWireU32_iff', 'decodeWireI64_iff', 'decodeConsensus_optionalHeight_bounds',
    'Wire.decodeConsensus_iff', 'Wire.admissible_decode_iff')]
CORE_ROOTS = [PREFIX + x for x in ('validate', 'validateM', 'validate_steps', 'validateM_steps',
                                    'Retained.switchM', 'embed_exact', 'exact_inventory')]
FULL_ROOTS = [PREFIX + x for x in ('validate', 'validateM', 'validate_sound', 'validateM_sound',
                                    'validateM_local_sound', 'LocalEvidence.toEvidence', 'Transition.recovery_settlement',
                                    'Digest.sha_eq_model', 'Digest.concrete_truth', 'validateM_concreteSha_sound',
                                    'Execution.sound', 'Header.check_sound', 'Header.checkM_id',
                                    'Retained.switchM', 'embed_exact', 'exact_inventory', 'accept_history',
                                    'Chain.money', 'Chain.pool_lookup', 'Chain.live', 'Chain.pq_creator',
                                    'Source.conservation', 'switch_active', 'failure_retains',
                                    'validate_recorded', 'validateM_recorded', 'tree_progress',
                                    'Deployment.enabled_iff', 'Deployment.select_iff', 'Supported.select',
                                    'ActivationCut.no_reseed', 'ActivationCut.historicalWindow', 'Origin.lift',
                                    'Header.Admissible.recheck', 'PreparedSource.complete', 'PreparedSource.deferred',
                                    'ConstructibleState.complete', 'Admitted.authorized', 'realizing_provider',
                                    'scoped_complete', 'ScopedProgress.unique', 'admitted_progress',
                                    'Admitted.successor', 'activation_history',
                                    'Deployment.selected_wireRepresentable',
                                    'Header.prepare_deferred_cheap', 'Header.checkM_prepare_error',
                                    'Header.checkM_deferred_no_dispatch', 'canonical_tree_source',
                                    'History.CanonicalRequirements.admissible', 'Admitted.prescription_unique',
                                    'SourceArguments.Layout.readback', 'ShieldedSource.realize',
                                    'RecoverySource.realize', 'SourceReplies.Source.obligations',
                                    'SourceReplies.Source.admitted', 'SourceReplies.Active.transcript',
                                    'SourceHistory.Facts.construct', 'SourceHistory.Facts.admitted',
                                    'SourceHistory.active_admitted', 'SourceHistory.activation_and_spend')]
# Direct and transitive paths are distinguished. These are executable stages,
# not mere occurrences in the type of the corresponding declaration.
CORE_PATHS = {
    PREFIX + 'validate': [PREFIX + 'validateGuarded'],
    PREFIX + 'validateGuarded': [PREFIX + 'beginChecks', PREFIX + 'authorize', PREFIX + 'historyFor'],
    PREFIX + 'validateM': [PREFIX + 'Header.checkM', PREFIX + 'beginWithHeader',
                           PREFIX + 'authorize', PREFIX + 'historyFor'],
    PREFIX + 'Header.checkM': [PREFIX + 'Header.prepare', PREFIX + 'Header.complete'],
    PREFIX + 'authorize': [PREFIX + 'Transparent.check', PREFIX + 'MixedShielded.finish',
                           'Zcash.Experimental.NU8.Economics.finish'],
    PREFIX + 'Retained.switchM': [PREFIX + 'RetainedCore.switchM'],
}


def lean_name(name):
    return '`' + name


def source_controls():
    """Weaken one actual field at a time; keep all other arguments and fields."""
    text = (ROOT / 'lean/Zcash/Experimental/NU8/Acceptance/Source.lean').read_text()
    # Copy only the indented structure, not theorems about its projections.
    original = re.split(r'\n(?=\S)', text[text.index('structure Transition '):], maxsplit=1)[0]
    mutants = ['namespace Zcash.Experimental.NU8.Acceptance', 'open Zcash.Primitives ShieldedState']
    pairs = []
    for field, dep in [('header', 'Header.Source'), ('transparent', 'Transparent.Source'),
                       ('shielded', 'Coverage'), ('economic', 'Economics.Source'),
                       ('inventory', 'Live'), ('writes', 'Writes'), ('history', 'HistorySource')]:
        name = 'Missing_' + field
        weak, changed = re.subn(r'^  ' + field + r' : [^\n]+(?:\n    [^\n]*)*', '  ' + field + ' : True',
                                original, flags=re.MULTILINE)
        if changed != 1:
            raise ValueError('unable to isolate source field: ' + field)
        mutants.append(weak.replace('structure Transition ', 'structure ' + name + ' ', 1))
        obligation = PREFIX + dep if dep != 'Economics.Source' else 'Zcash.Experimental.NU8.Economics.Source'
        pairs.append('(``' + PREFIX + name + '.mk, `' + obligation + ')')
    mutants.append('end Zcash.Experimental.NU8.Acceptance')
    return '\n'.join(mutants), ',\n      '.join(pairs)


def audit_source(modules, roots, full):
    closure = Closure(ROOT, modules, None, package_audit=True)
    mutants, pairs = source_controls() if full else ('', '')
    imports = ''.join('import all ' + m + '\n' for m in closure.order)
    audit_roots = ', '.join(map(lean_name, roots + (WIRE_ROOTS + WITNESS_ROOTS if full else [])))
    checks = ''.join('  requireBody env ' + lean_name(root) + ' [' +
                     ', '.join(map(lean_name, deps)) + ']\n'
                     for root, deps in CORE_PATHS.items())
    checks += ''.join('  requireDirect env ' + lean_name(PREFIX + root) + ' [' +
                      ', '.join(map(lean_name, CORE_PATHS[PREFIX + root])) + ']\n'
                      for root in ('validate', 'validateGuarded', 'validateM', 'Header.checkM'))
    if full:
        for root, deps in {
                'validateM_local_sound': ['validateM_sound', 'LocalEvidence.toEvidence'],
                'validateM_concreteSha_sound': ['validateM_sound', 'Digest.concrete_truth'],
                'Digest.concrete_truth': ['Digest.sha_eq_model', 'Digest.truth'],
                'scoped_complete': ['PreparedSource.complete', 'ConstructibleState.complete',
                                    'Admitted.authorized', 'issue_progress'],
                'PreparedSource.complete': ['Framing.complete', 'Resolution.prepare', 'Resolution.staged',
                                            'pureBuilder_complete', 'stagedBuilder_complete', 'headerMatch_complete'],
                'ConstructibleState.complete': ['effects_tree_prescribed', 'History.Admissible.complete'],
                'Admitted.authorized': ['AuthorizationProgress.transparent_complete',
                                        'AuthorizationProgress.ShieldedPreparation.planned_complete',
                                        'AuthorizationProgress.shielded_finish_complete', 'finish_resolution'],
                'issue_progress': ['Header.Admissible.complete'],
                'admitted_progress': ['scoped_complete', 'realizing_provider'],
                'Admitted.successor': ['admitted_progress', 'validateM_sound'],
                'activation_history': ['Origin.fidelity', 'Admitted.successor', 'Chain.fidelity'],
                'Admitted.prescription_unique': ['PreparedSource.view_unique', 'PreparedSource.block_unique',
                                                 'admitted_progress', 'ScopedProgress.source_unique'],
                'SourceReplies.Source.obligations': ['SourceReplies.SourceFor.obligations',
                                                      'ShieldedSource.realize', 'RecoverySource.realize'],
                'SourceHistory.Facts.construct': ['canonical_tree_source', 'History.CanonicalRequirements.admissible'],
                'SourceHistory.Facts.admitted': ['SourceHistory.Facts.construct', 'SourceReplies.Source.admitted'],
                'SourceHistory.active_admitted': ['SourceHistory.Facts.admitted', 'SourceReplies.Active.transcript'],
                'SourceHistory.activation_and_spend': ['SourceHistory.Facts.admitted', 'Origin.fidelity',
                                                       'SourceHistory.active_admitted', 'activation_history'],
        }.items():
            checks += '  requireDirect env `' + PREFIX + root + ' [' + ', '.join(
                lean_name(PREFIX + dep) for dep in deps) + ']\n'
        for root, deps in {
                'resolve': ['resolutionFunding'],
                'component': ['walked', 'assessment', 'selectedContext'],
                'facts': ['framing', 'matchHeader', 'headerReady', 'constructible', 'resolve', 'component', 'paid',
                          'effectsReady', 'extensionEmpty', 'cacheReady'],
                'supplied': ['facts', 'initialFidelity', 'initialMMR', 'base', 'active', 'carry', 'reset'],
                'fromOrigin': ['facts', 'base', 'active', 'reset'],
        }.items():
            checks += '  requireDirect env `' + WITNESS + root + ' [' + ', '.join(
                lean_name(WITNESS + dep) for dep in deps) + ']\n'
        checks += ('  requireDirect env `Tests.NU8Witness.supplied [``SourceHistory.Facts.admitted, '
                   '``SourceHistory.active_admitted, ``Admitted.successor]\n'
                   '  requireDirect env `Tests.NU8Witness.fromOrigin [``SourceHistory.activation_and_spend]\n'
                   '  for n in [`Tests.NU8Witness.facts, `Tests.NU8Witness.base, `Tests.NU8Witness.active, '
                   '`Tests.NU8Witness.supplied, `Tests.NU8Witness.fromOrigin] do auditWitness env n\n')
        checks += ('  requireDirect env ``Digest.sha_eq_model [``Zcash.Primitives.Sha256.hash_eq_model]\n'
                   '  requireType env ``validateM_concreteSha_sound [``Meaning.concreteSha, ``Digest.send, '
                   '``Digest.sha, ``validateM, ``Source, ``Evidence, ``Fidelity]\n'
                   '  requireBody env `main [``Digest.send, ``Digest.sha, ``Zcash.Primitives.Sha256.hash, '
                   '``Zcash.Primitives.Sha256.Fips.Fast.sha256]\n')
        checks += ('  requireDirect env ``LocalEvidence.toEvidence '
                   '[``Zcash.Experimental.NU8.Authorization.PQ.Bonsai.local_refines]\n'
                   '  requireBody env `main [`Zcash.Experimental.NU8.Authorization.PQ.Bonsai.verify, '
                   '`Zcash.Experimental.NU8.Authorization.PQ.Bonsai.concrete, '
                   '`Zcash.Primitives.Blake2b.hash512, `Zcash.Primitives.Blake2s256.hash]\n')
        checks += ('  auditPremises env\n'
                   '  requireBody env `' + PREFIX + 'ScopedProgress [`' + PREFIX + 'validate, `'
                   + PREFIX + 'validateM, `' + PREFIX + 'Prescription.after]\n')
        checks += ('  requireBody env `main [`Zcash.Runtime.NU8Acceptance.run, '
                   + lean_name(PREFIX + 'validateM') + ', '
                   + lean_name(PREFIX + 'Retained.switchM') + ']\n'
                   '  requireType env `' + PREFIX + 'Transition.mk ['
                   + ', '.join(map(lean_name, [PREFIX + x for x in
                       ('Original', 'Header.Source', 'Transparent.Source', 'Coverage',
                        'Live', 'Writes', 'HistorySource')] +
                       ['Zcash.Experimental.NU8.Economics.Source'])) + ']\n'
                   '  requireType env `' + PREFIX + 'Coverage.mk ['
                   + ', '.join(map(lean_name, [PREFIX + 'MixedShielded.' + x for x in
                       ('Covered', 'Verified', 'NativeFoldMeaning', 'NativeEncodingMeaning')] +
                       ['Zcash.Experimental.NU8.Authorization.Shielded.Inventory'])) + ']\n'
                   '  requireType env `' + PREFIX + 'validate_sound [`' + PREFIX + 'Source]\n'
                   '  requireType env `' + PREFIX + 'validateM_sound [`' + PREFIX + 'Source]\n'
                   '  requireDirect env `' + PREFIX + 'validate_sound [`' + PREFIX + 'validate_steps, `'
                   + PREFIX + 'Execution.sound]\n'
                   '  requireDirect env `' + PREFIX + 'validateM_sound [`' + PREFIX + 'validateM_steps, `'
                   + PREFIX + 'Execution.sound]\n'
                   '  requireBody env `' + PREFIX + 'Source [`' + PREFIX + 'Transition]\n'
                   '  controls env\n')
    return '''module
import Lean
import Lean.Util.CollectAxioms
meta import Zcash.Meta.CompilerLowering
''' + imports + mutants + '''
namespace AcceptanceAudit
open Lean Elab Command
private meta def visible (n : Name) : Name := (privateToUserName? n).getD n
private meta def bodyClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      let value := match info with
        | .defnInfo d => some d.value
        | .opaqueInfo d => some d.value
        | _ => none
      if let some value := value then
        for dep in value.getUsedConstants do
          if (`Zcash).isPrefixOf (visible dep) then
            todo := todo.push dep
  return seen
private meta def requireBody (env : Environment) (root : Name) (required : List Name) : CommandElabM Unit := do
  unless (env.find? root).isSome do throwError "missing root {root}"
  let deps := (bodyClosure env root).toList.map visible
  for n in required do
    unless deps.contains n do throwError "{root} omits body dependency {n}"
    IO.println s!"PATH {root} -> {n}"
private meta def requireDirect (env : Environment) (root : Name) (required : List Name) : CommandElabM Unit := do
  let some info := env.find? root | throwError "missing declaration {root}"
  let some value := info.value? (allowOpaque := true) | throwError "missing body {root}"
  let deps := value.getUsedConstants.toList.map visible
  for n in required do
    unless deps.contains n do throwError "{root} omits direct body dependency {n}"
    IO.println s!"DIRECT {root} -> {n}"
private meta def requireType (env : Environment) (root : Name) (required : List Name) : CommandElabM Unit := do
  let some info := env.find? root | throwError "missing declaration {root}"
  let deps := info.type.getUsedConstants
  for n in required do
    unless deps.contains n do throwError "{root} omits type obligation {n}"
    IO.println s!"TYPE {root} -> {n}"
private meta def safeBodies (env : Environment) (root : Name) : CommandElabM Unit := do
  for n in bodyClosure env root do
    let some info := env.find? n | throwError "missing body dependency {n}"
    if Zcash.Meta.unreviewedRuntime env n info then
      throwError "runtime substitution or unsafe body: {n}"
    if let some value := info.value? (allowOpaque := true) then
      if value.hasSorry then throwError "admitted body: {n}"
  IO.println s!"BODIES {root} no unreviewed substitution or sorry in project closure"
''' + ('''-- Mutants are deliberately local controls, never acceptance implementations.
open Zcash.Experimental.NU8.Acceptance Zcash.Validation.Historical
-- Applying the exact interface detects strengthened assumptions even when
-- the additional argument is not used in the theorem proof.
example {m q x plan r} {b : Backend Id} (s : Admitted m q x plan b.build r)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) (available : Realizes m q x plan r b) :
    ScopedProgress m q x b r :=
  scoped_complete s prior initialS initialM eligible available

private meta def projectDecl (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let some mod := env.header.moduleNames[i]? | return false
  return (`Zcash).isPrefixOf mod || (`Tests).isPrefixOf mod
private meta def checkPremises (env : Environment) (seeds : Array Name) (witness : Bool) :
    CommandElabM Nat := do
  -- Follow project definitions AND constructor field types (a structure
  -- does not expose its obligations in the type of the inductive itself).
  let mut seen : NameSet := {}
  let mut todo := seeds
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if [``validate, ``validateM, ``Ready, ``Execution, ``Source, ``Transition,
        ``beginChecks, ``beginWithHeader, ``authorize, ``issue, ``ScopedProgress,
        ``Zcash.Experimental.NU8.Economics.prepare, ``Zcash.Experimental.NU8.Economics.staged,
        ``Zcash.Experimental.NU8.Policy.preflight, ``MixedShielded.prepare, ``MixedShielded.finish,
        ``Transparent.check, ``History.construct, ``Zcash.Experimental.NU8.Coins.assess].contains (visible n) then
      throwError "validator dependency in source premise: {n}"
    if witness && [``Admitted, ``PreparedSource, ``ConstructibleState, ``Obligations,
        ``SourceHistory.Facts, ``SourceHistory.Canonical, ``SourceReplies.Quiet,
        ``SourceReplies.Base, ``SourceReplies.Active, ``SourceReplies.Source, ``SourceReplies.SourceFor,
        ``Framing, ``Resolution, ``EffectsAdmission, ``Constructible, ``Fidelity, ``Realizes,
        ``Zcash.Experimental.NU8.Policy.prepare, ``Zcash.Experimental.NU8.Block.preflight,
        ``Zcash.Experimental.NU8.Coins.submit, ``Zcash.Experimental.NU8.Coins.analyze,
        ``Header.prepare, ``Header.check].contains (visible n) then
      throwError "aggregate premise in constructed witness: {n}"
    let some info := env.find? n | throwError "missing premise {n}"
    let mut deps := info.type.getUsedConstants
    match info with
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | .defnInfo d => deps := deps ++ d.value.getUsedConstants
    | .opaqueInfo d => deps := deps ++ d.value.getUsedConstants
    | _ => pure ()
    for dep in deps do
      if projectDecl env dep then
        todo := todo.push dep
  return seen.toList.length
private meta def auditPremises (env : Environment) : CommandElabM Unit := do
  let count ← checkPremises env #[``Admitted, ``Fidelity, ``Realizes, ``Header.Eligible,
    ``SourceHistory.Facts, ``SourceHistory.Canonical, ``SourceReplies.SourceFor,
    ``SourceReplies.Base, ``SourceReplies.Active, ``ShieldedSource, ``RecoverySource,
    ``SourceArguments.Layout] false
  IO.println s!"PREMISES {count} declarations; no validator, ticket or aggregate success"
private meta def auditWitness (env : Environment) (root : Name) : CommandElabM Unit := do
  let some info := env.find? root | throwError "missing witness {root}"
  -- Take all elaborated binder domains (including implicit and instance binders),
  -- not the conclusion, where the constructed predicates must occur.
  let mut type := info.type
  let mut seeds := #[]
  let mut binders := 0
  while type.isForall do
    binders := binders + 1
    for dep in type.bindingDomain!.getUsedConstants do
      if projectDecl env dep then
        seeds := seeds.push dep
    type := type.bindingBody!
  let count ← checkPremises env seeds true
  IO.println s!"WITNESS {root}: {binders} binders; {count} declarations; no aggregate source or success premise"
def substitutedCaller (q : Zcash.Experimental.NU8.Acceptance.Scope)
    (ticket : Zcash.Experimental.NU8.Acceptance.Ready q) :
    Except Zcash.Experimental.NU8.Acceptance.Failure
      (Zcash.Experimental.NU8.Acceptance.Ready q) := .ok ticket
private meta def controls (env : Environment) : CommandElabM Unit := do
  let some good := env.find? `Zcash.Experimental.NU8.Acceptance.Transition.mk
    | throwError "missing source constructor"
  for (decl,obligation) in [''' + pairs + '''] do
    let some bad := env.find? decl | throwError "missing predicate control {decl}"
    unless good.type.getUsedConstants.contains obligation do
      throwError "source control baseline omits {obligation}"
    if bad.type.getUsedConstants.contains obligation then
      throwError "omission control unexpectedly includes {obligation}"
    IO.println s!"CONTROL predicate missing {obligation} rejected by source obligation check"
  let expected := `Zcash.Experimental.NU8.Acceptance.validateM
  let baseline := (bodyClosure env `main).toList.map visible
  let mutant := (bodyClosure env ``AcceptanceAudit.substitutedCaller).toList.map visible
  unless baseline.contains expected do
    throwError "caller control baseline omits staged validation"
  if mutant.contains expected then
    throwError "substituted caller control survived"
  IO.println "CONTROL substituted accepted caller rejected by staged-validation dependency check"
''' if full else '') + '''
set_option maxHeartbeats 1000000 in
run_cmd do
  let env ← getEnv
  for root in [''' + audit_roots + '''] do
    unless (env.find? root).isSome do throwError "missing declaration {root}"
    for ax in ← collectAxioms root do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains ax do
        throwError "{root} has unexpected axiom {ax}"
    IO.println s!"AXIOMS {root} standard allowlist only"
''' + checks + '''  for root in [''' + ', '.join(map(lean_name, [PREFIX + 'validate', PREFIX + 'validateM', PREFIX + 'Retained.switchM'] + (['main'] if full else []))) + '''] do
    safeBodies env root
end AcceptanceAudit
'''


def inventory(modules):
    require_package(ROOT / 'lean')
    closure = Closure(ROOT, modules, None, package_audit=True)
    result = {}
    for module in closure.order:
        library = ROOT / 'lean/.lake/build/lib/lean'
        artifacts = module_files(Path(module.replace('.', '/') + '.olean'))
        result[module] = {'source': closure.sources[module], 'artifacts': {
            role: sha256((library / relative).read_bytes()).hexdigest()
            for role, relative in artifacts.items()}}
    return result


def invoke(source, target, env):
    target.write_text(source)
    with target.with_suffix('.log').open('wb') as log:
        result = subprocess.run(['lake', 'env', 'lean', str(target)], cwd=ROOT / 'lean',
                                env=env, stdout=log, stderr=subprocess.STDOUT)
    return result.returncode


def facade_source(module, roots):
    return 'module\nimport ' + module + '\n' + ''.join('#check @' + n + '\n' for n in roots)


def witness_calls(log):
    """Check external calls on the constants exported by the Lean consumer."""
    line, = [line for line in log.splitlines() if line.startswith('WITNESS_BYTES ')]
    first, second, raw0, raw1, h0, id0, h1, id1, coin, spend, pair, root = map(
        bytes, json.loads(line.removeprefix('WITNESS_BYTES ')))
    for data, expected in ((first, raw0), (second, raw1), (first[:1487], h0), (h0, id0),
                           (second[:1487], h1), (h1, id1), (coin + spend, pair), (pair, root)):
        if sha256(data).digest() != expected:
            raise ValueError('witness SHA-256 call mismatch')
    if second[4:36] != id0 or second[36:68] != root:
        raise ValueError('witness parent or transaction root mismatch')
    for generation, block in enumerate((first, second)):
        if not equihash(block[:1487], 200, 9):
            raise ValueError(f'witness Equihash mismatch for generation {generation}')
    return raw0.hex(), raw1.hex()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core', action='store_true', help='audit available core, not the complete route')
    parser.add_argument('--output', type=Path, required=True, help='fresh external evidence directory')
    args = parser.parse_args()
    output = args.output.absolute()
    if output.resolve() != output or output.is_relative_to(ROOT):
        parser.error('output must be a direct path outside the repository')
    output.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    env['LEAN_NUM_THREADS'] = '3'
    roots = CORE_ROOTS if args.core else FULL_ROOTS
    modules = CORE_MODULES if args.core else FULL_MODULES
    try:
        with (output / 'Build.log').open('wb') as log:
            targets = ['+' + m for m in [*modules, 'Zcash.Meta.CompilerLowering']]
            if not args.core:
                targets += ['Zcash', 'Zcash.Experimental.NU8', '+Tests.NU8WireDomain']
            built = subprocess.run(['lake', 'build', *targets], cwd=ROOT / 'lean', env=env,
                                   stdout=log, stderr=subprocess.STDOUT)
        if built.returncode:
            raise ValueError('focused module build failed; see Build.log')
        before = inventory(modules)
        (output / 'inventory.json').write_text(json.dumps(before, sort_keys=True, indent=2) + '\n')
        source = audit_source(modules, roots, not args.core)
        status = invoke(source, output / 'KernelAudit.lean', env)
        if status:
            raise ValueError('kernel audit failed; see KernelAudit.log')
        if not args.core:
            if invoke(facade_source('Zcash.Experimental.NU8.Acceptance', roots), output / 'Public.lean', env):
                raise ValueError('opt-in public consumer failed; see Public.log')
            witness = ROOT / 'tests/nu8-deployment/SourceWitness.lean'
            if invoke(witness.read_text(), output / witness.name, env):
                raise ValueError('source boundary witness failed; see SourceWitness.log')
            hashes = witness_calls((output / 'SourceWitness.log').read_text())
            print('Witness: eight SHA-256 calls and two Equihash (200, 9) checks matched:', *hashes)
            # Each independent file imports only the facade under examination.
            for i, facade in enumerate(('Zcash', 'Zcash.Experimental.NU8')):
                path = output / f'Stable{i}.lean'
                if invoke(facade_source(facade, [PREFIX + 'validate']), path, env) == 0:
                    raise ValueError('acceptance leaked through stable facade ' + facade)
                diagnostic = path.with_suffix('.log').read_text()
                if (PREFIX + 'validate' not in diagnostic or
                        not any(x in diagnostic.lower() for x in ('unknown constant', 'unknown identifier'))):
                    raise ValueError('stable-facade check failed for an unrelated reason: ' + facade)
        if inventory(modules) != before:
            raise ValueError('project source or module artifact changed during audit')
        print(('CORE' if args.core else 'FULL') + ' audit passed: ' + str(output))
        return 0
    except (ValueError, OSError) as exc:
        print('audit failed: ' + str(exc), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
