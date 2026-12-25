#!/usr/bin/env python3
"""Compare Pallas claims from independently provisioned Lean artifact trees.

From the old pallas/ (main) or pallas-nu8/ (NU8) package directory:
    lake env python3 -B "$TOOL" export --branch BRANCH --side before "$OUT/before.json"
From the new lean/ package directory:
    lake env python3 -B "$TOOL" export --branch BRANCH --side after "$OUT/after.json"
Then run:
    python3 -B "$TOOL" compare "$OUT/before.json" "$OUT/after.json"

TOOL is the absolute path of this script in the new checkout. Each side
needs its own private artifacts, including the selected workers' modules.
The old source is not read. This is a structural comparison, not a proof of
propositional equivalence: changed dependencies are reported for review.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

from inventory import (EXPERIMENTAL, HISTORICAL, MAIN, NU8, PRIMITIVES, ROOT,
                       _audit_roots, checked_lean_toolchain, strict_json)


BRANCHES = {'main': MAIN, 'nu8': NU8}
OLD_ROUTES = {
    'public-primitives': 'ZpoonPallas',
    'public-main': 'ZpoonPallas',
    'historical-worker': 'HistoricalWorker',
    'arithmetic-worker': 'ArithmeticWorker',
    'public-nu8': 'ZpoonPallasNU8',
    'nu8-qualifier': 'ZpoonPallasNU8.Qualify',
    'nu8-transition': 'ZpoonPallasNU8.Transition',
}
# Module owners and declaration namespaces are different relations. In
# particular the old public umbrella is used to load both main routes;
# its definitions actually belong to the imported component modules.
MODULE_MOVES = {
    'ZpoonPallas': PRIMITIVES,
    **{'ZpoonPallas.' + part: PRIMITIVES + '.' + part for part in
       ('Representation', 'Wire', 'Decode', 'Concrete', 'Order', 'Order.Trace')},
    'ZpoonPallas.Interface': HISTORICAL + '.Interface',
    'ZpoonPallas.Historical': HISTORICAL,
    'ZpoonPallas.HistoricalPlan': HISTORICAL + '.Plan',
    'ZpoonPallas.HistoricalProofs': HISTORICAL + '.Proofs',
    'ZpoonPallas.Historical.Transport': 'Zcash.Runtime.Historical.Pallas.Transport',
    'HistoricalWorker': 'Zcash.Runtime.Historical.Pallas.Main',
    'ArithmeticWorker': 'Zcash.Runtime.Pallas.Arithmetic',
    'ZpoonPallasNU8': EXPERIMENTAL,
    'ZpoonPallasNU8.Acceptance': EXPERIMENTAL + '.Proofs',
    'ZpoonPallasNU8.Plan': 'Zcash.Experimental.NU8.Authorization.Shielded.Pallas.Plan',
    'ZpoonPallasNU8.Transition': 'Zcash.Runtime.NU8Pallas.Transition',
    'ZpoonPallasNU8.Qualify': 'Zcash.Runtime.NU8Pallas.Qualify',
}
REALIZATION_MOVES = {
    'ZpoonPallas.' + name: HISTORICAL + '.' + name for name in
    ('Realization', 'decoder', 'faithful', 'refused', 'realization')
}
# Most-specific prefixes first. Preserve generated suffixes and keep actual
# private module ownership rather than merging equal short private names.
DECLARATION_MOVES = {
    **REALIZATION_MOVES,
    'ZpoonPallas.Historical.Transport': MODULE_MOVES['ZpoonPallas.Historical.Transport'],
    'ZpoonPallas.Historical': HISTORICAL,
    'ZpoonPallas': PRIMITIVES,
    'ZpoonPallasNU8': EXPERIMENTAL,
    'ArithmeticWorker': MODULE_MOVES['ArithmeticWorker'],
}
OLD_DECLARATIONS = {new: old for old, new in DECLARATION_MOVES.items()}
PRIVATE = re.compile(r'_private\.(.+?)\.0\.(.+)')
SCHEMA = 'pallas-claims-v1'


def moved_prefix(name, mapping):
    for old, new in mapping.items():
        if name == old or name.startswith(old + '.'):
            return new + name[len(old):]
    return name


def moved_home(home, name):
    if home in ('ZpoonPallas.Decode', 'ZpoonPallas.Concrete') and moved_prefix(name, REALIZATION_MOVES) != name:
        return HISTORICAL + '.Realization'
    return MODULE_MOVES.get(home, home)


def moved_name(name):
    private = PRIVATE.fullmatch(name)
    if private:
        module, user_name = private.groups()
        return f'_private.{moved_home(module, user_name)}.0.{moved_prefix(user_name, DECLARATION_MOVES)}'
    # Only the formerly non-module runner exported this generated matcher.
    if name == 'main.match_1':
        return '_private.' + MODULE_MOVES['ArithmeticWorker'] + '.0.' + name
    return moved_prefix(name, DECLARATION_MOVES)


def old_root(name):
    if name.startswith(HISTORICAL + '.'):
        suffix = name[len(HISTORICAL):]
        if 'ZpoonPallas' + suffix in REALIZATION_MOVES:
            return 'ZpoonPallas' + suffix
    return moved_prefix(name, OLD_DECLARATIONS)


def selections(branch, side):
    policy = _audit_roots(ROOT)
    for tag, (module, mode, *extra) in BRANCHES[branch].items():
        if mode == '--worker':
            names = ['main', *extra]
        else:
            names = [*policy['primitiveRoots']]
            if mode == '--public':
                names.extend(policy['realizationRoots'])
            names.extend(extra)
        if side == 'before':
            module = OLD_ROUTES[tag]
            names = [old_root(name) for name in names]
        yield tag, module, names


def export(branch, side, output):
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    checked_lean_toolchain(ROOT, version)
    routes = {}
    tool = Path(__file__).with_name('CompareClaims.lean').resolve()
    for tag, module, names in selections(branch, side):
        cmd = ['lean', '--run', str(tool), module, *names]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE)
        if proc.returncode:
            sys.stderr.buffer.write(proc.stdout)
            raise ValueError(f'{side}/{branch}/{tag}: Lean exporter failed for {module}')
        routes[tag] = {'module': module, **strict_json(proc.stdout, tool)}
    result = {'schema': SCHEMA, 'branch': branch, 'side': side, 'compiler': version, 'routes': routes}
    output.write_text(json.dumps(result, sort_keys=True, separators=(',', ':')) + '\n', encoding='utf-8')


def normalized_expr(expr, name):
    if not isinstance(expr, list) or not expr:
        return expr
    tag, *children = expr
    if tag in ('const', 'proj'):
        return [tag, name(children[0]), *(normalized_expr(part, name) for part in children[1:])]
    return [normalized_expr(part, name) for part in expr]


def normalized_list(dependencies, name):
    return None if dependencies is None else sorted(name(dep) for dep in dependencies)


def normalized_route(route, side):
    name = moved_name if side == 'before' else str
    claims = {}
    for entry in route['claims']:
        claim = dict(entry)
        if side == 'before':
            claim['home'] = moved_home(entry['home'], entry['name'])
        claim['name'] = key = name(entry['name'])
        claim['type'] = normalized_expr(entry['type'], name)
        for field in ('typeDependencies', 'valueDependencies', 'axioms'):
            claim[field] = normalized_list(entry[field], name)
        if key in claims:
            raise ValueError(f'claim namespace mapping is not injective at {key}')
        claims[key] = claim
    lowerings = {}
    for edge in route['lowerings']:
        lowering = dict(edge)
        lowering['name'] = key = name(edge['name'])
        for field in ('implementedBy', 'csimpTarget', 'csimpProof'):
            if edge[field] is not None:
                lowering[field] = name(edge[field])
        lowering['csimpAxioms'] = normalized_list(edge['csimpAxioms'], name)
        if key in lowerings:
            raise ValueError(f'lowering namespace mapping is not injective at {key}')
        lowerings[key] = lowering
    return claims, lowerings


def snapshot(path, side):
    data = strict_json(path.read_bytes(), path)
    if data['schema'] != SCHEMA or data['side'] != side or data['branch'] not in BRANCHES:
        raise ValueError(f'{path}: wrong claim snapshot schema, side, or branch')
    expected = list(selections(data['branch'], side))
    if data['routes'].keys() != {tag for tag, _, _ in expected}:
        raise ValueError(f'{path}: incomplete claim route selection')
    checked_lean_toolchain(ROOT, data['compiler'])
    for tag, module, names in expected:
        route = data['routes'][tag]
        if route['module'] != module or [claim['name'] for claim in route['claims']] != names:
            raise ValueError(f'{path}: wrong module or claim selection for {tag}')
    return data


def first_difference(left, right, path='type'):
    if isinstance(left, list) and isinstance(right, list) and len(left) == len(right):
        for i, (a, b) in enumerate(zip(left, right)):
            result = first_difference(a, b, f'{path}[{i}]')
            if result is not None:
                return result
    elif left != right:
        return f'{path}: before={repr(left)[:180]} after={repr(right)[:180]}'
    return None


def report_delta(where, left, right):
    removed, added = sorted(set(left) - set(right)), sorted(set(right) - set(left))
    if removed or added:
        print(f'{where}: removed={removed}, added={added}', file=sys.stderr)
        return 1
    return 0


def compare(before_path, after_path):
    before, after = snapshot(before_path, 'before'), snapshot(after_path, 'after')
    if before['branch'] != after['branch']:
        raise ValueError('claim snapshots are from different branches')
    changes = 0
    claims_checked = 0
    for tag, before_route in before['routes'].items():
        old, old_lower = normalized_route(before_route, 'before')
        new, new_lower = normalized_route(after['routes'][tag], 'after')
        changes += report_delta(f'{tag} claims', old, new)
        changes += report_delta(f'{tag} runtime lowerings', old_lower, new_lower)
        for name in sorted(old.keys() & new.keys()):
            claims_checked += 1
            for field, a in old[name].items():
                b = new[name][field]
                if a == b:
                    continue
                where = f'{tag}/{name}/{field}'
                if field in ('typeDependencies', 'valueDependencies', 'axioms') and a is not None and b is not None:
                    if report_delta(where, a, b):
                        changes += 1
                        continue
                print(f'{where}: {first_difference(a, b, field)}', file=sys.stderr)
                changes += 1
        for name in sorted(old_lower.keys() & new_lower.keys()):
            if old_lower[name] != new_lower[name]:
                print(f'{tag}/{name}/runtime lowering: before={old_lower[name]} after={new_lower[name]}', file=sys.stderr)
                changes += 1
    print(json.dumps({'branch': before['branch'], 'routes': len(before['routes']),
                      'claimsCompared': claims_checked, 'differences': changes}))
    return bool(changes)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    emit = commands.add_parser('export')
    emit.add_argument('--branch', choices=BRANCHES, required=True)
    emit.add_argument('--side', choices=('before', 'after'), required=True)
    emit.add_argument('output', type=Path)
    diff = commands.add_parser('compare')
    diff.add_argument('before', type=Path)
    diff.add_argument('after', type=Path)
    args = parser.parse_args()
    try:
        if args.command == 'export':
            export(args.branch, args.side, args.output)
            return 0
        return compare(args.before, args.after)
    except (OSError, KeyError, ValueError) as error:
        parser.exit(2, f'{error}\n')


if __name__ == '__main__':
    raise SystemExit(main())
