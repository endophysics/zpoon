"""Capture the unchanged NU8 provider and standalone typed SDK calls."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

import typed_coin_reference as coins
import v7_digest_reference as signing
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import v7_state_tree_reference as trees

ROOT = Path(__file__).resolve().parents[2]
PINS = {
    'miner': '0c4ab6f90d2acd4dea763c25312059eef48779e2d8b44091ea2722695edbbd84',
    'shielded_factory': '8b1ef2c6e3efb2d034f068c656ba1eb8bafa9a770e7672754f495a5132084978',
    'ironwood_factory': '83c2955882c72f19740288aad8ecf1f9099a4a739268aac6f021ba358d11aa93',
    'shielded': '53373e3b6dcba883478818f96f942da9633cb453be2afca971c51892956082a5',
    'pq': '7e8f8dfadda50e6e5b4e5cc6afeac2a12ea382a07ff4ecdcfd9100909ee8aee6',
    'tree': 'ce6cb0a910d4e32754591fb46c39edbf1279e67de6223305c65af94741fee794',
}
LOCKS = {
    'crates/shielded-native/Cargo.lock': '1ca7c7adb25ba2be9ba9556d31de8a56cffeaa78e5b3a92bc9db5eda1a58aa2f',
    'crates/bonsai-native/Cargo.lock': '6bb2ad7239a2c4d3fcdb1df84025538ba3e459dbe0f20d10884de4deb130f29a',
    'crates/offline-native/Cargo.lock': '12784d378a1a5a1a45d18e67ab4c229e5add9c26e8bfcfc1d230a93ae3775e0d',
    'tools/nu8_suffix_miner/Cargo.lock': 'cf08e87cd23fb681bcf37813835cf802292f830a50a6efaba7fe4b29ac6742de',
    'tools/redpallas/typed/Cargo.lock': 'c8bcb0e4496f9895477c8a7078b2aaa4b5bbea2e891f8484dae729bad11d5bd1',
}


def require(condition, diagnostic):
    if not condition:
        raise ValueError(diagnostic)


def fingerprint(path):
    with path.open('rb') as handle:
        return {'sha256': sha256_file(handle), 'bytes': path.stat().st_size}


def sha256_file(handle):
    value = sha256()
    while chunk := handle.read(1024 * 1024):
        value.update(chunk)
    return value.hexdigest()


class Exchange:
    def __init__(self, path, output, label, args):
        self.path, self.output, self.label, self.args = path, output, label, args

    def __enter__(self):
        self.stdin = (self.output / (self.label + '.requests.jsonl')).open('x')
        self.stdout = (self.output / (self.label + '.replies.jsonl')).open('x')
        self.stderr = (self.output / (self.label + '.stderr')).open('x')
        self.process = subprocess.Popen([self.path, *self.args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=self.stderr, text=True)
        return self

    def __exit__(self, kind, value, trace):
        self.process.stdin.close()
        self.process.stdout.close()
        exit_code = self.process.wait(timeout=60)
        self.stdin.close(); self.stdout.close(); self.stderr.close()
        if kind is None:
            require(exit_code == 0, f'{self.label} worker exit {exit_code}')

    def __call__(self, req):
        text = json.dumps(req, sort_keys=True, separators=(',', ':')) + '\n'
        self.stdin.write(text); self.stdin.flush()
        self.process.stdin.write(text); self.process.stdin.flush()
        line = self.process.stdout.readline()
        require(line, f'{self.label} worker produced no response')
        self.stdout.write(line); self.stdout.flush()
        result = json.loads(line)
        require('error' not in result, f'{self.label} error: {result.get("error")}')
        return result


class Native:
    def __init__(self, args, stack, corpus, seed, change):
        self.output = args.output
        self.paths = {name: getattr(args, name) for name in (*PINS, 'typed')}
        self.ids = {name: fingerprint(path) for name, path in self.paths.items()}
        for name, pin in PINS.items():
            require(self.ids[name]['sha256'] == pin, f'foreign {name} executable')
        for path, pin in LOCKS.items():
            require(fingerprint(ROOT / path)['sha256'] == pin, 'foreign dependency closure: ' + path)
        self.record = {'programs': {k: v | {'architecture': subprocess.check_output(
            ['file', '-b', self.paths[k]], text=True).strip()} for k, v in self.ids.items()},
            'locks': LOCKS, 'sdk': {'orchard': '0.16.0', 'reddsa': '0.6.1',
                'reddsaChecksum': '4a70b6dbd7b3277cbd4d89ee750a30bebab3b9951ee4e166ce15c00975fe410f'},
            'rustc': subprocess.check_output(['rustc', '+stable', '-Vv'], text=True),
            'cargo': subprocess.check_output(['cargo', '+stable', '-V'], text=True), 'python': sys.version,
            'retainedRustc': '1.91.0 (f8297e351 2025-10-28)',
            'commands': {'generation': ['python3', '-B', 'tools/redpallas/nu8_inputs.py', 'generate',
                '--inputs', 'TRANSITION_INPUTS', '--output', 'OUTPUT',
                '--miner', 'MINER', '--shielded-factory', 'HISTORICAL_FACTORY', '--ironwood-factory', 'IRONWOOD_FACTORY',
                '--shielded', 'SHIELDED_PROVIDER', '--pq', 'BONSAI_FACTORY', '--tree', 'TREE_PROVIDER', '--typed', 'TYPED',
                '--threads', str(args.threads), '--jobs', str(args.jobs)],
                'typedBuild': ['cargo', '+stable', 'build', '--locked', '--offline', '--release', '--manifest-path',
                    'tools/redpallas/typed/Cargo.toml', '--target-dir', 'TYPED_TARGET'],
                'shielded_factory': ['shielded_factory', 'SOURCE_CORPUS', seed, str(change)],
                'ironwood_factory': ['ironwood_factory'], 'shielded': ['shielded'], 'pq': ['pq', 'fixture'],
                'tree': [['tree', '--note-tree-lines'], ['tree', '--sapling-tree-lines']], 'typed': ['typed']}}

        def start(name, *argv):
            return stack.enter_context(Exchange(self.paths[name], self.output, name, argv))

        self.orchard = start('shielded_factory', corpus, seed, str(change))
        self.ironwood = start('ironwood_factory')
        self.verify = start('shielded')
        self.pq = start('pq', 'fixture')
        self.trees = stack.enter_context(trees.Trees(args.tree))

    def fixture(self, pool, messages):
        program, name = (self.orchard, 'orchard-historical') if pool == 'orchard' else (self.ironwood, 'nu8-ironwood-transfer')
        result = program({'fixture': name, 'messages': messages})
        require(set(result) == {'effect', 'auth', 'balance'}, 'malformed fixture response')
        return result

    def sign_pq(self, message):
        result = self.pq({'seed': 37, 'message': message.hex(), 'context': pq.CONTEXT.hex()})
        return bytes.fromhex(result['key']), bytes.fromhex(result['signature'])

    def typed(self, text):
        if not text:
            return None
        result = subprocess.run([self.paths['typed']], input=text, capture_output=True, check=True, text=True, timeout=30)
        return {'command': ['typed'], 'exit': result.returncode, 'stdin': text,
                'stdout': result.stdout, 'stderr': result.stderr}

    def finish(self):
        require({name: fingerprint(path) for name, path in self.paths.items()} == self.ids, 'binary drift')
        with (self.output / 'programs.json').open('x') as out:
            out.write(json.dumps(self.record, sort_keys=True, indent=2) + '\n')


def transparent_calls(evidence):
    _, _, _, q, frames = evidence
    calls = []
    for i, frame in enumerate(frames):
        spent = frame[1]
        if not spent:
            continue
        tx = q['transactions'][i]
        _, _, _, _, outputs, detail = coins._frame(q, tx)
        result = signing.expected(coins._digest_request(q, tx, 'all', spent))
        require(result['status'] == 'ok', 'invalid original transparent digest context')
        digests = {(s['kind'], s['index']): s['digest'] for s in result['signatures']}
        for j, (source, prev) in enumerate(zip(detail['inputs'], [c for c in spent if c['kind'] == 'legacy'], strict=True)):
            message = digests['legacy', j]
            checked = legacy.execute({'unlock': source['auth']['scriptSig'][2], 'lock': prev['script'],
                'lockTime': 0, 'sequence': int(source['sequence'][0]), 'inputIndex': j,
                'outputCount': len(outputs), 'message': message})
            require(checked['status'] == 'ok', 'original legacy spend fails independent VM')
            for call in checked['events']:
                if call['kind'] == 'verify':
                    require(call['result'] and call['digest'] == message, 'original legacy signature failed')
                    calls.append({'ordinal': i, 'index': j, 'kind': 'legacy', 'message': message, 'call': call})
        for j, (source, prev) in enumerate(zip(detail['pqInputs'], [c for c in spent if c['kind'] == 'pq'], strict=True)):
            script = bytes.fromhex(source['auth']['scriptSig'][2])
            args, body = pq.parse(script, bytes.fromhex(prev['commitment']))
            message = digests['pq', j]
            status, events, reason = pq.execute(args, body, len(script), 0, int(source['sequence'][0]), bytes.fromhex(message))
            verified = [x for x in events if x['operation'] == 'verify']
            require(status == 'ok' and reason is None and [c['accepted'] for c in verified] == [True],
                    'original PQ signature fails independent VM')
            calls.append({'ordinal': i, 'index': j, 'kind': 'pq', 'message': message, 'call': verified[0]})
    if frames[-1][1]:
        require([(row['ordinal'], row['kind'], row['index']) for row in calls] ==
                [(2, 'legacy', 0), (2, 'pq', 0)], 'incomplete transparent signature observations')
    return calls


def expected(name, raw, evidence, failure):
    plans, parsed, _, _, _ = evidence
    results, typed, stdout = [], [], []
    for ordinal, group in plans:
        occurrence = parsed['occurrences'][ordinal]
        scope = {'case': name, 'rawSha256': sha256(raw).hexdigest(), 'ordinal': ordinal,
                 'source': occurrence['rawHex'], 'start': occurrence['span'][0], 'stop': occurrence['span'][1]}
        for p in group:
            pool = p['pool']
            calls = [c | {'accepted': not (pool == 'orchard' and failure == (c['role'], c['index']))} for c in p['calls']]
            request = {'scope': scope, 'pool': pool, 'revision': p['revision'], 'bundle': p['bundle']}
            results.append({'request': request, 'derived': calls[-1]['args']['key'], 'calls': calls})
            if pool == 'sapling':
                continue
            for c in calls:
                role = {'actionSignature': 'spendAuth', 'binding': 'binding'}.get(c['role'])
                if role is None:
                    continue
                case_id = f"{name}/{ordinal}/{pool}/{c['role']}/{c['index']}"
                a = c['args']
                typed.append('\t'.join((case_id, role, a['key'], a['message'], a['signature'])) + '\n')
                stdout.append(case_id + '\t' + str(c['accepted']).lower() + '\n')
    return results, ''.join(typed), ''.join(stdout)


def compare_native(native, name, raw, evidence, failure):
    results, stdin, _ = expected(name, raw, evidence, failure)
    record = {'scope': 'original individual signatures and aggregate proof; not block admission',
              'commitment': sha256(raw).hexdigest(), 'transparent': transparent_calls(evidence),
              'shielded': [native.verify(row['request']) for row in results], 'typed': native.typed(stdin)}
    read_native(record, name, raw, evidence, failure, transparent=record['transparent'])
    return record


def read_native(record, name, raw, evidence, failure, *, transparent=None):
    results, stdin, stdout = expected(name, raw, evidence, failure)
    require(record['commitment'] == sha256(raw).hexdigest(), f'{name}: stale block receipt')
    require(record['transparent'] == (transparent_calls(evidence) if transparent is None else transparent),
            f'{name}: mismatched transparent execution')
    require(record['shielded'] == results, f'{name}: native aggregate proof or source-bound signature differs')
    typed = record['typed']
    require(typed == ({'command': ['typed'], 'exit': 0, 'stdin': stdin, 'stdout': stdout, 'stderr': ''}
                      if stdin else None), f'{name}: native typed individual calls disagree')
