"""Instrument Lake's own 4.37.1 workers without replacing any Lean operation.

Use only a trusted local Lake build: its compiler commands are replayed. Each
site must match exactly once. Counters are exclusive by stage and count visits,
not time estimates. Never install a probed executable in the Lake build tree.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / 'lean/.lake/build'
NU = 'Experimental/NU8/'
VM = 'Pools/Transparent/Script/VM/'
ACCEPT = 'Runtime/NU8Acceptance'
SELECT = 'Runtime/NU8Selection'
SHIELDED = 'Runtime/NU8MixedShieldedWire'
WORKERS = ('nu8_acceptance', 'nu8_selection')
LEGACY_SHIELDED_SITES = {'collectWithTrace': 'process:shielded', 'requestJob': 'shieldedJobs'}

# A prefix "list:N" counts a nonempty iteration at _start, including a
# failed final operation, not a call to a wrapper or the terminal nil test.
SITES = {
    'Runtime/NU8Prefix': {'replayTo': 'stage:replay', 'observe': 'stateObservations'},
    ACCEPT: {'operate': 'stage:command', 'attempt': 'stage:attempt',
             r'attempt___lam__\d+(?=\([^\n)]*\bv_step_\d+_\b)': 'milestone',
             'collect': 'collections', 'equihash': 'process:header', 'reply': 'reply'},
    NU + 'Acceptance/ProtocolEquihash': {'evaluate': 'localEquihashChecks'},
    SELECT: {'operate': 'stage:command', 'report': 'reply'},
    SHIELDED: {'process': 'process:shielded', 'requestJob': 'shieldedJobs'},
    'Runtime/NU8Recovery': {'collect': 'process:recovery'},
    'Runtime/V7PQDriver': {'exchange': 'process:pq', 'drive': 'pqDriveIterations'},
    'Runtime/Historical/NoteTree': {'exchange': 'treeExchanges'},
    'Runtime/Historical/ScriptBackend': {'exchange': 'scriptExchanges'},
    'Encoding/Fields/Exec': {'readCompactSize64': 'compactReads'},
    'Encoding/Fields/CompositionSpec': {'extract': 'slice'},
    NU + 'Block/WireExec': {'decodeTxPrefix': 'transactionReads'},
    'Transaction/V7/Envelope/Exec': {'decodePrefixWithBudget': 'envelopeReads',
                                     'readBundle': 'bundleReads', 'readDelta': 'deltaReads'},
    NU + 'Coins/FrameExec': {'readFrame': 'frameReads'},
    NU + 'Coins/Signing': {'signingCoins': 'spentVectors'},
    NU + 'Coins/SigningExec': {'signCached': 'cachedSignatures'},
    'Transaction/Digest/V7/Build': {'sign': 'signPlans', 'suffix': 'suffixBuilds'},
    NU + 'Coins/InventoryExec': {'load': 'list:2:parentVisits', 'consume': 'list:3:spendVisits',
                                'install': 'list:3:creationVisits', 'walk': 'list:7:rowVisits'},
    NU + 'ShieldedState/InventoryExec': {'insertFresh': 'list:1:nullifierVisits',
                                        'checkAnchors_spec__1': 'list:1:anchorVisits'},
    NU + 'Acceptance/Retained': {'rewind': 'rewinds', 'switchM___redArg': 'switches'},
    'Commitments/History/CacheExec': {'readPeak': 'peakReads', 'writePeak': 'peakWrites'},
    VM + 'Exec': {'advance': 'legacySteps'},
    VM + 'SigningExec': {'checkCandidate___redArg': 'legacyCandidates'},
    NU + 'Authorization/PQ/VM': {'advance': 'pqSteps', 'parse': 'pqParses'},
    NU + 'Authorization/PQ/Bonsai': {'verify': 'bonsai'},
    'Primitives/Sha256/Fips/Fast': {'sha256': 'hash:sha', 'compress': 'shaBlocks'},
    'Primitives/Blake2b/Digest': {'hash256': 'hash:b256', 'hash512': 'hash:b512',
                                  'hashSized': 'hash:bEquihash'},
    'Primitives/Blake2b/Compression': {'compress': 'bBlocks'},
    'Primitives/Blake2s256/Exec': {'hash': 'hash:s256'},
    'Primitives/Blake2s256/Compression/Exec': {'compress': 'sBlocks'},
}

# This observer uses only scalar sizes, not message contents, witnesses or
# secret material. Validation is synchronous; the worker's reader, receipt
# rendering, native provider processes and elapsed clock are independent.
OBSERVER = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <sys/resource.h>
static const char *names[] = {COUNTER_NAMES};
static uint64_t counts[sizeof names/sizeof names[0]];
static FILE *out;
static char stage[64];
static uint64_t start;
static struct rusage last, children;
static uint64_t ns(void) {
  struct timespec t; if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
  return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static int64_t cpu(struct rusage r) {
  return (r.ru_utime.tv_sec+r.ru_stime.tv_sec)*1000000LL+r.ru_utime.tv_usec+r.ru_stime.tv_usec;
}
void nu8_count(unsigned id, uint64_t n) {
  if (out) { if (UINT64_MAX-counts[id] < n) abort(); counts[id]+=n; }
}
static void record(const char *next) {
  struct rusage self, kids;
  uint64_t end=ns();
  if (getrusage(RUSAGE_SELF,&self) || getrusage(RUSAGE_CHILDREN,&kids)) abort();
  if (stage[0]) {
    fprintf(out,"{\"stage\":\"%s\",\"wallNs\":%llu,\"selfCpuUs\":%lld,\"reapedChildCpuUs\":%lld,"
      "\"selfPeakRss\":%ld,\"reapedPeakRss\":%ld,\"inputBlocks\":%ld,\"outputBlocks\":%ld,\"counts\":{",
      stage,(unsigned long long)(end-start),(long long)(cpu(self)-cpu(last)),(long long)(cpu(kids)-cpu(children)),
      self.ru_maxrss,kids.ru_maxrss,self.ru_inblock-last.ru_inblock,self.ru_oublock-last.ru_oublock);
    int comma=0;
    for (unsigned i=0;i<sizeof names/sizeof names[0];++i) if (counts[i]) {
      fprintf(out,"%s\"%s\":%llu",comma?",":"",names[i],(unsigned long long)counts[i]); comma=1;
    }
    if (fputs("}}\n",out)<0 || fflush(out)) abort();
  }
  memset(counts,0,sizeof counts);
  if (strlen(next)>=sizeof stage || strspn(next,"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")!=strlen(next)) abort();
  strcpy(stage,next); last=self; children=kids; start=ns();
}
static void finish(void) { record(""); if (fclose(out)) abort(); }
void nu8_stage(const char *next) {
  if (!out) {
    const char *path=getenv("ZPOON_NU8_COST_FILE");
    if (!path || !(out=fopen(path,"wx")) || atexit(finish)) abort();
  }
  record(next);
}
'''


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def one(pattern, text, label):
    hits = list(re.finditer(pattern, text, re.M))
    require(len(hits) == 1, f'{label}: expected one compiler site, found {len(hits)}')
    return hits[0]


def instrument(module, source, table, sites):
    def add(name, size='1'):
        slot = table.setdefault(name, len(table))
        return f'nu8_count({slot}, {size});\n'

    for symbol, role in sites.items():
        anchor = one(r'^LEAN_EXPORT \w+\*? lp_zcashLean_\w*_' + symbol +
                     r'\(([^\n]*)\)\{\n_start:\n\{\n', source, module + ':' + symbol)
        args = re.findall(r'\b(v_\w+_\d+_)\b', anchor[1])
        # Top-level declarations start at column zero, unlike local labels.
        boundary = re.search(r'^(?:LEAN_EXPORT |static |extern |#)', source[anchor.end():], re.M)
        end = anchor.end() + boundary.start() if boundary else len(source)
        body = source[anchor.end():end]
        code = ''
        if role.startswith('stage:'):
            code = f'nu8_stage("{role[6:]}");\n'
        elif role == 'milestone':
            require(len(args) == 2 and args[1].startswith('v_step_'), 'milestone argument')
            one(r' = lean_array_push\(\w+, ' + args[1] + r'\);$', body, 'milestone append')
            code = f'nu8_stage(lean_string_cstr({args[1]}));\n'
        elif role.startswith('list:'):
            _, index, key = role.split(':')
            arg = args[int(index)]
            require('lean_obj_tag(' + arg + ')' in body, 'iteration argument: ' + key)
            code = f'if (lean_obj_tag({arg})) ' + add(key)
        elif role == 'bonsai':
            code = add('bonsaiVerifies')
            for i, key in enumerate(('key', 'message', 'ctx', 'signature'), 1):
                require(args[i].startswith('v_' + key + '_'), 'Bonsai argument')
                code += add('bonsai' + key.capitalize() + 'Bytes', f'lean_sarray_size({args[i]})')
        elif role.startswith('hash:'):
            key = role[5:]
            msg, = [a for a in args if a.startswith('v_msg_')]
            code = add(key + 'Calls') + add(key + 'Bytes', f'lean_sarray_size({msg})')
            if key == 'sha':
                width = f'(lean_sarray_size({msg})+72)/64'
            else:
                unit = 64 if key == 's256' else 128
                width = f'(lean_sarray_size({msg}) ? 1+(lean_sarray_size({msg})-1)/{unit} : 1)'
            code += add(key + 'ExpectedBlocks', width)
        elif role == 'reply':
            code = 'nu8_stage("serialize");\n'
            body, n = re.subn(r'^return ', 'nu8_stage("idle");\nreturn ', body, flags=re.M)
            require(n > 0, 'reply return')
        elif role == 'slice':
            result = one(r'^return (v_\w+);', body, symbol)
            body = body[:result.start()] + add('slices') + add('sliceBytes', f'lean_sarray_size({result[1]})') + body[result.start():]
        elif role.startswith('process:'):
            key = role[8:]
            call = one(r'^(v_\w+) = l_IO_Process_output\(v_\w+, (v_\w+)\);$', body, symbol)
            if role == 'process:shielded' and symbol == 'collectWithTrace':
                # The compiler reuses Batch.ready's one-field cell as
                # Option.some, or allocates a fresh cell for shared values.
                site = body[:call.start()]
                batch = one(r'^(v_\w+) = \w+_NU8Framing_pack\(.*\);$', site, key)[1]
                value = one(rf'^(v_input_\d+_) = lean_ctor_get\({batch}, 0\);$', site, key)[1]
                reused = one(rf'^(v_\w+) = {batch};$', site, key)[1]
                fresh = one(rf'^lean_ctor_set\((v_\w+), 0, {value}\);$', site, key)[1]
                require(f'lean_ctor_set_tag({reused}, 1);' in site and
                        sorted(re.findall(rf'^{call[2]} = (v_\w+);$', site, re.M)) == sorted([reused, fresh]),
                        'shielded input option alternatives')
            else:
                require(f'lean_ctor_set({call[2]}, 0,' in body, key + ' input option')
            before = add(key + 'Processes') + add(key + 'InputBytes', f'lean_string_size(lean_ctor_get({call[2]},0))-1')
            result = f'lean_ctor_get({call[1]},0)'
            after = f'\nif (!lean_obj_tag({call[1]})) {{\n'
            for i, label in enumerate(('OutputBytes', 'ErrorBytes')):
                after += add(key + label, f'lean_string_size(lean_ctor_get({result},{i}))-1')
            body = body[:call.start()] + before + call[0] + after + '}' + body[call.end():]
        else:
            code = add(role)
        source = source[:anchor.end()] + code + body + source[end:]
    if module in ('Runtime/Historical/NoteTree', 'Runtime/Historical/ScriptBackend'):
        key = 'tree' if module.endswith('NoteTree') else 'script'
        send = one(r'^v_\w+ = lean_io_prim_handle_put_str\(v_\w+, (v_\w+)\);$', source, key)
        source = source[:send.start()] + add(key + 'InputBytes', f'lean_string_size({send[1]})-1') + source[send.start():]
        reply = one(r'^(v_\w+) = \w+_Frames_Reader_readFrame\(v_\w+\);$', source, key)
        # IO (Except String (Option String)); a complete frame excludes LF.
        r = reply[1]
        e = f'lean_ctor_get({r},0)'
        opt = f'lean_ctor_get({e},0)'
        code = f'\nif (!lean_obj_tag({r}) && lean_obj_tag({e}) && lean_obj_tag({opt})) ' + add(
            key + 'OutputBytes', f'lean_string_size(lean_ctor_get({opt},0))')
        source = source[:reply.end()] + code + source[reply.end():]
    return ('#include <stdint.h>\nextern void nu8_stage(const char *);\n'
            'extern void nu8_count(unsigned, uint64_t);\n' + source)


def compiler(trace):
    log = json.loads(trace.read_bytes())['log']
    command, = [r['message'][3:] for r in log if r['message'].startswith('.> ')]
    args = shlex.split(command)
    env = os.environ.copy()
    if args[0].startswith('MACOSX_DEPLOYMENT_TARGET='):
        env['MACOSX_DEPLOYMENT_TARGET'] = args.pop(0).split('=', 1)[1]
    require(Path(args[0]).name in ('clang', 'clang++'), 'unexpected compiler')
    return args, env


def build(out, original=None, workers=WORKERS):
    out.mkdir(parents=True, exist_ok=False)
    ir = (original or BUILD) / 'ir'
    bins = original or BUILD / 'bin'
    table, replacements, manifest = {}, {}, {}
    for module, sites in SITES.items():
        if module == SELECT and 'nu8_selection' not in workers:
            continue
        src = ir / 'Zcash' / (module + '.c')
        obj = Path(str(src) + '.o.export')
        new = out / (module.replace('/', '-') + '.c')
        generated = src.read_text()
        if module == SHIELDED and 'lp_zcashLean_Zcash_Runtime_NU8MixedShieldedWire_process(' not in generated:
            sites = LEGACY_SHIELDED_SITES
        new.write_text(instrument(module, generated, table, sites))
        cmd, env = compiler(Path(str(obj) + '.trace'))
        old = BUILD / 'ir' / obj.relative_to(ir)
        # Lake can reuse a cloned cache with a trace from the original root.
        # Check the module-relative source and output, then compile our copy.
        suffix = (Path('lean/.lake/build/ir') / src.relative_to(ir)).parts
        require(cmd[1:3] == ['-c', '-o'] and Path(cmd[4]).is_absolute()
                and Path(cmd[4]).parts[-len(suffix):] == suffix and cmd[3] == cmd[4] + '.o.export',
                module + ' compile command')
        target = new.with_suffix('.o')
        cmd[3:5] = [str(target), str(new)]
        subprocess.run(cmd, check=True, env=env)
        replacements[str(old)] = str(target)
        manifest[module] = {'generated': digest(src), 'instrumented': digest(new), 'object': digest(target), 'sites': sites}
    support = out / 'observe.c'
    support.write_text(OBSERVER.replace('COUNTER_NAMES', ','.join(json.dumps(k) for k in table)))
    helper = support.with_suffix('.o')
    subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-c', str(support), '-o', str(helper)], check=True)
    for name in workers:
        cmd, env = compiler(bins / (name + '.trace'))
        require(cmd[1:] == ['-o', str(BUILD / 'bin' / name), '@' + str(BUILD / 'bin' / (name + '.rsp'))], name + ' link command')
        args = shlex.split((bins / (name + '.rsp')).read_text())
        expected = set(replacements) - ({str(BUILD / 'ir/Zcash/Runtime/NU8Selection.c.o.export')} if name == WORKERS[0] else set())
        require(all(args.count(k) == 1 for k in expected), 'missing linked sites: ' + str(expected - set(args)))
        args = [replacements.get(x, x.replace(str(BUILD / 'ir') + '/', str(ir) + '/')) for x in args]
        rsp = out / (name + '.rsp')
        rsp.write_text(''.join(json.dumps(x) + '\n' for x in [str(helper), *args]))
        subprocess.run([cmd[0], '-o', str(out / name), '@' + str(rsp)], check=True, env=env)
        manifest[name] = {'base': digest(bins / name), 'worker': digest(out / name)}
    (out / 'sites.json').write_text(json.dumps({'modules': manifest, 'counters': table}, sort_keys=True, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--original', type=Path, help='optional pre-change ir/ and bin artifacts from this worktree')
    parser.add_argument('--worker', choices=WORKERS, action='append', help='probe only these linked workers; default: both')
    a = parser.parse_args()
    build(a.out.resolve(), a.original.resolve() if a.original else None, tuple(dict.fromkeys(a.worker or WORKERS)))
