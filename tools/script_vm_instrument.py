"""Build-only isolated instrumentation of the locked C++ Script interpreter.

The registry source and project lock are never written. Each observer process gets
its own trace file; its records are emitted at the actual C++ consumption sites.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CRATE = ROOT / "crates/offline-native"


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _tree(path: Path) -> str:
    h = hashlib.sha256()
    for p in sorted(x for x in path.rglob('*') if x.is_file()):
        h.update(p.relative_to(path).as_posix().encode() + b'\0')
        h.update(bytes.fromhex(_sha(p)))
    return h.hexdigest()


def _replace(s: str, old: str, new: str) -> str:
    if s.count(old) != 1:
        raise ValueError(f"pinned interpreter instrumentation anchor count {s.count(old)}: {old[:90]}")
    return s.replace(old, new, 1)


HEADER = r'''
#include <cstdio>
#include <cstdlib>
static thread_local const char* vm_phase = "unknown";
static thread_local size_t vm_pc = 0, vm_ordinal = 0, vm_sigindex = 0, vm_keyindex = 0;
static thread_local int vm_opcode = 0;
static FILE* vm_file() { const char* p = std::getenv("ZPOON_SCRIPT_TRACE"); return p ? std::fopen(p, "a") : nullptr; }
template <typename V> static void vm_hex(FILE* f, const V& v) { for (auto c : v) std::fprintf(f, "%02x", (unsigned char)c); }
template <typename V> static void vm_site(FILE* f, const V& program) {
    std::fprintf(f, "\"phase\":\"%s\",\"program\":\"", vm_phase); vm_hex(f, program);
    std::fprintf(f, "\",\"pc\":%zu,\"ordinal\":%zu,\"opcode\":%d", vm_pc, vm_ordinal, vm_opcode);
}
template <typename P, typename V> static void vm_attempt(const P& program, const V& sig, const V& key) {
    if (FILE* f = vm_file()) { std::fprintf(f, "{\"kind\":\"attempt\","); vm_site(f, program);
        std::fprintf(f, ",\"signatureIndex\":%zu,\"keyIndex\":%zu,\"operand\":\"", vm_sigindex, vm_keyindex);
        vm_hex(f,sig); std::fprintf(f,"\",\"key\":\""); vm_hex(f,key); std::fprintf(f,"\"}\n"); std::fclose(f); }
}
'''


def _instrument(text: str) -> str:
    text = HEADER + text
    text = _replace(text, '    int nOpCount = 0;\n', '    int nOpCount = 0;\n    size_t vm_next_ordinal = 0;\n')
    text = _replace(text, '            if (!script.GetOp(pc, opcode, vchPushValue))',
                    '            vm_pc = pc - script.begin(); vm_ordinal = vm_next_ordinal++;\n            if (!script.GetOp(pc, opcode, vchPushValue))')
    text = _replace(text, '            if (vchPushValue.size() > MAX_SCRIPT_ELEMENT_SIZE)',
                    '            vm_opcode = (int)opcode;\n            if (vchPushValue.size() > MAX_SCRIPT_ELEMENT_SIZE)')
    text = _replace(text, '                    popstack(stack);\n                    stack.push_back(vchHash);', r'''                    if (FILE* f = vm_file()) {
                        const char* alg = opcode == OP_RIPEMD160 ? "ripemd160" : opcode == OP_SHA1 ? "sha1" : opcode == OP_SHA256 ? "sha256" : opcode == OP_HASH160 ? "hash160" : "hash256";
                        std::fprintf(f,"{\"kind\":\"hash\","); vm_site(f, script); std::fprintf(f,",\"algorithm\":\"%s\",\"input\":\"",alg);
                        vm_hex(f,vch); std::fprintf(f,"\",\"output\":\""); vm_hex(f,vchHash); std::fprintf(f,"\"}\n"); std::fclose(f);
                    }
                    popstack(stack);
                    stack.push_back(vchHash);''')
    text = _replace(text, '                    valtype& vchPubKey = stacktop(-1);\n\n                    if (!CheckSignatureEncoding',
                    '                    valtype& vchPubKey = stacktop(-1);\n\n                    vm_sigindex = vm_keyindex = 0; vm_attempt(script, vchSig, vchPubKey);\n                    if (!CheckSignatureEncoding')
    text = _replace(text, '                    bool fSuccess = true;\n                    while (fSuccess && nSigsCount > 0)',
                    '                    const int vm_initial_sigs = nSigsCount, vm_initial_keys = nKeysCount;\n                    bool fSuccess = true;\n                    while (fSuccess && nSigsCount > 0)')
    text = _replace(text, '                        if (!CheckSignatureEncoding(vchSig, flags, serror) || !CheckPubKeyEncoding(vchPubKey, flags, serror)) {',
                    '                        vm_sigindex = vm_initial_sigs - nSigsCount; vm_keyindex = vm_initial_keys - nKeysCount; vm_attempt(script, vchSig, vchPubKey);\n                        if (!CheckSignatureEncoding(vchSig, flags, serror) || !CheckPubKeyEncoding(vchPubKey, flags, serror)) {')
    text = _replace(text, '''    if (!VerifySignature(vchSig, pubkey, sighash))
        return false;

    return true;''', r'''    bool vm_result = VerifySignature(vchSig, pubkey, sighash);
    if (FILE* f = vm_file()) {
        std::fprintf(f,"{\"kind\":\"verify\","); vm_site(f, scriptCode);
        std::fprintf(f,",\"signatureIndex\":%zu,\"keyIndex\":%zu,\"operand\":\"",vm_sigindex,vm_keyindex);
        vm_hex(f,vchSigIn); std::fprintf(f,"\",\"key\":\""); vm_hex(f,vchPubKey);
        std::fprintf(f,"\",\"der\":\""); vm_hex(f,vchSig);
        std::fprintf(f,"\",\"tag\":%d,\"digest\":\"", nHashType);
        vm_hex(f,sighashArray); std::fprintf(f,"\",\"result\":%s}\n",vm_result ? "true" : "false"); std::fclose(f);
    }
    return vm_result;''')
    # The array was local to the try block; retain it for the post-call observation.
    text = _replace(text, '    uint256 sighash;\n    try {\n        std::array<uint8_t, 32> sighashArray;',
                    '    uint256 sighash;\n    std::array<uint8_t, 32> sighashArray;\n    try {')
    for phase, script in [('unlock', 'scriptSig'), ('lock', 'scriptPubKey'), ('redeem', 'pubKey2')]:
        anchor = f'    if (!EvalScript(stack, {script}, flags, checker, consensusBranchId, serror))'
        if phase == 'redeem': anchor = '        ' + anchor.lstrip()
        indent = '        ' if phase == 'redeem' else '    '
        text = _replace(text, anchor, indent + f'vm_phase = "{phase}";\n' + anchor)
    return text


def prepare_instrumented_copy(destination: str | Path) -> dict:
    """Prepare a fresh isolated workspace and return reproducible source identities."""
    dest = Path(destination).resolve()
    cargo = Path(os.environ.get('CARGO_HOME', Path.home()/'.cargo')).resolve()
    if dest.is_relative_to(ROOT) or dest.is_relative_to(cargo):
        raise ValueError('instrumentation must be outside the checkout and cargo cache')
    if dest.exists() and any(dest.iterdir()):
        raise ValueError("instrumentation destination must be empty")
    matches = list((cargo/'registry/src').glob('index.crates.io-*/libzcash_script-0.2.0'))
    if len(matches) != 1: raise ValueError("expected exactly one locked libzcash_script 0.2.0 source")
    original = matches[0].resolve()
    dest.mkdir(parents=True, exist_ok=True)
    patched = dest/'libzcash_script'
    shutil.copytree(original, patched)
    cpp = patched/'depend/zcash/src/script/interpreter.cpp'
    source_hash = _tree(original)
    cpp.write_text(_instrument(cpp.read_text()))
    workspace = dest/'workspace'
    package = workspace/'crates/offline-native'
    package.mkdir(parents=True)
    root_manifest = (ROOT/'Cargo.toml').read_text()
    root_manifest = _replace(root_manifest,
        'members = ["crates/validation-core", "crates/zebra-oracle", "crates/validation-runner", "xtask"]',
        'members = ["crates/validation-core"]')
    (workspace/'Cargo.toml').write_text(root_manifest)
    shutil.copy2(CRATE/'Cargo.toml', package/'Cargo.toml')
    shutil.copy2(CRATE/'Cargo.lock', package/'Cargo.lock')
    (package/'src').symlink_to(CRATE/'src', target_is_directory=True)
    (workspace/'crates/validation-core').symlink_to(ROOT/'crates/validation-core', target_is_directory=True)
    (workspace/'vendor').symlink_to(ROOT/'vendor', target_is_directory=True)
    primitives = list((cargo/'registry/src').glob('index.crates.io-*/zcash_primitives-0.31.0'))
    if len(primitives) != 1: raise ValueError('expected exactly one locked zcash_primitives 0.31.0 source')
    identity = {'originalTreeSha256':source_hash, 'originalCppSha256':_sha(original/'depend/zcash/src/script/interpreter.cpp'),
                'instrumentedTreeSha256':_tree(patched), 'instrumentedCppSha256':_sha(cpp),
                'instrumenterSha256':_sha(Path(__file__)),
                'manifestSha256':_sha(package/'Cargo.toml'), 'originalLockSha256':_sha(CRATE/'Cargo.lock'),
                'observerSha256':_sha(CRATE/'src/bin/script-vm-observe.rs'),
                'zebraScriptSha256':_sha(ROOT/'vendor/zebra/zebra-script/src/lib.rs'),
                'zebraChainSourceSha256':_tree(ROOT/'vendor/zebra/zebra-chain/src'),
                'zcashPrimitivesSourceSha256':_tree(primitives[0]/'src')}
    (dest/'identity.json').write_text(json.dumps(identity, sort_keys=True)+'\n')
    return identity


def build_instrumented(destination: str | Path, target_dir: str | Path) -> dict:
    """Build just the observer offline against the temporary patched crate and lock."""
    dest = Path(destination).resolve()
    identity = json.loads((dest/'identity.json').read_text())
    if _tree(dest/'libzcash_script') != identity['instrumentedTreeSha256']:
        raise ValueError('instrumented source changed after preparation')
    target = Path(target_dir).resolve()
    cargo = Path(os.environ.get('CARGO_HOME', Path.home()/'.cargo')).resolve()
    if target.is_relative_to(ROOT) or target.is_relative_to(cargo):
        raise ValueError('instrumented target must be outside checkout and cargo cache')
    if (_sha(CRATE/'src/bin/script-vm-observe.rs') != identity['observerSha256']
        or _sha(ROOT/'vendor/zebra/zebra-script/src/lib.rs') != identity['zebraScriptSha256']
        or _tree(ROOT/'vendor/zebra/zebra-chain/src') != identity['zebraChainSourceSha256']):
        raise ValueError('observer or Zebra source changed after preparation')
    primitives = list((cargo/'registry/src').glob('index.crates.io-*/zcash_primitives-0.31.0'))
    if len(primitives) != 1 or _tree(primitives[0]/'src') != identity['zcashPrimitivesSourceSha256']:
        raise ValueError('locked digest source changed after preparation')
    manifest = dest/'workspace/crates/offline-native/Cargo.toml'
    if (_sha(Path(__file__)) != identity['instrumenterSha256']
        or _sha(manifest) != identity['manifestSha256']
        or _sha(manifest.parent/'Cargo.lock') != identity['originalLockSha256']):
        raise ValueError('instrumenter or isolated build inputs changed after preparation')
    config = f'patch.crates-io.libzcash_script.path={json.dumps(str(dest/"libzcash_script"))}'
    subprocess.run(['cargo','build','--offline','--manifest-path',str(manifest),'--target-dir',str(target),
                    '--no-default-features','--bin','script-vm-observe','--config',config], check=True, cwd=dest)
    binary = target/'debug/script-vm-observe'
    return {**identity, 'binary':str(binary), 'binarySha256':_sha(binary),
            'isolatedLockSha256':_sha(manifest.parent/'Cargo.lock'),
            'rustc':subprocess.check_output(['rustc','--version'],text=True).strip()}
