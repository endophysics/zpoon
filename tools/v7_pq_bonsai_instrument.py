"""Instrument a throwaway copy of the exact selected verifier; never edit the vendor."""
import collections
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path


def _replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"instrumentation anchor mismatch: {path.name}: {old[:60]}")
    path.write_text(text.replace(old, new))


def prepare(root: Path, destination: Path):
    source = Path(root) / "crates" / "bonsai-native"
    shutil.copytree(source, destination, ignore=shutil.ignore_patterns("target"))
    manifest = destination / "Cargo.toml"
    _replace(manifest, 'fixture-factory = ["zpq-blake2-160/sign"]',
             'fixture-factory = ["zpq-blake2-160/sign"]\ninstrument = ["zpq-blake2-160/std"]')
    h = destination / "vendor" / "bonsai" / "src" / "hash.rs"
    text = h.read_text()
    text += '''
// Qualification-only instrumentation, in a disposable copy.
pub(crate) fn pqlog(person: &[u8], input: &[u8], output: &[u8]) {
    fn hex(bytes: &[u8]) -> std::string::String {
        use std::fmt::Write;
        let mut out = std::string::String::new();
        for b in bytes { write!(&mut out, "{b:02x}").unwrap(); }
        out
    }
    std::eprintln!("PQTRACE {} {} {}", hex(person), hex(input), hex(output));
}
'''
    h.write_text(text)
    _replace(h, '''        truncate(
            &Blake2s256::from_core(self.short.clone())
                .chain_update(address)
                .chain_update(value)
                .finalize(),
        )''', '''        let output = Blake2s256::from_core(self.short.clone())
            .chain_update(address).chain_update(value).finalize();
        let input = [&self.pk_seed[..], &[0u8; 44], &address, value].concat();
        pqlog(&[0; 8], &input, &output);
        truncate(&output)''')
    _replace(h, '''        truncate(
            &Blake2s256::from_core(self.short.clone())
                .chain_update(address)
                .chain_update(left)
                .chain_update(right)
                .finalize(),
        )''', '''        let output = Blake2s256::from_core(self.short.clone())
            .chain_update(address).chain_update(left).chain_update(right).finalize();
        let input = [&self.pk_seed[..], &[0u8; 44], &address, left, right].concat();
        pqlog(&[0; 8], &input, &output);
        truncate(&output)''')
    _replace(h, '''        truncate(
            &Blake2b512::from_core(self.long.clone())
                .chain_update(address)
                .chain_update(nodes.as_flattened())
                .finalize(),
        )''', '''        let output = Blake2b512::from_core(self.long.clone())
            .chain_update(address).chain_update(nodes.as_flattened()).finalize();
        let input = [&self.pk_seed[..], &[0u8; 108], &address, nodes.as_flattened()].concat();
        pqlog(&[0; 16], &input, &output);
        truncate(&output)''')
    _replace(h, '''    PersonalizedBlake2b512::new(MESSAGE_PERSONALIZATION)
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(header)
        .chain_update(context)
        .chain_update(message)
        .finalize()''', '''    let input = [&randomizer[..], &public_key[..], &header, context, message].concat();
    let output = PersonalizedBlake2b512::new(MESSAGE_PERSONALIZATION).chain_update(&input).finalize();
    pqlog(MESSAGE_PERSONALIZATION, &input, &output);
    output''')
    _replace(h, '''    PersonalizedBlake2b512::new(DIGEST_PERSONALIZATION)
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(&inner_hash(randomizer, public_key, message_with_context))
        .finalize()''', '''    let inner = inner_hash(randomizer, public_key, message_with_context);
    let input = [&randomizer[..], &public_key[..N], &inner].concat();
    let output = PersonalizedBlake2b512::new(DIGEST_PERSONALIZATION).chain_update(&input).finalize();
    pqlog(DIGEST_PERSONALIZATION, &input, &output);
    output''')
    w = destination / "vendor" / "bonsai" / "src" / "wots.rs"
    _replace(w, '''    let digest = group.digest(&counter[2..]);
    let digits =''', '''    let digest = group.digest(&counter[2..]);
    let address = key.address(Kind::WotsChain, [key.leaf, 0, 0]);
    let input = [&hashes.pk_seed[..], &address, message, counter].concat();
    crate::hash::pqlog(WOTS_PERSONALIZATION, &input, &digest);
    let digits =''')
    return {p.relative_to(destination).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (manifest, h, w)}


def build(root: Path, destination: Path):
    overlay = prepare(root, destination)
    target = destination / "build-target"
    command = ["cargo", "+stable", "build", "--release", "--locked", "--features", "instrument", "--target-dir", str(target)]
    subprocess.run(command, cwd=destination, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    binary = target / "release" / "bonsai-native"
    metadata = {
        "command": ["cargo", "+stable", "build", "--release", "--locked", "--features",
                    "instrument", "--target-dir", "<overlay>/build-target"],
        "features": ["instrument", "zpq-blake2-160/std"],
        "rustc": subprocess.check_output(["rustc", "+stable", "--version"], text=True).strip(),
        "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        "overlay_sha256": overlay,
    }
    return binary, metadata


def capture(binary, request):
    import json
    process = subprocess.run([str(binary)], input=json.dumps(request) + "\n", text=True,
                             capture_output=True, check=True)
    calls = []
    for line in process.stderr.splitlines():
        if not line.startswith("PQTRACE "):
            raise ValueError(f"unexpected instrumentation output: {line}")
        _, person, data, result = line.split(" ")
        calls.append((bytes.fromhex(person), bytes.fromhex(data), bytes.fromhex(result)))
    return json.loads(process.stdout), calls


def compare(expected, actual):
    if collections.Counter(expected) != collections.Counter(actual):
        raise ValueError("instrumented native full-hash transcript disagrees with independent verifier")
