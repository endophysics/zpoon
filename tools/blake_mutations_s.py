"""Trusted BLAKE2s probe, frozen high counters and ordered changes for blake_mutations."""

EXPECTED = {
    "hash:0": "6038edad6295663cbde216cc42ea1ab475e7201134b402ef1af74f4af53984cf",
    "hash:1": "b6bca07f6fc4cddc965f0c338a501e70dc75010eac986570dfd0e3407081995b",
    "hash:3": "9ab2401f0128a30b2c2cc4ec21b560abd02dc8274dfc14bebc9a1239ab9f5629",
    "hash:63": "dcba3606b5460dfb7d5192db966358776326d26e48950a27928243f2a59e3eb2",
    "hash:64": "81edcc29f73f679448a6867ab0a7391235613a79af216a6c4eadf25ed99e4159",
    "hash:65": "b8de66643ad1e6c137223c54e25874a0d5c140b975f35e9b8f396a8f93742c73",
    "hash:200": "1e3d7e28a8074923f794e9ce476a7a6daec03332fc5b969ade299cd32780ec7c",
    "zero:abc": "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982",
    "zero:empty": "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9",
    "counter:4294967295": "69f073b6d4d1a3275a2f33fdafa7b56d63d4aa32dc1ba5b946263a7bbcc110d3",
    "counter:4294967296": "c63c8b6fc129a4e966c656b1bd171da6c8033076273f4652e2f31fa592241a99",
    "counter:4294967303": "1c5ee1567998c832ab1024fc4d2a60a12b225816e88fb319f30c7aa00236ef8e",
}

PROBE = r"""import Zcash.Primitives.Blake2s256.Exec
open Zcash.Primitives.Blake2s256

def p : Personalization := ⟨⟨#[0,128,255,1,2,3,4,5]⟩, rfl⟩
def input (n : Nat) : ByteArray := ⟨((List.range n).map UInt8.ofNat).toArray⟩
def hex (a : ByteArray) : String := String.join <| a.data.toList.map fun b =>
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s
#eval do
  for n in [0,1,3,63,64,65,200] do
    IO.println s!"hash:{n}:{hex (hash p (input n)).val}"
  IO.println s!"zero:abc:{hex (unpersonalized "abc".toUTF8).val}"
  IO.println s!"zero:empty:{hex (unpersonalized ByteArray.empty).val}"
  for n in [4294967295,4294967296,4294967303] do
    let h := Exec.compression (Exec.initial p) (Exec.block (input 64) 0) n false
    IO.println s!"counter:{n}:{hex (Exec.output h).val}"
"""

# (id, file relative to primitive, exact old source, replacement, witness, compare bytes)
MUTANTS = []
for before, after in [("16", "15"), ("12", "11"), ("8", "9"), ("7", "6")]:
    MUTANTS.append(
        (
            "rotate-" + before,
            "Compression/Exec.lean",
            f"rotr (v[{'d' if before in ('16', '8') else 'b'}] ^^^ v[{'a' if before in ('16', '8') else 'c'}]) {before}",
            f"rotr (v[{'d' if before in ('16', '8') else 'b'}] ^^^ v[{'a' if before in ('16', '8') else 'c'}]) {after}",
            "hash:3",
            32,
        )
    )
MUTANTS += [
    (
        "word-width-64-rotation",
        "Compression/Exec.lean",
        "(x >>> n) ^^^ (x <<< (32 - n))",
        "((x.toUInt64 >>> n.toUInt64) ^^^ (x.toUInt64 <<< (64 - n.toUInt64))).toUInt32",
        "hash:3",
        32,
    ),
    ("word-width-64-arithmetic", "Exec.lean", "UInt32", "UInt64", "hash:3", 32),
    (
        "nine-rounds",
        "Exec.lean",
        "compress 10 h m count.toUInt32",
        "compress 9 h m count.toUInt32",
        "hash:3",
        32,
    ),
    ("lost-counter-high", "Exec.lean", "(count / 2^32).toUInt32 last", "0 last", "counter:4294967296", 32),
    (
        "swapped-counter-words",
        "Exec.lean",
        "count.toUInt32 (count / 2^32).toUInt32 last",
        "(count / 2^32).toUInt32 count.toUInt32 last",
        "counter:4294967303",
        32,
    ),
    (
        "personal-offset-16",
        "Exec.lean",
        "let h := h.set 6 (IV[6] ^^^ word p.val 0)\n  h.set 7 (IV[7] ^^^ word p.val 4)",
        "let h := h.set 4 (IV[4] ^^^ word p.val 0)\n  h.set 5 (IV[5] ^^^ word p.val 4)",
        "hash:0",
        32,
    ),
    (
        "coupled-personal-offset-16",
        "Exec.lean",
        "let h := h.set 6 (IV[6] ^^^ word p.val 0)\n  h.set 7 (IV[7] ^^^ word p.val 4)",
        "let h := h.set 4 (IV[4] ^^^ word p.val 0)\n  h.set 5 (IV[5] ^^^ word p.val 4)",
        "hash:0",
        32,
    ),
    (
        "personal-as-prefix",
        "Exec.lean",
        "  let last := (msg.size - 1) / 64\n  Exec.output",
        "  let msg : ByteArray := ⟨p.val.data ++ msg.data⟩\n  let p := zeroPersonalization\n  let last := (msg.size - 1) / 64\n  Exec.output",
        "hash:0",
        32,
    ),
    (
        "extra-final-block",
        "Exec.lean",
        "let last := (msg.size - 1) / 64",
        "let last := msg.size / 64",
        "hash:64",
        32,
    ),
    (
        "omitted-partial-final",
        "Exec.lean",
        "let last := (msg.size - 1) / 64",
        "let last := (msg.size / 64) - 1",
        "hash:65",
        32,
    ),
    ("counts-padding", "Exec.lean", "(min msg.size (64 * (i + 1)))", "(64 * (i + 1))", "hash:3", 32),
    ("output-word-big-endian", "Exec.lean", "(8 * (i.val % 4))", "(8 * (3 - i.val % 4))", "hash:3", 32),
    ("twenty-byte-initialization", "Exec.lean", "0x01010020", "0x01010014", "hash:3", 20),
]
