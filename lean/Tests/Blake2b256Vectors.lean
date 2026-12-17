module

public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Blake2b256.Batch.Proofs
public import Zcash.Transaction.Identity.V5.Exec
public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Runtime.LegacyIdentity.Sha256

public section

/-! Fixed inputs shared by `#guard` and the compiled downstream probe. Import only the
executable hash here: a correspondence failure must not prevent observing a faulty digest. -/
namespace Tests.Blake2b256

open Zcash.Primitives.Blake2b256
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Encoding.Fields (appendLE)

structure Observation where
  id : String
  expected : String
  actual : String
  deriving Lean.ToJson

def Observation.passed (row : Observation) : Bool := row.actual == row.expected

def personal : Personalization :=
  ⟨⟨#[0xff, 0x80, 0x00, 0x42, 0x10, 0x00, 0x07, 0x01, 0x88, 0x00, 0x7f, 0x20, 0xa5, 0xc3, 0x00, 0xe1]⟩, rfl⟩

def counting (n : Nat) : ByteArray := ⟨((List.range n).map UInt8.ofNat).toArray⟩

-- The block number contributes separately, so bytes i and i+256 differ.
def pattern (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (UInt8.ofNat (37 * i + 19 * (i / 128) + 11))
  return out

def offsetWitness : ByteArray := ⟨(Array.replicate 256 0).push 1⟩

-- BLAKE2/BLAKE2 ed1974ea83433eba7b2d95c5dcd9ac33cb847913, ref/blake2b-ref.c,
-- sequential, zero salt, outlen 32. Cross-checked with hashlib.blake2b(digest_size=32,
-- person=...). The original counting vectors were also checked with blake2b_simd 1.0.5.
def fullBlock : List UInt8 :=
  [0x02, 0x34, 0xb8, 0xd7, 0xc3, 0x48, 0x81, 0x60, 0x3b, 0x5f, 0x3e, 0x59, 0x05, 0x26, 0x95, 0x10,
   0xb2, 0x24, 0x48, 0x70, 0x78, 0x7b, 0x12, 0x1a, 0x7b, 0x21, 0x12, 0xae, 0x83, 0xcf, 0x79, 0x47]

def emptyDigest := "f3c83191cfe5b63f7d24523f8b4aa61005152d19892df1ffe161f6b1c77ac870"
def offsetDigest := "4ec241ac93ebbac8c4976845ccc1c48595a39c292b2c2c45569137cc5781e62f"

def hashCases (hash : Interpretation) : List Observation :=
  let check := fun name msg expected => Observation.mk name expected (encodeHex (hash personal msg).val)
  let counted := fun n => check s!"counting-{n}" (counting n)
  let varied := fun n => check s!"pattern-{n}" (pattern n)
  let zeros : Personalization := ⟨⟨Array.replicate 16 0⟩, by decide⟩
  [counted 0 emptyDigest,
   counted 127 "d9dbf9c0ea5610ef09b9e7b673c09b6dddb5b8e6090d791bb7bdb3410b81d10c",
   counted 128 (encodeHex ⟨fullBlock.toArray⟩),
   counted 129 "5fbd86ffd403ca4c4f0c01f832ec62058754267c33e41b13a7a2cda6994d7913",
   counted 256 "6771b66c9d5d8f3357dc63797a4a31170b47ede1e4da6712ebe05fd7dd4312e9",
   counted 257 "9474d6aaa00fb5a6bbc79988fabed53f6e5dc9b93ac08e6159e316b2ad17250f",
   ⟨"zero-person-128", "c3582f71ebb2be66fa5dd750f80baae97554f3b015663c8be377cfcb2488c1d1",
     encodeHex (hash zeros (counting 128)).val⟩,
   check "offset-257" offsetWitness offsetDigest,
   varied 1 "edc319f28aee15347af1a415b7c1a9ae00097def7c0b5dfcdc2ba03090eb0009",
   varied 7 "9d8faad8d22254896ca118486c1f5819b74253f1b66083ddb27c9641a9d2c57b",
   varied 8 "e564749d41f25709865df516d562730ff00b7b9c1f94985fc89753a50eb2fb8e",
   varied 9 "99b86d3c30e3086b1e61393bf0078d7106d8d40fb7faaba417dd2b31e2d5d669",
   varied 255 "a7415cfb1eb0e6214d9d04a784aaec15030ab6c8e1c006167f582c193813298c",
   varied 383 "eb91e3fc256952cecc2b2926b441b307840ca58a61be4e7def9cd3ee87ebc675",
   varied 384 "a23ed8fe62640eec4867b2d1048ba29f35386657a8e6f005f309b0f2345a71a4",
   varied 385 "0492067ac7783d840caec8fb234c42e6549d5c4a12df89ca93ce03a9b897e1a9",
   varied 511 "a8e09af348ec70ef3b310557ccb29acad4b9874cb3b7b5365a0e91c5a68b2147",
   varied 512 "b0fd204795c21842dbbffd65a547b36d15f4893d91574cf94c260256df410795",
   varied 513 "68c6eae0deea8cdfd2840aa6eac8e351541bd76e4faf0925f0c2c62bfa86a8c2"]

private def stateHex (h : Vector UInt64 8) : String :=
  encodeHex (h.toArray.foldl (fun out word => appendLE out 8 word.toNat) (ByteArray.emptyWithCapacity 64))

-- https://eips.ethereum.org/EIPS/eip-152#test-cases, vectors 4–7. Literal h and padded
-- "abc" in LE words; outputs in published byte order, not computed from the model's IV.
def publishedCases : List Observation :=
  let h : Vector UInt64 8 := #v[0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
  let m := (Vector.replicate 16 (0 : UInt64)).set 0 0x636261
  let check := fun id r f expected => Observation.mk id expected (stateHex (Compression.compress r h m 3 0 f))
  [check "eip152-4" 0 true
     "08c9bcf367e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5d282e6ad7f520e511f6c3e2b8c68059b9442be0454267ce079217e1319cde05b",
   check "eip152-5" 12 true
     "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923",
   check "eip152-6" 12 false
     "75ab69d3190a562c51aef8d88f1c2775876944407270c42c9844252c26d2875298743e7f6d5ea2f2d3e8d226039cd31b4e426ac4f2d3d666a610c2116fde4735",
   check "eip152-7" 1 true
     "b63a380cb2897d521994a85234ee2c181b5f844d2c624c002677e9703449d2fba551b3a8333bcdf5f2f7e08993d53923de3d64fcc68c034e717b9293fed7a421"]

-- Without any mixing, feed-forward word 5 is IV[5] XOR t1 (RFC 7693 §3.2).
def highWord : UInt64 :=
  (Compression.compress 0 (Vector.replicate 8 0) (Vector.replicate 16 0) 0 1 false)[5]

def expectedHighWord : UInt64 := 0x9b05688c2b3e6c1e

-- Synthetic counters, not message lengths. The reference C blake2b_compress above
-- was called on h = bytes 0..63, m = bytes 64..191, t = LE128(n), f[0] = 0 or ~0.
-- Cross-checked with Ironwood ab5d90f's scripts/blake2b_rfc7693.py.
def counterCases : List Observation :=
  let h : Vector UInt64 8 := Vector.ofFn fun i => 0x0706050403020100 + i.val.toUInt64 * 0x0808080808080808
  let m : Vector UInt64 16 := Vector.ofFn fun i => 0x4746454443424140 + i.val.toUInt64 * 0x0808080808080808
  let check := fun id n f expected => Observation.mk id expected (stateHex (Exec.compression h m n f))
  let word := fun (x : UInt64) => encodeHex (appendLE ByteArray.empty 8 x.toNat)
  let carry := "c7addd85e7a64d80b176b16fb81aab91206edc6cba2677ebec86a3b573474b21c318c1ef8c1600e66c7384fea21c69cf5c152a68405180b0e109fc8300ae5b9e"
  [⟨"high-word-0", word expectedHighWord, word highWord⟩,
   ⟨"high-word-12", carry, stateHex (Compression.compress 12 h m 0 1 true)⟩,
   check "counter-minus" (2^64 - 1) false
     "eff0c549d6f08061a659540c0ba9c7c938fe340421791d89cf2b064884093a52029066c531f67b521af84fdfc1fa40d928a3e5ae230c83167ae0dc6ca7e4a66d",
   check "counter-carry" (2^64) true carry,
   check "counter-plus" (2^64 + 1) false
     "57d6c8f676fb700505d282ef9fe53747165fde65a2fe5d95ecc24f2371345c170bb734a8f7fed89f1efef40d133793a3463743c6d445ab0d3ef77efadd54ae56",
   check "counter-max" (2^128 - 1) true
     "0ab54fdc783de1f6b15388b8ffc922b2f6378b91cb947b01df419ed48fda87d7346e552c77df3ad581735584e5e900d9600924b02dd08b8e712ca7cbb07e036d"]

-- Raw TxIDs from Zebra zebra-test/src/zip0244.rs, zero-based indices.
def transparent : ByteArray :=
  ⟨#[0x05, 0x00, 0x00, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2, 0xc2, 0xeb, 0x51, 0x8f,
     0x68, 0x98, 0x4d, 0x02, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x06, 0x04, 0x68, 0x98, 0x4d, 0x02, 0x00,
     0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00]⟩

def stagedIdentity (hash : Interpretation) (tx : ByteArray) : Except String String := do
  let .ok (direct, v) := Zcash.Transaction.Identity.V5.decodeExact hash ⟨tx, 0, tx.size⟩
    | throw "V5 decode failed"
  let .ok staged := Zcash.Transaction.Digest.V5.Staged.runM (m := Id)
    (Batch.ideal hash) ⟨7, 3, 0, none, none⟩ (Zcash.Transaction.Identity.V5.tree v)
    | throw "V5 staged evaluation failed"
  unless direct.raw == staged do throw "direct and staged V5 identities disagree"
  return encodeHex staged.val

def transparentDigest := "28d16c3cd78a6b7a50b11a1b8417764c4e63c6e3d8aa289f7e87e39845872764"

end Tests.Blake2b256
