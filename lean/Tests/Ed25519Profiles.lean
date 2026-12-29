module

import Zcash.Validation.Historical.JoinSplitPlan.Ed25519
meta import Zcash.Validation.Historical.JoinSplitPlan.Ed25519
meta import Zcash.Encoding.Fields.LittleEndian

namespace Tests.Ed25519Profiles

open Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Pools.Sprout.Statement.Ed25519
open Zcash.Encoding.Fields (appendLE)

private def counting : ByteArray := ⟨((List.range 32).map UInt8.ofNat).toArray⟩

private def input (r a s : Nat) (rev : SignatureRevision := .preCanopy) : SignatureInput :=
  ⟨rev, appendLE ByteArray.empty 32 a, appendLE (appendLE ByteArray.empty 32 r) 32 s, counting⟩

-- Fixed challenges isolate the group equations from the hash. These inputs
-- are model cases, not signed messages or evidence of native acceptance.
private def fixedChallenge (k : Nat) : Sha512 := fun _ => BitVec.ofNat 512 k

private def baseR : Nat := 0x6666666666666666666666666666666666666666666666666666666666666658

-- Retained PHGR receipt at height 102, tx index 1, raw SHA-256
-- 8b07016f5bc7d2ec838121cae5a2527df4f589e11ac920706c0ea72759fe84d6.
private def retained : SignatureInput :=
  { input
      0x835e9d8d9c6d571ff8fc4b19a2c543f2e394a10f1ca1ef62d56256843576bbd9
      0x25a83d69a5df69135caa2548f71975bc66396e459766f2703de9022027ee9075
      0x032438e5b3152c62957c47872988ee81ee836085fe4004cc408f29fc983b8265 with
    message := appendLE ByteArray.empty 32
      0x4957ff46644bf1404d427f7eae03c44ba6d9ab7a8a56e5599801b463a0af5334 }

private def check (tag : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError tag)
  IO.println tag

#eval do
  let zero := fixedChallenge 0
  let ordinary := input baseR 1 1
  check "exact scalar: ell - 1 is admitted" <|
    verifyLegacyWith zero (input (2^255 + baseR) 1 (ell - 1))
  check "exact scalar: ell is not repaired to zero" <|
    !verifyProtocolWith zero (input 1 1 ell .canopy)
  check "exact scalar: ell + 1 is not repaired to one" <|
    !verifyLegacyWith zero (input baseR 1 (ell + 1))
  check "exact message length" <|
    !verifyLegacyWith zero { ordinary with message := counting.push 0 }
  check "legacy rejects only the raw all-zero key here" <|
    verifyLegacyWith zero ordinary && !verifyLegacyWith zero (input baseR 0 1) &&
      verifyProtocolWith zero (input baseR 0 1)
  check "permissive key: noncanonical y and both x=0 signs" <|
    verifyLegacyWith zero (input baseR (p + 1) 1) &&
      verifyLegacyWith zero (input baseR (2^255 + 1) 1)
  check "non-square key and R are rejected (y=2)" <|
    !verifyLegacyWith zero (input baseR 2 1) && !verifyProtocolWith zero (input 2 1 0 .canopy)
  check "the pre-Canopy R exclusion is on original bytes" <|
    !verifyProtocolWith zero (input 1 1 0) && verifyProtocolWith zero (input (2^255 + 1) 1 0)
  check "legacy compares canonical R bytes, not decoded points" <|
    !verifyLegacyWith zero (input (2^255 + 1) 1 0)
  let torsionKey := input baseR (p - 1) 1
  let k := fixedChallenge ell
  check "only legacy reduces the challenge before the uncofactored equation" <|
    !verifyProtocolWith k torsionKey && verifyLegacyWith k torsionKey
  check "Canopy clears torsion on either side without a small-order ban" <|
    verifyProtocolWith k { torsionKey with revision := .canopy } &&
      verifyProtocolWith zero (input (p - 1) 1 0 .canopy)
  let raw := input (2^255 + 1) (p + 1) 0 .canopy
  -- CPython hashlib SHA-512 of LE32(2^255 + 1) || LE32(p + 1) || bytes(0..31),
  -- then int.from_bytes(digest, 'little'); neither point encoding is normalized.
  check "concrete SHA-512 takes original R, key, and message bytes in that order" <|
    challenge concreteSha512 raw ==
      0xfde71ef953813a23f4dc63692a2582183ef2855abd64475ce87eb9d5133d91760e323694d54caa27b2aff318cf2cd654770754e0cf3e018f2a753f33107aa21e
  check "concrete sodium adapters: retained PHGR signature" <|
    Ed25519Adapter.sodium1015.verify retained && Ed25519Adapter.sodium1018ZcashPatches.verify retained
  check "concrete adapter revision gates" <|
    Ed25519Adapter.zip215.verify raw &&
      !Ed25519Adapter.zip215.verify { raw with revision := .preCanopy } &&
      !Ed25519Adapter.sodium1018ZcashPatches.verify { retained with revision := .canopy }

end Tests.Ed25519Profiles
