module

public import Zcash.Primitives.Blake2s256.Proofs
public meta import Zcash.Primitives.Blake2s256.Exec
public meta import Zcash.Primitives.Blake2s256.Model
public meta import Zcash.Primitives.Blake2s256.Compression.Exec

@[expose] public section

namespace Tests.Blake2s256
open Zcash.Primitives.Blake2s256

def personal : Personalization := ⟨⟨#[0, 128, 255, 1, 2, 3, 4, 5]⟩, rfl⟩
def counting (n : Nat) : ByteArray := ⟨((List.range n).map UInt8.ofNat).toArray⟩

def hex (a : ByteArray) : String :=
  String.join <| a.data.toList.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length = 1 then "0" ++ s else s

-- CPython _blake2, exact eight-byte `person`, independently generated; see
-- artifacts/blake-ownership/primitives/blake2s/reference-vectors.txt.
def vectors : List (Nat × String) := [
  (0, "6038edad6295663cbde216cc42ea1ab475e7201134b402ef1af74f4af53984cf"),
  (1, "b6bca07f6fc4cddc965f0c338a501e70dc75010eac986570dfd0e3407081995b"),
  (3, "9ab2401f0128a30b2c2cc4ec21b560abd02dc8274dfc14bebc9a1239ab9f5629"),
  (63, "dcba3606b5460dfb7d5192db966358776326d26e48950a27928243f2a59e3eb2"),
  (64, "81edcc29f73f679448a6867ab0a7391235613a79af216a6c4eadf25ed99e4159"),
  (65, "b8de66643ad1e6c137223c54e25874a0d5c140b975f35e9b8f396a8f93742c73"),
  (200, "1e3d7e28a8074923f794e9ce476a7a6daec03332fc5b969ade299cd32780ec7c")]

#eval do
  for (n, expected) in vectors do
    let actual := hex (hash personal (counting n)).val
    unless actual == expected do throw <| IO.userError s!"vector {n}: {actual}"
  -- RFC 7693 Appendix E, unkeyed BLAKE2s-256 of "abc".
  let actual := hex (unpersonalized "abc".toUTF8).val
  unless actual == "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982" do
    throw <| IO.userError s!"RFC abc: {actual}"
  let empty := hex (unpersonalized ByteArray.empty).val
  unless empty == "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9" do
    throw <| IO.userError s!"empty vector: {empty}"
  IO.println "BLAKE2s vectors passed: 7 personalized, RFC abc, empty"

#guard (parsePersonalization ⟨Array.replicate 7 0⟩).isNone
#guard (parsePersonalization ⟨Array.replicate 9 0⟩).isNone
#guard (parsePersonalization ⟨Array.replicate 8 0⟩).isSome
-- With zero rounds and zero chaining state, output word 5 is IV[5] XOR t1.
#guard (Compression.compress 0 (Vector.replicate 8 0) (Vector.replicate 16 0) 0 1 false)[5] == 0x9b05688d
#guard ((2^32 : Nat).toUInt32 == 0) && (((2^32 : Nat) / 2^32).toUInt32 == 1)
-- Distinguish the offset and partial-word padding in the independent model.
#guard (Model.word (Model.parameterByte personal) 24).toNat == 0x01ff8000
#guard (Model.word (Model.padded (counting 3)) 0).toNat == 0x00020100

end Tests.Blake2s256
