module

import Zcash.Primitives.Groth16.Verifier.Exec
meta import Zcash.Primitives.Groth16.Verifier.Exec

namespace Tests.Groth16VerifierFixtures

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 pairing pairingCheck)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError s!"{label}: {repr err}")

private def fieldAt (bytes : ByteArray) (i : Nat) : IO BaseField := do
  let n := (List.range 32).foldl (fun acc j => acc + ((bytes.get! (32 * i + j)).toNat <<< (8 * j))) 0
  if h : n < jubjubQ then pure ⟨n, h⟩ else throw (IO.userError "noncanonical fixture scalar")

private def rowPoint (u v : BaseField) : Point :=
  ⟨u, v, BitVec.ofNat 256 (v.val + 2^255 * (u.val % 2))⟩

private def inputsOfRows : (k : SaplingCircuitKind) → List BaseField → IO k.Inputs
  | .spend, [ru, rv, cu, cv, anchor, low, high] => do
    require (low.val < 2^254 && high.val < 4) "invalid fixture nullifier limbs"
    pure ⟨anchor, rowPoint cu cv, BitVec.ofNat 256 (low.val + 2^254 * high.val), rowPoint ru rv⟩
  | .output, [cu, cv, eu, ev, cmu] => pure ⟨rowPoint cu cv, cmu, rowPoint eu ev⟩
  | _, _ => throw (IO.userError "wrong fixture row count")

-- Match the individual SDK control: the original proof is unchanged, and
-- the first canonical Fr row is incremented. This is a verifier input test
-- rather than a claim that the changed instance is admitted by the wire plan.
private def changedInput : (k : SaplingCircuitKind) → k.Inputs → k.Inputs
  | .spend, i => { i with rk := rowPoint (baseOfNat (i.rk.u.val + 1)) i.rk.v }
  | .output, i => { i with cv := rowPoint (baseOfNat (i.cv.u.val + 1)) i.cv.v }

private def fixture (directory : System.FilePath) (id : String) (k : SaplingCircuitKind)
    (controls : Bool) : IO Unit := do
  let raw ← IO.FS.readBinFile (directory / (id ++ ".proof.bin"))
  let fields ← IO.FS.readBinFile (directory / (id ++ ".inputs.bin"))
  require (fields.size == 32 * k.arity) s!"{id}: bad fixture size"
  let rows ← (List.range k.arity).mapM (fieldAt fields)
  let inputs ← inputsOfRows k rows
  let key ← checked s!"{id} key" (selectedKey k)
  let proof ← checked s!"{id} proof" (decodeProof raw)
  let explicit := saplingExplicitInputs k inputs
  require (explicit.map Jubjub.ofField == rows) s!"{id}: incorrect instance order"
  checked s!"{id} exact proof" (checkSaplingProof key inputs raw)
  require ((prepare key.key).verify explicit proof) s!"{id}: prepared proof mismatch"
  if controls then
    match checkSaplingProof key (changedInput k inputs) raw with
    | .error .equation => pure ()
    | _ => throw (IO.userError s!"{id}: changed public input did not fail at the equation")
    require (!verify key.key explicit.reverse proof) s!"{id}: reversed input order accepted"
    require (!verify key.key explicit.tail proof) s!"{id}: short input vector accepted"
    require (!verify key.key (1 :: explicit) proof) s!"{id}: extra leading one accepted"
    let other : SaplingCircuitKind := match k with | .spend => .output | .output => .spend
    let otherKey ← checked s!"{id} other key" (selectedKey other)
    require (!verify otherKey.key explicit proof) s!"{id}: wrong-role key accepted"
    let constant :: first :: rest := key.key.ic
      | throw (IO.userError s!"{id}: missing IC terms")
    require (!constant.projectiveEq first) s!"{id}: indistinguishable IC terms"
    let changed := { key.key with ic := first :: first :: rest }
    require ((accumulate changed.ic explicit).isSome) s!"{id}: changed IC has wrong arity"
    require (!verify changed explicit proof && !(prepare changed).verify explicit proof)
      s!"{id}: same-arity IC substitution accepted"
    IO.println s!"{id}: same-arity IC substitution rejected by both verifiers"
    match checkSaplingProof key inputs (raw.push 0) with
    | .error (.proof .proofLength) => pure ()
    | _ => throw (IO.userError s!"{id}: trailing byte did not fail exact proof admission")
  IO.println s!"{id}: exact and prepared accepted; controls={controls}"

private def checkAccumulator : IO Unit := do
  let g : G1 := G1.generator
  let two := g.mulNat 2
  let five := g.mulNat 5
  let some constant := accumulate [g] [] | throw (IO.userError "constant IC slot missing")
  require (constant.projectiveEq g) "zero explicit inputs dropped the leading IC term"
  let some total := accumulate [g, two, five] [3, 7] | throw (IO.userError "IC arity")
  require (total.projectiveEq (g.mulNat 42)) "wrong constant, order, or coefficient in IC sum"

-- EIP-2537 pairing_check_bls.json, `bls_pairing_e(aG1,bG2)=e(abG1,G2)`,
-- retained in ethereum/EthLib at ed875221f0708d5dd52096020423ddbc54185de3.
-- Both input pairs are finite; the second already contains the sign from the vector.
private def checkPairingVector : IO Unit := do
  let ext := EthLib.Cryptography.Fp2.ofNats (F := Fp)
  let a : G1 := ⟨Fp.ofNat 0x0491d1b0ecd9bb917989f0e74f0dea0422eac4a873e5e2644f368dffb9a6e20fd6e10c1b77654d067c0618f6e5a7f79a,
    Fp.ofNat 0x17cd7061575d3e8034fcea62adaa1a3bc38dca4b50e4c5c01d04dd78037c9cee914e17944ea99e7ad84278e5d49f36c4, Fp.one⟩
  let b : G2 := ⟨ext 0x0bc2357c6782bbb6a078d9e171fc7a81f7bd8ca73eb485e76317359908bb09bd372fd362a637512a9d48019b383e5489
      0x04b8f49c3bac0247a09487049492b0ed99cf90c56263141daa35f011330d3ced3f3ad78d252c51a3bb42fc7d8f182594,
    ext 0x0982d17b17404ac198a0ff5f2dffa56a328d95ec4732d9cca9da420ec7cf716dc63d56d0f5179a8b1ec71fe0328fe882
      0x147c92cb19e43943bb20c5360a6c4347411eb8ffb3d6f19cc428a8dc0cb3fd1eb3ad02b1c21e21c78f65a7691ee63de9, Fp2.one⟩
  let c : G1 := ⟨Fp.ofNat 0x16cae74dc6523e5273dbd2d9d25c53f1e2c453e6d9ba3f605021cfb514fa0bdf721b05f2200f32591d733e739fabf438,
    Fp.ofNat 0x1405df65fb71b738510b3a2fc31c33ef3d884ccc84efb1017341a368bf40727b7ad8cdc8e3fd6b0eb94102488c5cb770, Fp.one⟩
  let d : G2 := ⟨ext 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
      0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e,
    ext 0x0d1b3cc2c7027888be51d9ef691d77bcb679afda66c73f17f9ee3837a55024f78c71363275a75d75d86bab79f74782aa
      0x13fa4d4a0ad8b1ce186ed5061789213d993923066dddaf1040bc3ff59f825c78df74f2d75467e25e0f55f8a00fa030ed, Fp2.one⟩
  let first := pairing a b
  require (!first.isOne) "EIP-2537 vector: first reduced pairing was identity"
  require ((first * pairing c d).isOne) "EIP-2537 vector: reduced product not identity"
  require (pairingCheck #[(a, b), (c, d)]) "EIP-2537 vector: product check disagrees"
  require (!pairingCheck #[(a, b), (c, G1.neg d)]) "EIP-2537 vector: wrong sign accepted"
  IO.println "EIP-2537 nontrivial product, signed control, and IC controls passed"

def run (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected the retained Sapling fixture directory")
  checkAccumulator
  checkPairingVector
  let dir := System.FilePath.mk directory
  fixture dir "v5-h108-t0-output-0" .output true
  fixture dir "v6-h425-t1-output-0" .output false
  fixture dir "v6-h425-t1-output-1" .output false
  fixture dir "v6-h429-t1-spend-0" .spend true
  fixture dir "v6-h429-t1-output-0" .output false
  fixture dir "v6-h429-t1-output-1" .output false

end Tests.Groth16VerifierFixtures

public def main (args : List String) : IO Unit := Tests.Groth16VerifierFixtures.run args
