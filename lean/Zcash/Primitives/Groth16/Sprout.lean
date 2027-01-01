module

public import Zcash.Primitives.Groth16.Verifier

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Base
open Zcash.Pools.Sapling (Fr)

/-- The complete immutable `sprout-groth16.vk` bundled by the pinned Zebra
`groth16::SPROUT` loader. Fixed-width literals include all uncompressed
coordinates, including beta G1 and delta G1, and the big-endian IC count.
The material identifies the verification key, not its setup or circuit. -/
def sproutKeyBytes : ByteArray :=
  bytesOfVector (ByteOrder.toBE 48 0x0db882cf5db3e8567f16b4db1772d4d1f5a3fe8d62f0df2eb8a5cfa50806702afde8fc25335eb5ec859c2818b2610b2e) ++
  bytesOfVector (ByteOrder.toBE 48 0x19ab445dac720bb1f2b0cd3336f7a1acc62bf1b3a321826264dc7e469281e23b218394d598689da04e136878ff9a7897) ++
  bytesOfVector (ByteOrder.toBE 48 0x014a78a8d17180a37c4ca8fb231f264ab89bd14863777fc1ffe901fd92444365d18f78237612ac38e39f419c32f08245) ++
  bytesOfVector (ByteOrder.toBE 48 0x15219ec45c26c1fad530514ed891a0d0043acedf348922102e95b3e6d07e0afa94c58aa41480631fc1ca36e55aae51fd) ++
  bytesOfVector (ByteOrder.toBE 48 0x0a416b8187450b28f025c421e3ff14d38f9abd9af2f1046b914b53ab37e9aebba683cb25284e5c22fa341129985250a1) ++
  bytesOfVector (ByteOrder.toBE 48 0x03547de5d005df48265f7cb258162253d56fbc682d106a1ecb07666ebf7524a364e512c37aa62f82d6e7dd4ed8838478) ++
  bytesOfVector (ByteOrder.toBE 48 0x104376a98072766c29959358e9cde6a4985618f65ea257e8f288974f4aedde52e5dac2fb7ae5d30eab7cd828a2c8b15f) ++
  bytesOfVector (ByteOrder.toBE 48 0x15b16f139f2c33ef33d63befe404e696c97077d17ea42f4ff9d82ec456aaf43914a3d07968111a3a348f157e64c0278a) ++
  bytesOfVector (ByteOrder.toBE 48 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e) ++
  bytesOfVector (ByteOrder.toBE 48 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8) ++
  bytesOfVector (ByteOrder.toBE 48 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be) ++
  bytesOfVector (ByteOrder.toBE 48 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801) ++
  bytesOfVector (ByteOrder.toBE 48 0x163a172acc0b2c767845cfbd68b1d833c0339ac63cf9e3ed1118da02b49e4c52f519fa66132d905a832db41dd6016922) ++
  bytesOfVector (ByteOrder.toBE 48 0x15d8a41d6a57d05dd805a02eb757a3368bd5d1ff128a6fb12a0476bc197b0e8b6ccfb87ac654ed63d38c6892eea8a30d) ++
  bytesOfVector (ByteOrder.toBE 48 0x0b1463b9bac462399c6f68c288f3b011ece2f6373b93e3fadb54dc942d507bcda05a890d560ae31b2fe6335c9a20545d) ++
  bytesOfVector (ByteOrder.toBE 48 0x0cc178cc2059a2ed2310ef82009f8ccd9626461349826dba59d3c472c4e714e8627415b0e721423979b63f92d487b472) ++
  bytesOfVector (ByteOrder.toBE 48 0x02fd41281149bc3ac44efacb4cb9a5e08f94a501df13839b119340db136ae7b429286f7badb76ec1ad5cb6a82aba8013) ++
  bytesOfVector (ByteOrder.toBE 48 0x03d215102021c0b077499892e9e395ce26379b791f3aa24332244af952bd63d8b88d3f65b13e72189d2aec114a95eabe) ++
  bytesOfVector (ByteOrder.toBE 4 0x0000000a) ++
  bytesOfVector (ByteOrder.toBE 48 0x0d97f9bc23442f2ad8102c99be160c76f4acbbe094c83dac8842ea5852ee8906c69e5c591086aa4c45f29c75bc53dd46) ++
  bytesOfVector (ByteOrder.toBE 48 0x0174af2943249b84206d65c7541c826b3c51ef10f8ef866d7c456c8aecb52e5ff49befe4f03a8c29e3c5d18ade6f41fd) ++
  bytesOfVector (ByteOrder.toBE 48 0x0e0c186c0a4b6a5439c155f0470f5e858a69103593ed0cea4924ee402b5fffac8c6cce307265ef0a7fd3f3d943dd40a2) ++
  bytesOfVector (ByteOrder.toBE 48 0x01ab5bdc58bd06f03b6e506c4505fb0e60c425b648c7e9b770c338aa47dfe68b512a601266adcacb026bf92b0ad545ef) ++
  bytesOfVector (ByteOrder.toBE 48 0x019e822cf432de2712476848e4973be485f2dab7b7b2c61806132cd823a008b6c3040aa64566fa7e4a36a082c1162699) ++
  bytesOfVector (ByteOrder.toBE 48 0x0a5a402a52d7c9a4a583b534b78436fcc9e54b31ad0d228a12e4a7fd4846f7f1daf4e9de5cb4a81cc5edda80942be9f4) ++
  bytesOfVector (ByteOrder.toBE 48 0x01378546aae41ca23490479020f4c606830d3d52e1202ca591bfe697b570347096e21bd63406cba5513155c28e03f3dc) ++
  bytesOfVector (ByteOrder.toBE 48 0x0ddd3f9c14a6e4ae0a4b8db973b7f913fb5b419fc8e3c1e829b1468e6e389df38ada375f86285a30519c107d6b5bfb60) ++
  bytesOfVector (ByteOrder.toBE 48 0x0c46d90dc5a2cda86f764b71d965e7ede02b7f3ae750484d8abda3adee364ffda5929a24029fcfc012957720eaf4f196) ++
  bytesOfVector (ByteOrder.toBE 48 0x0ff515e37dc31c9db3adde517d7fb0ce3f1dd151611529715994d98485f2cae57f36a0e7a472c891b059f59659bbc04b) ++
  bytesOfVector (ByteOrder.toBE 48 0x0a96b78180f7191125f5e064a22abff870275163a66f9805e741d8b578ec52df3cf18bb548a9b9477e7c257d8f3b7b69) ++
  bytesOfVector (ByteOrder.toBE 48 0x153d0c6dd9a29d335e9d04843413c90f04908f6a7458a73d3839962872e294c9e57c1e8c440b36a110b7e3a89783caa9) ++
  bytesOfVector (ByteOrder.toBE 48 0x17ae7a0bf88c71915691a2a39bd4286a4b7413af95dbcb9243dd3d5e2c10d5631485d6f6950e667cad9ae32dd2bd6128) ++
  bytesOfVector (ByteOrder.toBE 48 0x103707248c026256835c920c2b063a365940ee1d5ae499679dea872eb4aa3e276fbc8ecb7c2954e32311e8ff14c20859) ++
  bytesOfVector (ByteOrder.toBE 48 0x055d14d652bc8eda7f6b2e8cd4684c8af8a5e56fdfd00cd790b718b535f3b0717c065c4cb678105448b5fecf77d00303) ++
  bytesOfVector (ByteOrder.toBE 48 0x0c8347c8764d2a7595e87632ab7ece577dff40d78235f96b38b5e200b8c945eceb153b28c0436732360e38724d8f2f98) ++
  bytesOfVector (ByteOrder.toBE 48 0x01abb94269630f88638f72caac370308512a1d00743c4e3eb73992fca590c811580bee7d53bf375627b02baca5c8f82e) ++
  bytesOfVector (ByteOrder.toBE 48 0x02ca79f2de40bcf0dffa4c2e6f89aff5c59c9f0cad78a0e31b3c2846143ecdb726bddc76dcd3ecd9fa140e42985801b9) ++
  bytesOfVector (ByteOrder.toBE 48 0x18d405db3a6c7fd359c38632a917587ad836cc9f1dc13040b55e0751afe6e1c2369b33c96ac61f1fb1e25bf2021b6308) ++
  bytesOfVector (ByteOrder.toBE 48 0x19808298f2d82910dce519ebf1db6fbd6f9f965d8e075d65b5025dc13a7d92f73e15a6bbbaa1134c494ac8de335110bb)

def sproutArity : Nat := 9

/-- Zebra uses the pinned `groth16` 0.2.0 stream reader. Its six fixed
uncompressed points admit canonical infinity, while its IC terms do not.
`decodeKey` uses that point policy and additionally consumes exactly this
fixed standalone input instead of leaving a stream suffix. The proof reader
below uses checked compressed points and forbids infinity at A, B and C. -/
structure SelectedSproutKey where
  cache : PreparedKey
  decoded : decodeKey (sproutArity + 1) sproutKeyBytes = .ok cache.key

abbrev SelectedSproutKey.key (selected : SelectedSproutKey) : VerifyingKey := selected.cache.key

/-- The selected key's verification cache is built only from the decoder's
matching immutable bytes. -/
def SelectedSproutKey.fromDecoded (decoded : Except DecodeError VerifyingKey)
    (bound : decodeKey (sproutArity + 1) sproutKeyBytes = decoded) :
    Except DecodeError SelectedSproutKey :=
  match decoded with
  | .error e => .error e
  | .ok key => .ok ⟨prepare key, bound⟩

/-- Initialization checks the fixed bytes; an error is a setup failure, not
a transaction verdict. The prepared lines belong to the decoded key. -/
def selectedSproutKey : Except DecodeError SelectedSproutKey :=
  SelectedSproutKey.fromDecoded (decodeKey (sproutArity + 1) sproutKeyBytes) rfl

private theorem selectSproutDecoded_ok {decoded vk}
    (bound : decodeKey (sproutArity + 1) sproutKeyBytes = decoded)
    (valid : decoded = .ok vk) :
    SelectedSproutKey.fromDecoded decoded bound = .ok ⟨prepare vk, bound.trans valid⟩ := by
  cases valid
  rfl

/-- Specialize the parameterized decoder equation without computing the
fixed proving-system artifact in the kernel. -/
theorem selectedSproutKey_complete {vk}
    (decoded : decodeKey (sproutArity + 1) sproutKeyBytes = .ok vk) :
    selectedSproutKey = .ok ⟨prepare vk, decoded⟩ :=
  selectSproutDecoded_ok rfl decoded

@[simp] theorem sproutKeyBytes_size : sproutKeyBytes.size = keySize (sproutArity + 1) := by
  simp [sproutKeyBytes, size_bytesOfVector, keySize, sproutArity]

theorem SelectedSproutKey.valid (selected : SelectedSproutKey) : selected.key.Valid :=
  (decodeKey_iff.mp selected.decoded).1

theorem SelectedSproutKey.arity (selected : SelectedSproutKey) :
    selected.key.ic.length = sproutArity + 1 :=
  (decodeKey_iff.mp selected.decoded).2.1

theorem SelectedSproutKey.exactBytes (selected : SelectedSproutKey) :
    selected.key.encode = sproutKeyBytes :=
  (decodeKey_iff.mp selected.decoded).2.2

theorem SelectedSproutKey.fullConsumption (selected : SelectedSproutKey) :
    decodeKeyPrefix (sproutArity + 1) sproutKeyBytes = .ok (selected.key, sproutKeyBytes.size) :=
  decodeKeyPrefix_iff.mpr ⟨selected.valid, selected.arity, sproutKeyBytes_size,
    .empty, by rw [ByteArray.append_empty, selected.exactBytes]⟩

theorem SelectedSproutKey.cache_eq (selected : SelectedSproutKey) :
    selected.cache = prepare selected.key := by
  rcases selected with ⟨⟨key, b, g, d, rfl, rfl, rfl⟩, _⟩
  rfl

theorem SelectedSproutKey.unique (x y : SelectedSproutKey) : x = y := by
  have sameKey : x.key = y.key := Except.ok.inj (x.decoded.symm.trans y.decoded)
  have sameCache : x.cache = y.cache := x.cache_eq.trans ((congrArg prepare sameKey).trans y.cache_eq.symm)
  cases x; cases y; cases sameCache; rfl

/-- The independently specified equation and exact codec at the selected
key. The scalar vector is supplied by the source-specific JoinSplit layer. -/
def SproutProofEquation (key : SelectedSproutKey) (inputs : List Fr) (original : ByteArray) : Prop :=
  ∃ proof : Proof, decodeProof original = .ok proof ∧ proof.Valid ∧ proof.encode = original ∧
    Groth16Equation key.key inputs proof

/-- Reuse the prepared verifier. Its refinement is the same mathematical
pairing equality as the uncached verifier, not a native verdict. -/
def checkSproutProof (key : SelectedSproutKey) (inputs : List Fr) (original : ByteArray) :
    Except CheckError Unit :=
  match decodeProof original with
  | .error e => .error (.proof e)
  | .ok proof => if key.cache.verify inputs proof then .ok () else .error .equation

theorem checkSproutProof_iff {key : SelectedSproutKey} {inputs original} :
    checkSproutProof key inputs original = .ok () ↔ SproutProofEquation key inputs original := by
  cases decoded : decodeProof original with
  | error e => simp [checkSproutProof, SproutProofEquation, decoded]
  | ok proof =>
    have checked : checkSproutProof key inputs original = .ok () ↔
        key.cache.verify inputs proof = true := by simp [checkSproutProof, decoded]
    obtain ⟨valid, exactBytes⟩ := decodeProof_iff.mp decoded
    rw [checked, key.cache.verify_iff key.valid valid]
    simp [SproutProofEquation, decoded, valid, exactBytes]

theorem SproutProofEquation.arity {key : SelectedSproutKey} {inputs original}
    (equation : SproutProofEquation key inputs original) : inputs.length = sproutArity := by
  obtain ⟨_, _, _, _, count, _⟩ := equation
  exact Nat.add_right_cancel (count.symm.trans key.arity)

end Zcash.Primitives.Groth16
