module

import Zcash.Validation.Historical.SaplingGroth16.LocalV4
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Primitives.Sha256.Exec
meta import Zcash.Validation.Historical.SaplingGroth16.LocalV4
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Primitives.Sha256.Exec

namespace Tests.SaplingLocalV4

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical Zcash.Network.Historical
open Zcash.Runtime.Historical Zcash.Runtime.LegacyIdentity
open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingGroth16

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def signature (nonce scalar : Nat) : ByteArray :=
  Hash32.toWireBytes (BitVec.ofNat 256 nonce) ++ Hash32.toWireBytes (BitVec.ofNat 256 scalar)

private def policyCases : IO Unit := do
  let digest : Blake2b256.Digest := ⟨ByteArray.mk
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], by decide⟩
  let group := Coordinates.group
  let auth := (SaplingV4.verifyPoint · group.spendBase group.spendBase digest)
  let bind := (SaplingV4.verifyPoint · group.randomnessBase group.randomnessBase digest)
  -- Known test signing keys of scalar one. Independent hashlib BLAKE2b-512
  -- scalars are LE(H*(original R || generator encoding || 00..1f)) mod r.
  -- The identity and the order-two point both vanish after cofactoring.
  let canonicalS := 0x0d64df45ac76fda9074858c0c77cdfdc42b552290b1ba92911acfc816647858a
  let legacyS := 0x05b89073554fd8ad8a9004478e985cd65f4200ec7f4dfc2d668c537e9327a2a5
  let legacyAuth := signature (2^255 + 1) legacyS
  let legacyBinding := signature (2^255 + jubjubQ - 1)
    0x01bbd96d9a5da62a9bdbf9397e503e3bd4ad7911acc72b5d73196696705c05b1
  require (auth .legacy legacyAuth && !auth .canonical legacyAuth) "SpendAuth: legacy-only identity encoding"
  require (bind .legacy legacyBinding && !bind .canonical legacyBinding) "Binding: legacy-only cofactored order-two encoding"
  require (auth .canonical (signature 1 canonicalS) && auth .legacy (signature 1 canonicalS))
    "canonical SpendAuth must remain valid in both policies"
  require (!auth .legacy (signature 1 legacyS)) "legacy challenge must hash the original nonce encoding"
  require (!auth .canonical (signature 1 (canonicalS + jubjubR))) "signature scalar must not be reduced at admission"
  require (!SaplingV4.verifyPoint .legacy group.randomnessBase group.spendBase digest legacyAuth)
    "SpendAuth must not verify in the Binding role"
  IO.println "both ZIP 216 nonce aliases, original challenge, canonical overlap, role and scalar bound passed"

private def inventoryError : InventoryError Groth16.CheckError → String
  | .signature (.invalid _ spend) => s!"signature: Spend index {spend} (none = Binding)"
  | .signature (.fields _ e) => s!"fields: {reprStr e}"
  | .signature _ => "signature association"
  | .shape kind index => s!"proof shape: {reprStr kind} {index}"
  | .proof kind index e => s!"proof: {reprStr kind} {index} {reprStr e}"

/-- Use original parsed blocks and the pinned profile's deployment rules.
Only the byte/era selection is exercised here, not a whole history replay. -/
private def selected (profile : Profile) (path : String) (height ordinal : Nat) :
    IO (Prepared × SaplingV4.Occurrence) := do
  let raw ← IO.FS.readBinFile path
  let projection ← IO.ofExcept <| (MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash
    ⟨raw, 0, raw.size⟩).mapError fun _ => "original block projection"
  let block := projection.block
  let before := { genesisState profile block 0 with height := height - 1, tip := block.parentHash }
  let some era := eraAt profile.consensus height | throw (IO.userError "deployment era unavailable")
  let job := semanticBaseJob before block .sapling ordinal 0 [] ByteArray.empty ByteArray.empty [] none
  let prepared : Prepared := {
    block, before, era, candidateUtxos := ∅, candidateSproutNullifiers := ∅, candidateSaplingNullifiers := ∅,
    scriptContexts := [], feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0,
    transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [job] }
  let some source := SaplingV4.select prepared projection job | throw (IO.userError "V4 occurrence not selected")
  return (prepared, source)

private def reparse (source : SaplingV4.Occurrence) (raw : ByteArray) : IO SaplingV4.Occurrence := do
  let tx ← IO.ofExcept <| (Zcash.Transaction.V4.decodeExact
    ⟨raw, source.transaction.span.start, source.transaction.span.stop⟩).mapError fun _ => "V4 reparse"
  let some signature := tx.bindingSig | throw (IO.userError "missing Binding signature")
  return { source with transaction := tx, bindingSig := signature }

private def legacyBlock (keys : Keys) (profile : Profile) (path : String) : IO Unit := do
  let (prepared, source) ← selected profile path 107 0
  require (decide (source.policy = .legacy) && decide (source.era = .canopy)) "pre-NU5 V4 deployment"
  let boundary := { prepared with before := { prepared.before with height := 107 } }
  require (decide (SaplingV4.signaturePolicyAt boundary = .canonical)) "ZIP 216 must start at NU5 activation"
  let checked ← IO.ofExcept <| (checkOriginalV4 keys source).mapError inventoryError
  require (checked.plan.spends.isEmpty && checked.plan.outputs.length == 1) "legacy output-only bundle"
  let raw := source.transaction.bytes
  let i := source.bindingSig.start + 32
  let changed ← reparse source (raw.set! i (raw[i]! ^^^ 1))
  match checkOriginalV4 keys changed with
  | .error (.signature (.invalid _ none)) => pure ()
  | _ => throw (IO.userError "output-only bundle did not fail at Binding after changing its original signature")
  IO.println "h107: accepted pre-NU5 V4 Output and Binding; changed Binding refused"

private def canonicalBlock (keys : Keys) (profile : Profile) (path : String) : IO Unit := do
  let (_, source) ← selected profile path 431 1
  require (decide (source.policy = .canonical) && decide (source.era = .nu6_3)) "post-NU5 V4 deployment"
  let checked ← IO.ofExcept <| (checkOriginalV4 keys source).mapError inventoryError
  require (encodeHex checked.plan.message.val == "3e3cffae772253735fd99ce3d1e771a5ed383e0fafa53e36d32ebb6ba52f9561")
    "h431 ZIP 243 differs from the pinned SDK observation"
  let [_, second] := source.transaction.spends | throw (IO.userError "expected two original V4 Spends")
  let anchors := checked.plan.spends.map fun i => encodeHex (Hash32.toWireBytes (BitVec.ofNat 256 i.anchor.val))
  require (anchors == ["af1bc921f2ae090f7f094005a59a6380757b942843d198c90a91504ecc8a4718",
     "c0de0e078d81e21eb4685155f2f3244ed06f92fd9314d3920c8611202e4fc919"])
    "expected distinct original h431 anchors in SDK order"
  require (checked.plan.outputs.length == 2) "expected two original V4 Outputs"
  match checkOriginalV4 keys { source with era := .nu5 } with
  | .error (.signature (.invalid _ (some 0))) => pure ()
  | _ => throw (IO.userError "incorrect ZIP 243 branch did not fail at the first SpendAuth")
  -- Reparse with only the second anchor changed. This is a supplied-input
  -- control, not a signed block; check the fields, then the original
  -- second proof at its changed public input.
  let raw := source.transaction.bytes
  let i := second.span.start + 32
  let changed ← reparse source (raw.set! i (raw[i]! ^^^ 1))
  let fieldResult ← IO.ofExcept <| (buildV4Fields changed).mapError reprStr
  let [a, b] := fieldResult.val.spends | throw (IO.userError "expected two original V4 input rows")
  let [firstChanged, secondChanged] := changed.transaction.spends | throw (IO.userError "anchor mutation lost shape")
  require (a.anchor != b.anchor && decodeBase firstChanged.anchor == some a.anchor &&
    decodeBase secondChanged.anchor == some b.anchor) "V4 incorrectly used a common anchor or reversed the Spend order"
  match checkRows keys.verify changed.transaction.bytes .spend 0 [a,b]
      [firstChanged.proofSpan,secondChanged.proofSpan] with
  | .error (.proof .spend 1 .equation) => pure ()
  | _ => throw (IO.userError "original ordered Spends did not accept the first and refuse the changed second anchor")
  IO.println "h431: accepted original two Spends and two Outputs; wrong branch and distinct-anchor controls refused"

public def main (args : List String) : IO Unit := do
  let [genesis, h107, h431] := args | throw (IO.userError "expected initialize.jsonl h107.raw h431.raw")
  let (profile, _, _) ← IO.ofExcept <| (Protocol.decodeGenesisLine
    (← IO.FS.readFile genesis).trimAscii.toString).mapError fun | .malformed reason => reason
  let spend ← IO.ofExcept <| (Groth16.selectedKey .spend).mapError reprStr
  let output ← IO.ofExcept <| (Groth16.selectedKey .output).mapError reprStr
  let keys : Keys := ⟨spend, output⟩
  policyCases
  legacyBlock keys profile h107
  canonicalBlock keys profile h431

end Tests.SaplingLocalV4

public def main := Tests.SaplingLocalV4.main
