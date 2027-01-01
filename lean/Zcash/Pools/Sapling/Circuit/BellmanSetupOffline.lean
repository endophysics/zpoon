module

public import Zcash.Pools.SetupInputFiles
public import Zcash.Pools.Sapling.Circuit.BellmanSetupBasis
import Lean.Data.Json
import Zcash.Primitives.EthLib.Base.Hex

public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

open EthLib.Cryptography.Bls (G1 G2)
open BellmanSetupPairing (Evaluator)
open Lean (Json)

/-- Internal CLI metadata, not a way to select an implementation. -/
private inductive Mode where
  | leanReference
  | saplingFfi
  | sproutFfi

private def Mode.label : Mode → String
  | .leanReference => "lean-reference"
  | .saplingFfi | .sproutFfi => "ffi-accelerated"

private def Mode.contracts : Mode → Array String
  | .leanReference => #[]
  | .saplingFfi => #["sapling-packed-pairing-equals-lean"]
  | .sproutFfi => #["sprout-projective-pairing-equals-lean", "sprout-field-arithmetic-equals-lean",
      "sprout-subgroup-tests-equal-lean", "sprout-point-encoding-equals-lean",
      "sprout-sha256-equals-lean", "sprout-blake2b512-equals-lean"]

private def Mode.description (mode : Mode) : String :=
  let ffi := mode.contracts
  if ffi.isEmpty then s!"{mode.label}: compiled observation using Lean pairing; no setup FFI substitution."
  else s!"{mode.label}: compiled observation assuming {String.intercalate ", " ffi.toList}."

private def header (mode : Mode) (check : String) : List (String × Json) :=
  [("schema", .str "zpoon-offline-setup-observation-v1"), ("check", .str check),
   ("mode", .str mode.label), ("evidence", .str "compiled-execution-observation"),
   ("ffi_contracts", .arr (mode.contracts.map Json.str))]

/-- SHA-256 identities pinned and checked by the selected setup verifier.
The report does not reread any input or turn a digest into a proof. -/
private structure InputDigests where
  matrix : ByteArray
  parameters : ByteArray
  phase1Radix : ByteArray
  phase1RadixOne : ByteArray

private def observeAssociation (mode : Mode) (role : String) (files : SetupInputFiles)
    (digests : InputDigests) (radixExponent : Nat) : IO Unit := do
  let describe (path : System.FilePath) (hash : ByteArray) (fields : List (String × Json) := []) :=
    Json.mkObj ([("path", .str path.toString),
      ("sha256", .str ((EthLib.Base.hexString hash.toList).drop 2).toString)] ++ fields)
  IO.println <| Json.compress <| Json.mkObj <| header mode "selected-association" ++
    [("role", .str role), ("outcome", .str "passed"), ("inputs", Json.mkObj [
      ("matrix", describe files.matrix digests.matrix),
      ("parameters", describe files.parameters digests.parameters),
      ("phase1_radix", describe files.phase1Radix digests.phase1Radix [("exponent", Lean.toJson radixExponent)]),
      ("phase1_radix_one", describe files.phase1RadixOne digests.phase1RadixOne [("exponent", Lean.toJson (1 : Nat))])])]

/-- Bounded controls: two finite equations, including a repeated equality
for the accelerated Sprout cache path, and both kinds of infinity comparison. -/
def pairingControls (eval : Evaluator) : IO Unit := do
  let p := G1.generator
  let q := G2.generator
  let p2 := p.mulNat 2
  let q2 := G1.mulNat q 2
  unless eval.run p2 q p q2 && eval.run p2 q p q2 && !eval.run p2 q p q &&
      eval.run G1.zero q p (G1.zero : G2) && !eval.run G1.zero q p q do
    throw (IO.userError "setup pairing controls: finite or infinity equation returned the wrong verdict")

/-- Run the real basis checker at n=2 and τ=3, with Lagrange values 2,-1,
vanishing evaluation 8 and α=β=1. The negative control replaces only αL₀
by a different finite subgroup point, preserving all shapes and every other input. -/
def basisControls (eval : Evaluator) : IO Unit := do
  let p := G1.generator
  let q := G2.generator
  let l1 := #[p.mulNat 2, p.neg]
  let l2 := #[G1.mulNat q 2, G1.neg q]
  let sys : R1CS.System := ⟨2, 0, []⟩
  let good : BellmanSetupBasis.Points := ⟨p, p, q, G1.mulNat q 3, l1, l2, l1, l1, #[p.mulNat 8]⟩
  unless BellmanSetupBasis.check good sys eval do
    throw (IO.userError "setup basis control: coherent radix-two points refused")
  let bad := { good with alpha1 := #[p, p.neg] }
  if BellmanSetupBasis.check bad sys eval then
    throw (IO.userError "setup basis control: changed finite alpha1[0] accepted")

/-- The generic checker does not choose or report an execution mode. -/
private inductive Job (Role : Type) where
  | controls
  | association (role : Role) (files : SetupInputFiles)

private def checkJob {Role Error : Type} {Cert : Role → Type} [Repr Error] (eval : Evaluator)
    (load : (role : Role) → SetupInputFiles → IO (Except Error (Cert role)))
    (subject : Role → String) (job : Job Role) : IO Unit := do
  pairingControls eval
  match job with
  | .controls => basisControls eval
  | .association role files =>
    if let .error err ← load role files then
      throw (IO.userError s!"{subject role} refused: {repr err}")

private def observeControls (mode : Mode) (pool : String) (abiSample : Option ByteArray) : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj <| header mode "bounded-controls" ++
    [("pool", .str pool), ("outcome", .str "passed"),
     ("pairing", .str "BLS12-381 generators, doubles and identities; finite and infinity true/false"),
     ("basis", Json.mkObj [("primary_including_constant", Lean.toJson (2 : Nat)),
       ("aux", Lean.toJson (0 : Nat)), ("synthesis_rows", Lean.toJson (0 : Nat)),
       ("radix", Lean.toJson (2 : Nat)), ("tau", Lean.toJson (3 : Nat)),
       ("alpha", Lean.toJson (1 : Nat)), ("beta", Lean.toJson (1 : Nat)),
       ("negative", .str "alpha1[0]: 2*G1 -> G1")]),
     ("abi_sample_hex", match abiSample with
       | some sample => .str ((EthLib.Base.hexString sample.toList).drop 2).toString
       | none => .null)]

end Zcash.Pools.Sapling.Circuit.BellmanSetupOffline
