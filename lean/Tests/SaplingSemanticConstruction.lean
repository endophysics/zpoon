module

import Tests.SaplingSemanticFixtures
import Zcash.Pools.Sapling.Circuit.WitnessBuild
public import Zcash.Pools.Sapling.Statement.Spec
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Tests.SaplingSemanticFixtures
meta import Zcash.Pools.Sapling.Circuit.WitnessBuild
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Pools.Sapling
open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Statement.Jubjub
open Zcash.Pools.Sapling.Circuit Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Encoding.Fields (appendLE littleEndianValue)
open Tests.SaplingSemanticFixtures
open Zcash.Pools.Sapling.Circuit.WitnessConstruction (check_output_sound_gate check_spend_sound_gate)

-- Compare all the represented fields and exact raw words, not incidental aux bytes.
deriving instance DecidableEq for MerklePath, SpendWitness, OutputWitness

private def require (description : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError description)

private def unwrap [Repr ε] (label : String) (r : Except ε α) : IO α :=
  IO.ofExcept (r.mapError fun e => s!"{label}: {reprStr e}")

private def load (dir : System.FilePath) (k : SaplingCircuitKind) (name : String) : IO (Artifact.Validated k) := do
  unwrap name (Artifact.validate k (← IO.FS.readBinFile (dir / (name ++ ".r1cs"))))

private def rejected (label : String) (system : R1CS.System) (a : Assignment) : IO.Error :=
  let detail := match system.rows.findIdx? (fun row => !decide (row.Holds a.get)) with
    | some row => s!"first failing row {row}"
    | none => "primary or auxiliary shape does not match"
  IO.userError s!"{label}: selected row checker rejected the assignment ({detail})"

private def runningWords (a : Assignment) : WitnessFill.Currents :=
  spendLayout.merkle.map (·.readCurrent a.get)

-- Freeze the public queue independently of `kind.primary` (including the
-- Bellman one and both ordered nullifier limbs).
private def outputPrimary (i : OutputInputs) : Array Fr :=
  #[1, toField i.cv.u, toField i.cv.v, toField i.ephemeralKey.u, toField i.ephemeralKey.v, toField i.cmu]

private def spendPrimary (i : SpendInputs) : Array Fr :=
  #[1, toField i.rk.u, toField i.rk.v, toField i.cv.u, toField i.cv.v, toField i.anchor,
    toField (baseOfNat (i.nullifier.toNat % 2^254)),
    toField (baseOfNat (i.nullifier.toNat / 2^254))]

private theorem outputSelected {m : Artifact.Validated .output} {i : OutputInputs} {w : OutputWitness}
    {a : Assignment} (built : WitnessConstruction.output m i w = .ok a) :
    WitnessConstruction.check m = true := by
  cases checked : WitnessConstruction.check m with
  | true => rfl
  | false =>
    have refusal : WitnessConstruction.output m i w = .error .system := by
      simp only [WitnessConstruction.output, checked, Bool.not_false, ↓reduceIte]
      rfl
    rw [refusal] at built
    cases built

private theorem spendSelected {m : Artifact.Validated .spend} {i : SpendInputs} {w : SpendWitness}
    {currents : WitnessFill.Currents} {a : Assignment}
    (built : WitnessConstruction.spend m i w currents = .ok a) :
    WitnessConstruction.check m = true := by
  cases checked : WitnessConstruction.check m with
  | true => rfl
  | false =>
    have refusal : WitnessConstruction.spend m i w currents = .error .system := by
      simp only [WitnessConstruction.spend, checked, Bool.not_false, ↓reduceIte]
      rfl
    rw [refusal] at built
    cases built

/-- The consumer reuses semantic soundness on the exact returned assignment,
    without a second structural scan. A successful construction is recorded
    as evidence for this case only, not for the entire semantic domain. -/
private def output (m : Artifact.Validated .output)
    (label : String) (i : OutputInputs) (w : OutputWitness) :
    IO { a : Assignment // WitnessConstruction.output m i w = .ok a ∧
      a.publicInputs = SaplingCircuitKind.output.primary i ∧ outputWitness a.get = w ∧
      Satisfied m.system a ∧ OutputMeaning group Concrete.primitives i w } :=
  match built : WitnessConstruction.output m i w with
  | .error e => throw (IO.userError s!"{label}: {reprStr e}")
  | .ok a => do
    require (label ++ ": independent Output public order") (a.primary == outputPrimary i)
    if rows : m.checkInput i a = true then
      if input : projectedOutput a.get = i then
        if witness : outputWitness a.get = w then
          let ⟨primary, sat⟩ := (m.checkInput_eq_true i a).mp rows
          let meaning := (output_sound (check_output_sound_gate (outputSelected built)) sat).2
          return ⟨a, rfl, primary, witness, sat, input ▸ witness ▸ meaning⟩
        else throw (IO.userError (label ++ ": Output witness role/readback mismatch"))
      else throw (IO.userError (label ++ ": Output public projection mismatch"))
    else throw (rejected label m.system a)

private def spend (m : Artifact.Validated .spend)
    (label : String) (i : SpendInputs) (w : SpendWitness) (currents : WitnessFill.Currents) :
    IO { a : Assignment // WitnessConstruction.spend m i w currents = .ok a ∧
      a.publicInputs = SaplingCircuitKind.spend.primary i ∧ spendWitness a.get = w ∧
      runningWords a = currents ∧ Satisfied m.system a ∧ SpendMeaning group Concrete.primitives i w } :=
  match built : WitnessConstruction.spend m i w currents with
  | .error e => throw (IO.userError s!"{label}: {reprStr e}")
  | .ok a => do
    require (label ++ ": independent Spend public order") (a.primary == spendPrimary i)
    if rows : m.checkInput i a = true then
      if input : projectedSpend a.get = i then
        if witness : spendWitness a.get = w then
          if path : runningWords a = currents then
            let ⟨primary, sat⟩ := (m.checkInput_eq_true i a).mp rows
            let meaning := (spend_sound (check_spend_sound_gate (spendSelected built)) sat).2
            return ⟨a, rfl, primary, witness, path, sat, input ▸ witness ▸ meaning⟩
          else throw (IO.userError (label ++ ": running path representative mismatch"))
        else throw (IO.userError (label ++ ": Spend witness role/readback mismatch"))
      else throw (IO.userError (label ++ ": Spend public projection mismatch"))
    else throw (rejected label m.system a)

private def sdkReference {k : SaplingCircuitKind} (m : Artifact.Validated k)
    (dir : System.FilePath) (stem : String) : IO Assignment := do
  let a ← unwrap stem (m.readAssignment (← IO.FS.readBinFile (dir / (stem ++ ".assignment"))))
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / (stem ++ ".json"))))
  let words ← IO.ofExcept (doc.getObjVal? "explicitSdkNative" >>= Json.getArr?)
  let explicit ← words.mapM fun word => do
    let bytes ← IO.ofExcept (Zcash.Runtime.LegacyIdentity.decodeHex word)
    require (stem ++ ": native reference field width") (bytes.size == 32)
    return littleEndianValue bytes 0 32
  require (stem ++ ": captured SDK primary order") (a.primary.map (·.val) == #[1] ++ explicit)
  require (stem ++ ": all pinned SDK reference rows") (m.check a)
  return a

private def outputSDK (m : Artifact.Validated .output) (dir : System.FilePath) : IO Unit := do
  for label in ["output-nominal", "output-max-high", "output-zero"] do
    let sdk ← sdkReference m dir label
    let built ← output m label (projectedOutput sdk.get) (outputWitness sdk.get)
    require (label ++ ": source and SDK public vectors differ") (built.val.primary == sdk.primary)
    IO.println s!"{label}: exact SDK public/witness projections, both assignments satisfy all {m.system.rows.length} rows"

private def spendSDKNames : List String := ["spend-nominal", "spend-max-high", "spend-zero-waiver"]

private def spendSDK (m : Artifact.Validated .spend)
    (dir : System.FilePath) (mode : String) : IO Unit := do
  for label in spendSDKNames do
    if mode != "spend-sdk" && mode != label then continue
    let sdk ← sdkReference m dir label
    let built ← spend m label (projectedSpend sdk.get) (spendWitness sdk.get) (runningWords sdk)
    require (label ++ ": source and SDK public vectors differ") (built.val.primary == sdk.primary)
    IO.println s!"{label}: exact SDK public/witness/path projections, both assignments satisfy all {m.system.rows.length} rows"

private def badRows (system : R1CS.System) (a : Assignment) : Array Nat := Id.run do
  let mut bad := #[]
  let mut j := 0
  for row in system.rows do
    if !decide (row.Holds a.get) then bad := bad.push j
    j := j + 1
  return bad

-- The mutation helpers operate directly on the packed recorder format. The
-- altered bytes have to decode and pass variable bounds before testing the gate.
private def rowEnd (bytes : ByteArray) (start : Nat) : Nat :=
  let skipLC := fun i => i + 4 + 37 * littleEndianValue bytes i 4
  skipLC (skipLC (skipLC start))

private def rowStart (bytes : ByteArray) (row : Nat) : Nat := Id.run do
  let mut i := 21
  for _ in [:row] do
    i := rowEnd bytes i
  return i

private def changePublicRole (bytes : ByteArray) (row index : Nat) : ByteArray :=
  let start := rowStart bytes row + 5 -- A's first term: count, then namespace byte.
  bytes.set! start (UInt8.ofNat index) -- all four selected indices fit in the low byte.

private def set (a : Assignment) (index : Nat) (x : Fr) : Assignment :=
  {a with primary := a.primary.set! index x}

private def outputControls (m : Artifact.Validated .output) (i : OutputInputs) (w : OutputWitness)
    (a : Assignment) : IO Unit := do
  let p := a.primary
  require "Output public role control requires distinct points" (decide (i.cv ≠ i.ephemeralKey))
  let swapped := set (set (set (set a 1 p[3]!) 2 p[4]!) 3 p[1]!) 4 p[2]!
  require "pinned Output rows reject cv/epk order swap" (!m.check swapped)
  require "independent Output queue rejects cv/epk order swap" (swapped.primary != outputPrimary i)
  let remapped := changePublicRole (changePublicRole
    (changePublicRole (changePublicRole m.bytes 1263 3) 1264 4) 5578 1) 5579 2
  let wrong ← unwrap "wrong Output role matrix still decodes" (Artifact.validate .output remapped)
  let wrongRoles := {i with cv := i.ephemeralKey, ephemeralKey := i.cv}
  require "coupled Output role swap satisfies every wrong matrix row and wrong public interpretation"
    (wrong.checkInput wrongRoles swapped)
  require "builder rejects the coupled wrong Output roles at its structural gate"
    (match WitnessConstruction.output wrong wrongRoles w with | .error .system => true | _ => false)
  let changed := set a 5 (p[5]! + 1)
  require "changed Output cmu reaches only its intended exposure row" (badRows m.system changed == #[7826])
  require "one changed, missing, or duplicated at the primary boundary"
    (!m.check (set a 0 0) && !m.check {a with primary := p.extract 1 p.size} &&
      !m.check {a with primary := #[1] ++ p})
  IO.println "Output controls: cmu link; cv/epk order and coupled port swap; wrong, missing, and duplicate one"

private def matchesSpendTrace (f : SpendFixture) (a : Assignment) : Bool :=
  a.primary == spendPrimary f.input && decide (spendWitness a.get = f.witness) &&
    decide (runningWords a = f.currents) && a.get (.aux 76803) == toField f.root

private def semanticRootGuard (f : SpendFixture) : Bool :=
  f.witness.value == 0 || f.root == f.input.anchor

private def rootControls (m : Artifact.Validated .spend) (f : SpendFixture) (a : Assignment) : IO Unit := do
  let rootRow := 76893
  let reanchor := { f.input with anchor := baseOfNat (f.root.val + 1) }
  let x := toField reanchor.anchor
  let changed := {set a 5 x with aux := a.aux.set! 76805 x}
  let altered := {f with input := reanchor}
  require "the frozen Spend path model distinguishes exactly the root guard"
    (matchesSpendTrace f a && semanticRootGuard f &&
      matchesSpendTrace altered changed && !semanticRootGuard altered)
  require "reanchoring retained the exposed anchor link and reached only the nonzero root guard"
    (!m.checkInput reanchor changed && badRows m.system changed == #[rootRow])
  let start := rowStart m.bytes rootRow
  let suffix := m.bytes.extract (rowEnd m.bytes start) m.bytes.size
  let omitted := appendLE (m.bytes.extract 0 17) 4 (m.system.rows.length - 1) ++
    m.bytes.extract 21 start ++ suffix
  let weakened := m.bytes.extract 0 start ++ ByteArray.mk (Array.replicate 12 0) ++ suffix
  for (label, bytes) in [("omitted root row", omitted), ("same-size vacuous root row", weakened)] do
    let wrong ← unwrap label (Artifact.validate .spend bytes)
    require (label ++ ": all altered rows pass, including the anchor presentation") (wrong.checkInput reanchor changed)
    -- An unconditional path waiver paired with this matrix would agree on
    -- the altered assignment. The frozen semantic guard and the selected
    -- matrix must still reject it independently.
    require (label ++ ": pinned structural gate must reject")
      (match WitnessConstruction.spend wrong reanchor f.witness f.currents with
      | .error .system => true
      | _ => false)
  let p := a.primary
  require "Spend nullifier limbs are distinct" (p[6]! != p[7]!)
  require "pinned Spend rows reject swapping low-254 and high-two nullifier limbs"
    (!m.check (set (set a 6 p[7]!) 7 p[6]!))
  let some highPack := m.system.rows[98776]? | throw (IO.userError "missing high nullifier packing row")
  require "pinned high nullifier packing row distinguishes the two-bit boundary 3 from 4"
    (decide (highPack.Holds a.get) && !decide (highPack.Holds (set a 7 4).get))
  IO.println "Spend controls: root guard/deletion/coupled waiver, nullifier split/order and high limb bound"

private def outputCases (m : Artifact.Validated .output) : IO Unit := do
  for (label, w) in [("output-heldout-max", maxOutput), ("output-heldout-zero", zeroOutput),
      ("output-heldout-torsion-endpoint", torsionOutput)] do
    let i := outputInput w
    require (label ++ ": base is non-small") (group.nonSmall w.diversifiedBase)
    if label == "output-heldout-max" then
      require "raw recipient cannot be a canonical Jubjub representation"
        (decide (jubjubQ ≤ w.transmissionKey.toNat % 2^255))
    if label == "output-heldout-zero" then
      require "zero Output has identity cv and epk"
        (decide (i.cv = group.identity ∧ i.ephemeralKey = group.identity))
    if label == "output-heldout-torsion-endpoint" then
      require "full-group multiplier keeps the order-two component at scalar r"
        (decide (i.ephemeralKey = orderTwo))
    let a ← output m label i w
    IO.println s!"{label}: independent public vector, exact witness readback, all {m.system.rows.length} rows"
    if label == "output-heldout-max" then outputControls m i w a.val
  -- In contrast to an order-two *endpoint*, order two is forbidden for
  -- the base. Keep the witness equations and change this one admission role.
  let w := {zeroOutput with diversifiedBase := orderTwo}
  let i := outputInput w
  require "order-two base fails semantic non-small admission" (!group.nonSmall w.diversifiedBase)
  let a ← unwrap "order-two base candidate" (WitnessConstruction.output m i w)
  require "order-two base reaches only the final cofactor inverse row"
    (decide (outputWitness a.get = w) && !m.checkInput i a && badRows m.system a == #[1284])
  IO.println "Output control: order-two base rejected solely at the cofactor inverse row"

private def spendCases (m : Artifact.Validated .spend) (mode : String) : IO Unit := do
  for (label, s) in [("spend-max", maxSpend), ("spend-mixed", mixedSpend),
      ("spend-zero", zeroSpend)] do
    if mode != "spend" && mode != label then continue
    let f := spendFixture s (label != "spend-zero")
    require (label ++ ": non-small base and authorization point")
      (group.nonSmall s.diversifiedBase && group.nonSmall s.authorizationKey)
    require (label ++ ": raw sibling includes a noncanonical representative")
      (f.witness.path.siblings.any fun x => decide (jubjubQ ≤ x.val))
    if label == "spend-max" then
      let some j := f.currents.toArray.findIdx? (fun x => decide (jubjubQ ≤ x.val)) |
        throw (IO.userError "no noncanonical running-node word in the held-out path")
      let current := f.currents.toArray[j]!
      let sibling := f.witness.path.siblings[j]!
      let normalized : MerkleBits := Fin.ofNat _ (current.val % jubjubQ)
      let hash := fun x => if s.path.position.toNat.testBit j then
        Concrete.primitives.merkleCRH (31 - j) sibling x
        else Concrete.primitives.merkleCRH (31 - j) x sibling
      require "normalizing a running-node word changes its actual path step"
        (decide (hash current ≠ hash normalized))
    if label == "spend-mixed" then
      require "a zero randomizer preserves the original authorization key"
        (decide (f.input.rk = f.witness.authorizationKey))
    if label == "spend-zero" then
      require "zero-value Spend has a distinct private root and identity cv, rk and nk"
        (decide (f.root ≠ f.input.anchor ∧ f.input.cv = group.identity ∧
          f.input.rk = group.identity ∧ Concrete.nullifierKeyPoint f.witness.provingKey = group.identity))
    let hi := f.input.nullifier.toNat / 2^254
    if label == "spend-max" then require "both high nullifier bits exercised" (hi == 3)
    let a ← spend m label f.input f.witness f.currents
    require (label ++ ": private root matches the semantic path") (a.val.get (.aux 76803) == toField f.root)
    IO.println s!"{label}: all {m.system.rows.length} rows, exact witness/path/public roles, nf.hi2={hi}"
    if label == "spend-max" then rootControls m f a.val

/-- Build from held-out semantic inputs or reproduce the SDK cases on their
    common domain. The capture is supplied externally; no fixture fallback. -/
public def main (args : List String) : IO Unit := do
  let [dir, mode] := args |
    throw (IO.userError ("usage: SaplingSemanticConstruction.lean SDK_CAPTURE_DIRECTORY " ++
      "output|spend|output-sdk|spend-sdk|spend-max|spend-mixed|spend-zero|" ++
      String.intercalate "|" spendSDKNames))
  let dir : System.FilePath := ⟨dir⟩
  if mode == "output" || mode == "output-sdk" then
    let m ← load dir .output "output"
    if mode == "output" then outputCases m else outputSDK m dir
  else if (["spend", "spend-max", "spend-mixed", "spend-zero", "spend-sdk"] ++ spendSDKNames).contains mode then
    let m ← load dir .spend "spend"
    if mode == "spend-sdk" || spendSDKNames.contains mode then spendSDK m dir mode
    else spendCases m mode
  else throw (IO.userError ("unknown case group: " ++ mode))

#print axioms Tests.SaplingSemanticFixtures.outputDomain
#print axioms Tests.SaplingSemanticFixtures.spendDomain
#print axioms output
#print axioms spend
