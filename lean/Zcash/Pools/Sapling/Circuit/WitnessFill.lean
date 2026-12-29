module

public import Zcash.Pools.Sapling.Circuit.Artifact
public import Zcash.Pools.Sapling.Circuit.SpendPath
public import Zcash.Pools.Sapling.Circuit.Projection

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessFill

open R1CS Statement Statement.Jubjub

inductive Error where
  | wordSource (row : Nat)
  | nonAffine (row : Nat)
  | zeroCoefficient (row : Nat)
  | unfilled (aux : Nat)
  deriving Repr

/-- The extra preimage choices not recoverable from a Spend witness alone. They
    are in bottom-up order and specify the running node, not its sibling. -/
abbrev Currents := Vector MerkleBits 32

/-- A semantic path with a prescribed 255-bit representative at each layer.
    A zero value still specifies representations for a full path, but its
    computed root need not equal the public anchor. -/
def SpendDomain (i : SpendInputs) (w : SpendWitness) (currents : Currents) : Prop :=
  SpendMeaning group Concrete.primitives i w ∧
  ∃ root, PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings
    currents.toList root ∧ (w.value = 0 ∨ root = i.anchor)

abbrev OutputDomain (i : OutputInputs) (w : OutputWitness) : Prop :=
  OutputMeaning group Concrete.primitives i w

namespace Solver

structure State where
  primary : Array Fr
  aux : Array (Option Fr)

@[inline] def State.read (s : State) : Var → Option Fr
  | .primary i => s.primary[i]?
  | .aux i => s.aux[i]?.join

@[inline] def State.write (s : State) (i : Nat) (x : Fr) : State :=
  { s with aux := s.aux.setIfInBounds i (some x) }

/-- Partial evaluation of the linear combination, collecting the coefficient
    of the sole fresh wire. Ordered duplicates are retained in the input. -/
structure Linear where
  known : Fr := 0
  fresh : Option Nat := none
  coefficient : Fr := 0

def Linear.extend (s : State) (acc : Linear) (t : Term) : Option Linear :=
  if t.coeff = 0 then some acc else
  match s.read t.var with
  | some x => some { acc with known := acc.known + t.coeff * x }
  | none => match t.var with
    | .primary _ => none
    | .aux i => match acc.fresh with
      | none => some ⟨acc.known, some i, t.coeff⟩
      | some j => if i = j then some { acc with coefficient := acc.coefficient + t.coeff } else none

def linear (s : State) (lc : LC) : Option Linear :=
  lc.foldlM (Linear.extend s) {}

/-- Result-producing bit words seen in the literal rows. For an unpack the
    source has already been computed; for an addition lane the source is the
    signed Boolean linear combination after removing the MultiEq shift. -/
structure Word where
  source : LC
  bits : Array Nat

def setWord (s : State) (w : Word) (j : Nat) (buf : Array (Option Word)) :
    Array (Option Word) :=
  if (s.aux[j]?.join).isSome then buf else buf.setIfInBounds j (some w)

def consecutivePowers (lc : LC) : Option (Array Nat) := do
  let (bits, _) ← lc.foldlM (fun (acc, weight) t => do
    let .aux i := t.var | none
    if t.coeff != weight then none else some (acc.push i, weight * 2)) (#[], (1 : Fr))
  return bits

/-- Coefficients in a Blake lane are signed powers of two. Use the canonical
    integer representative only to identify sign and the shift; never use
    that representative as a bit decomposition of a circuit input. -/
def signedShift (t : Term) : Option (Nat × Bool × Var) :=
  let c := t.coeff.val
  let neg := jubjubQ / 2 < c
  let m := if neg then jubjubQ - c else c
  let shift := m.log2
  if m = 2^shift then some (shift, neg, t.var) else none

def addLanes (s : State) (buf : Array (Option Word)) (source : LC) (bits : Array Nat) :
    Array (Option Word) := Id.run do
  let some terms := source.mapM signedShift | return buf
  let mut present := Array.replicate bits.size false
  for (j, _, _) in terms do
    if j ≥ bits.size then return buf
    present := present.setIfInBounds j true
  let mut starts := #[]
  for j in [:bits.size] do
    if present[j]! && (j == 0 || !present[j-1]!) then starts := starts.push j
  if starts[0]? != some 0 then return buf
  starts := starts.push bits.size
  let mut out := buf
  for j in [:starts.size-1] do
    let first := starts[j]!
    let last := starts[j+1]!
    let width := last - first
    if width < 33 || width > 36 then return buf
    let laneBits := bits.extract first last
    let laneTerms := terms.filterMap fun (shift, neg, v) =>
      if first ≤ shift && shift < last then
        let c : Fr := (2 : Nat) ^ (shift - first)
        some ⟨v, if neg then -c else c⟩
      else none
    out := setWord s ⟨laneTerms, laneBits⟩ laneBits[0]! out
  return out

def register (s : State) (buf : Array (Option Word)) (row : Constraint) :
    Array (Option Word) :=
  if row.a.isEmpty && row.b.isEmpty && row.c.length == 256 then
    match row.c.reverse with
    | source :: revBits =>
      if source.coeff != -1 then buf else
      match consecutivePowers revBits.reverse with
      | none => buf
      | some bits => setWord s ⟨[⟨source.var, 1⟩], bits⟩ (bits.foldl min bits[0]!) buf
    | [] => buf
  else if row.a.length > 32 && row.b == [⟨.primary 0, 1⟩] &&
      row.c.length > 32 && row.c.length ≤ 254 then
    match consecutivePowers row.c with
    | none => buf
    | some bits => addLanes s buf row.a bits
  else buf

def prepare (row : Nat) (words : Array (Option Word)) (s : State) (t : Term) :
    Except Error State := do
  let .aux i := t.var | return s
  if (s.read t.var).isSome then return s
  let some word := words[i]?.join | return s
  let some ⟨x, none, _⟩ := linear s word.source | throw (.wordSource row)
  let mut s := s
  for j in [:word.bits.size] do
    let k := word.bits[j]!
    if (s.read (.aux k)).isNone then
      s := s.write k (if x.val.testBit j then 1 else 0)
  return s

def solve (row : Nat) (s : State) (r : Constraint) : Except Error State := do
  let some a := linear s r.a | throw (.nonAffine row)
  let some b := linear s r.b | throw (.nonAffine row)
  let some c := linear s r.c | throw (.nonAffine row)
  let some target := a.fresh <|> b.fresh <|> c.fresh | return s
  if [a.fresh, b.fresh, c.fresh].any (fun x => x.isSome && x != some target) then
    throw (.nonAffine row)
  if a.coefficient * b.coefficient != 0 then throw (.nonAffine row)
  let coeff := a.known * b.coefficient + a.coefficient * b.known - c.coefficient
  if coeff = 0 then throw (.zeroCoefficient row)
  return s.write target ((c.known - a.known * b.known) / coeff)

/-- Execute the layout directly. Rows with no fresh variables are not used as
    a test of success: the semantics of those equations are a separate proof
    obligation. The builder does not inspect any SDK assignment. -/
def run (rows : List Constraint) (seed : State) : Except Error (Array Fr) := do
  let words := rows.foldl (register seed) (Array.replicate seed.aux.size none)
  let (_, state) ← rows.foldlM (fun (j, s) r => do
    let s ← r.a.foldlM (prepare j words) s
    let s ← r.b.foldlM (prepare j words) s
    let s ← r.c.foldlM (prepare j words) s
    return (j+1, ← solve j s r)) (0, seed)
  let (_, aux) ← state.aux.foldlM (fun (j, acc) x => match x with
    | none => .error (.unfilled j)
    | some value => .ok (j+1, acc.push value)) (0, Array.emptyWithCapacity state.aux.size)
  return aux

end Solver

open Solver

def seedWord (s : State) (wires : Vector Var width) (n : Nat) : State := Id.run do
  let mut s := s
  for j in [:width] do
    match wires.toArray[j]? with
    | some (.aux k) => s := s.write k (if n.testBit j then 1 else 0)
    | _ => pure ()
  return s

def seedPoint (s : State) (wires : GadgetRows.XY) (p : Point) : State :=
  match wires.x, wires.y with
  | .aux i, .aux j => (s.write i (toField p.u)).write j (toField p.v)
  | _, _ => s

/-- Output has no extra inputs beyond the independent semantic witness. In
    particular no decoding or validation of the 256-bit recipient is needed. -/
def outputSeed (artifact : Artifact.Validated .output) (i : OutputInputs) (w : OutputWitness) :
    State :=
  let l := outputLayout
  let s : State := ⟨(SaplingCircuitKind.output.primary i).toArray,
    Array.replicate artifact.system.auxCount none⟩
  let s := seedWord s l.value w.value.toNat
  let s := seedWord s l.valueRandomness w.valueRandomness.val
  let s := seedWord s l.noteRandomness w.noteRandomness.val
  let s := seedWord s l.ephemeralSecret w.ephemeralSecret.val
  let s := seedPoint s l.diversifiedBase w.diversifiedBase
  seedWord s l.recipientWord w.transmissionKey.toNat

/-- Spend seeds authorization/base coordinates, opening words and the actual
    directed path preimages. It deliberately does not seed pk_d, cm, any hash
    internals or commitment intermediates. -/
def spendSeed (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (currents : Currents) : State := Id.run do
  let l := spendLayout
  let s : State := ⟨(SaplingCircuitKind.spend.primary i).toArray,
    Array.replicate artifact.system.auxCount none⟩
  let s := seedPoint s l.authorizationKey w.authorizationKey
  let s := seedPoint s l.diversifiedBase w.diversifiedBase
  let s := seedWord s l.value w.value.toNat
  let s := seedWord s l.valueRandomness w.valueRandomness.val
  let s := seedWord s l.noteRandomness w.noteRandomness.val
  let s := seedWord s l.randomizer w.randomizer.val
  let s := seedWord s l.provingKey w.provingKey.val
  let mut s := s.write 76805 (toField i.anchor)
  for j in [:32] do
    let p := 32613 + 1381 * j
    let current := currents.toArray[j]!.val
    let sibling := (w.path.siblings[j]?.getD 0).val
    let right := w.path.position.toNat.testBit j
    s := (s.write p (if right then 1 else 0)).write (p+1) (sibling : Fr)
    s := seedWord s (auxSpan (p+4) 255) (if right then sibling else current)
    s := seedWord s (auxSpan (p+259) 255) (if right then current else sibling)
  return s

def output (artifact : Artifact.Validated .output) (i : OutputInputs) (w : OutputWitness) :
    Except Error Assignment :=
  (run artifact.system.rows (outputSeed artifact i w)).map (Assignment.forInput .output i)

def spend (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (currents : Currents) : Except Error Assignment :=
  (run artifact.system.rows (spendSeed artifact i w currents)).map (Assignment.forInput .spend i)

end Zcash.Pools.Sapling.Circuit.WitnessFill
