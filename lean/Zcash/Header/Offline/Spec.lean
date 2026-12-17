module

public import Std
public import Zcash.Types
public import Zcash.Header.Compact
public import Zcash.Network.Offline
public import Zcash.Upgrades.Offline
public import Zcash.Accounting.Offline

@[expose] public section

namespace Zcash.Header.Offline
open Zcash.Types Zcash.Network.Offline Zcash.Upgrades.Offline Zcash.Accounting.Offline


/-- A byte is represented mathematically; `Bytes` enforces the wire range. -/
abbrev Byte := Nat

def pow256 (exponent : Nat) : Nat := 256 ^ exponent

def twoPow (exponent : Nat) : Nat := 2 ^ exponent

def u32Bound : Nat := twoPow 32

def u256Bound : Nat := twoPow 256


/-- Exact-length byte strings used by the header projection boundary. -/
def Bytes (width : Nat) (value : List Byte) : Prop :=
  value.length = width ∧ value.all (fun byte => byte < 256) = true

/-- Little-endian unsigned serialization without a host serializer. -/
def littleEndian (width value : Nat) : List Byte :=
  (List.range width).map (fun index => value / pow256 index % 256)

/-- Zcash CompactSize encoding, used by the 1344-byte Equihash solution. -/
def compactSize (value : Nat) : List Byte :=
  if value < 253 then [value]
  else if value ≤ 0xffff then 253 :: littleEndian 2 value
  else if value ≤ 0xffffffff then 254 :: littleEndian 4 value
  else 255 :: littleEndian 8 value

/-- The exact fields in a non-Regtest Zcash v4 header. -/
structure Header where
  version : Nat
  previousHash : List Byte
  merkleRoot : List Byte
  commitment : List Byte
  time : Nat
  bits : Nat
  nonce : List Byte
  solution : List Byte
deriving Repr, DecidableEq

/-- The Equihash(200,9) input is the header prefix before the nonce. -/
def equihashInput (header : Header) : List Byte :=
  littleEndian 4 header.version ++
    header.previousHash ++ header.merkleRoot ++ header.commitment ++
      littleEndian 4 header.time ++ littleEndian 4 header.bits

/-- The exact full header bytes hashed by the Zcash proof-of-work hash. -/
def serializedHeader (header : Header) : List Byte :=
  equihashInput header ++ header.nonce ++ compactSize header.solution.length ++ header.solution

/-- Syntax and fixed network parameters for a non-Regtest Equihash(200,9) header. -/
def HeaderShape (header : Header) : Prop :=
  4 ≤ header.version ∧ header.version < twoPow 31 ∧
    Bytes 32 header.previousHash ∧ Bytes 32 header.merkleRoot ∧
      Bytes 32 header.commitment ∧ header.time < u32Bound ∧ header.bits < u32Bound ∧
        Bytes 32 header.nonce ∧ Bytes equihashSolutionBytes header.solution

instance (header : Header) : Decidable (HeaderShape header) := by
  unfold HeaderShape Bytes
  infer_instance


/-- Zebra's 24-bit signed-mantissa compact target components. -/
def compactMantissaMask : Nat := twoPow 23 - 1

def compactExponent (bits : Nat) : Nat := bits / twoPow 24

def compactMantissa (bits : Nat) : Nat := bits % twoPow 23

def compactNegative (bits : Nat) : Bool := decide ((bits / twoPow 23) % 2 = 1)

def compactMagnitude (bits : Nat) : Nat :=
  let exponent := compactExponent bits
  let mantissa := compactMantissa bits
  if exponent ≤ 3 then mantissa / pow256 (3 - exponent)
  else mantissa * pow256 (exponent - 3)

/-- `CompactDifficulty::to_expanded`, including sign, zero, underflow, and U256 overflow rules. -/
def decodeCompact (bits : Nat) : Option Nat :=
  if bits < u32Bound then
    if compactNegative bits then none
    else
      let exponent := compactExponent bits
      let mantissa := compactMantissa bits
      if exponent < 33 ∨ (exponent = 33 ∧ mantissa ≤ 0xffff) ∨
          (exponent = 34 ∧ mantissa ≤ 0xff) then
        let target := compactMagnitude bits
        if target = 0 then none else some target
      else none
  else none

/-- A fuelled bit length covers every nonzero 256-bit target. `to_compact` uses
`floor(bits / 8) + 1`, deliberately adding a byte at an exact byte boundary. -/
def bitLengthAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, value => if value = 0 then 0 else bitLengthAux fuel (value / 2) + 1

def byteSize (value : Nat) : Nat := bitLengthAux 257 value / 8 + 1

/-- `ExpandedDifficulty::to_compact` as a total, rejection-reporting conversion. -/
def encodeCompact (target : Nat) : Option Nat :=
  if target = 0 ∨ u256Bound ≤ target then none
  else
    let size := byteSize target
    let mantissa :=
      if target ≤ compactMantissaMask then target * pow256 (3 - size)
      else target / pow256 (size - 3)
    if mantissa = 0 ∨ compactMantissaMask < mantissa then none
    else some (mantissa + size * twoPow 24)

/-- A compact encoding is canonical precisely when decoding and re-encoding preserves its bits. -/
def CanonicalCompact (bits : Nat) : Prop :=
  match decodeCompact bits with
  | none => False
  | some target => encodeCompact target = some bits

instance (bits : Nat) : Decidable (CanonicalCompact bits) := by
  unfold CanonicalCompact
  split <;> infer_instance

def targetLimit : Nat := compactMagnitude targetLimitBits

def ValidTargetBits (bits : Nat) : Prop :=
  match decodeCompact bits with
  | none => False
  | some target => target ≤ targetLimit

instance (bits : Nat) : Decidable (ValidTargetBits bits) := by
  unfold ValidTargetBits
  split <;> infer_instance

/-- Definition of chain work; Zebra rejects values that do not fit its u128 representation. -/
def targetWork (bits : Nat) : Option Nat :=
  match decodeCompact bits with
  | none => none
  | some target =>
      let work := u256Bound / (target + 1)
      if work < twoPow 128 then some work else none

/-- A parent header record contains exactly the values required by difficulty, linkage, and NSM. -/
structure ParentHeader where
  height : Nat
  time : Nat
  bits : Nat
  hash : List Byte
  previousHash : List Byte
  nsmValueBalance : Nat
deriving Repr, DecidableEq

/-- Total projections used only after `ParentContextComplete` establishes non-emptiness. -/
def newestParentHash : List ParentHeader → List Byte
  | [] => []
  | parent :: _ => parent.hash

def newestParentNsm : List ParentHeader → Nat
  | [] => 0
  | parent :: _ => parent.nsmValueBalance

def newestParentTime : List ParentHeader → Nat
  | [] => 0
  | parent :: _ => parent.time

def ParentHeaderShape (parent : ParentHeader) : Prop :=
  parent.time < u32Bound ∧ Bytes 32 parent.hash ∧ Bytes 32 parent.previousHash ∧
    ValidTargetBits parent.bits ∧ CanonicalCompact parent.bits ∧
      parent.nsmValueBalance ≤ maxMoney

instance (parent : ParentHeader) : Decidable (ParentHeaderShape parent) := by
  unfold ParentHeaderShape Bytes
  infer_instance

def ParentHeadersWellFormed : List ParentHeader → Prop
  | [] => True
  | parent :: parents => ParentHeaderShape parent ∧ ParentHeadersWellFormed parents

instance parentHeadersDecidable :
    (parents : List ParentHeader) → Decidable (ParentHeadersWellFormed parents)
  | [] => inferInstanceAs (Decidable True)
  | parent :: parents =>
      letI := parentHeadersDecidable parents
      inferInstanceAs (Decidable (ParentHeaderShape parent ∧ ParentHeadersWellFormed parents))

/-- Parents are newest first, so the nth entry has height `candidate - (n + 1)`. -/
def ParentHeightsOrdered (candidateHeight index : Nat) : List ParentHeader → Prop
  | [] => True
  | parent :: parents =>
      parent.height + index + 1 = candidateHeight ∧
        ParentHeightsOrdered candidateHeight (index + 1) parents

instance parentHeightsDecidable (candidateHeight index : Nat) :
    (parents : List ParentHeader) → Decidable (ParentHeightsOrdered candidateHeight index parents)
  | [] => inferInstanceAs (Decidable True)
  | parent :: parents =>
      letI := parentHeightsDecidable candidateHeight (index + 1) parents
      inferInstanceAs (Decidable
        (parent.height + index + 1 = candidateHeight ∧ ParentHeightsOrdered candidateHeight (index + 1) parents))

/-- Adjacent parent records are cryptographically linked in their declared order. -/
def ParentLinks : List ParentHeader → Prop
  | [] => True
  | [_] => True
  | newer :: older :: parents => newer.previousHash = older.hash ∧ ParentLinks (older :: parents)

instance parentLinksDecidable : (parents : List ParentHeader) → Decidable (ParentLinks parents)
  | [] => inferInstanceAs (Decidable True)
  | [_] => inferInstanceAs (Decidable True)
  | newer :: older :: parents =>
      letI := parentLinksDecidable (older :: parents)
      inferInstanceAs (Decidable (newer.previousHash = older.hash ∧ ParentLinks (older :: parents)))


/-- Candidate contextual inputs are explicit: height, received time, complete ordered parents,
and the parent/child pool effects. -/
structure HeaderContext where
  height : Nat
  receivedAt : Nat
  parents : List ParentHeader
  subsidy : SubsidyContext
deriving Repr, DecidableEq

def requiredParentCount (height : Nat) : Nat := min height (difficultySpan height)

def ParentContextComplete (header : Header) (context : HeaderContext) : Prop :=
  0 < context.height ∧ context.parents.length = requiredParentCount context.height ∧
    ParentHeadersWellFormed context.parents ∧
      ParentHeightsOrdered context.height 0 context.parents ∧ ParentLinks context.parents ∧
        header.previousHash = newestParentHash context.parents ∧
          context.subsidy.parentNsm = newestParentNsm context.parents

instance (header : Header) (context : HeaderContext) : Decidable (ParentContextComplete header context) := by
  unfold ParentContextComplete
  infer_instance

/-- Insertion sort and the Zcash upper median index `length / 2`. -/
def insertNat (value : Nat) : List Nat → List Nat
  | [] => [value]
  | entry :: entries => if value ≤ entry then value :: entry :: entries else entry :: insertNat value entries

def sortNat : List Nat → List Nat
  | [] => []
  | value :: values => insertNat value (sortNat values)

def median (values : List Nat) : Nat :=
  (sortNat values).getD (values.length / 2) 0

def medianTimePast (parents : List ParentHeader) : Nat :=
  median ((parents.take 11).map ParentHeader.time)

def olderMedianTime (height : Nat) (parents : List ParentHeader) : Nat :=
  let window := averagingWindow height
  if window < parents.length then median (((parents.drop window).take 11).map ParentHeader.time)
  else (parents.getLast?.map ParentHeader.time).getD 0

/-- Chrono `Duration` division truncates negative seconds toward zero, not toward minus infinity. -/
def truncDiv (numerator : Int) (denominator : Nat) : Int :=
  if numerator < 0 then -((-numerator) / denominator) else numerator / denominator

def clampInt (lower upper value : Int) : Int := max lower (min upper value)

def boundedMedianTimespan (height : Nat) (parents : List ParentHeader) : Nat :=
  let scheduled := averagingTimespan height
  let actual := (medianTimePast parents : Int) - (olderMedianTime height parents : Int)
  let damped := (scheduled : Int) + truncDiv (actual - scheduled) 4
  let lower := (scheduled * 84 / 100 : Nat)
  let upper := (scheduled * 132 / 100 : Nat)
  (clampInt lower upper damped).toNat

def decodeTargets : List ParentHeader → Option (List Nat)
  | [] => some []
  | parent :: parents =>
      match decodeCompact parent.bits, decodeTargets parents with
      | some target, some targets => some (target :: targets)
      | _, _ => none

def meanTarget (height : Nat) (parents : List ParentHeader) : Option Nat :=
  let window := averagingWindow height
  if height ≤ window ∨ parents.length < window then some targetLimit
  else
    match decodeTargets (parents.take window) with
    | none => none
    | some targets => some (targets.sum / window)

def isMinimumDifficultyBlock (height candidateTime previousTime : Nat) : Bool :=
  decide (minimumDifficultyStart height ≤ height ∧ previousTime + minimumDifficultyGap height < candidateTime)

/-- `ThresholdBits`: configured minimum-difficulty first, otherwise exact mean/divide/multiply,
damping and compact rounding. -/
def expectedDifficultyBits (header : Header) (context : HeaderContext) : Option Nat :=
  let previousTime := newestParentTime context.parents
  if isMinimumDifficultyBlock context.height header.time previousTime then some targetLimitBits
  else
    match meanTarget context.height context.parents with
    | none => none
    | some mean =>
        let adjusted := mean / averagingTimespan context.height *
          boundedMedianTimespan context.height context.parents
        encodeCompact (min targetLimit adjusted)

def TimeAccepted (header : Header) (context : HeaderContext) : Prop :=
  medianTimePast context.parents < header.time ∧
    (if maximumMedianTimeStart context.height ≤ context.height then
      header.time ≤ medianTimePast context.parents + maximumMedianTimeGap context.height
    else True) ∧
      header.time ≤ context.receivedAt + 2 * 60 * 60

instance (header : Header) (context : HeaderContext) : Decidable (TimeAccepted header context) := by
  unfold TimeAccepted
  infer_instance

/-- The only foreign boundary. Hashing and Equihash are separate, typed functions over exact
model bytes; the range field is a scoped provider obligation, not an axiom or acceptance flag. -/
structure HeaderPrimitiveProvider where
  hashLE : List Byte → Nat
  equihash200_9 : List Byte → List Byte → List Byte → Bool
  hashInRange : ∀ input, hashLE input < u256Bound

/-- Both foreign calls are bound to the independent model serialization. -/
def PrimitiveAccepted (provider : HeaderPrimitiveProvider) (header : Header) : Prop :=
  provider.equihash200_9 (equihashInput header) header.nonce header.solution = true ∧
    let hash := provider.hashLE (serializedHeader header)
    hash < u256Bound ∧
      match decodeCompact header.bits with
      | none => False
      | some target => hash ≤ target

instance (provider : HeaderPrimitiveProvider) (header : Header) :
    Decidable (PrimitiveAccepted provider header) := by
  unfold PrimitiveAccepted
  cases decodeCompact header.bits <;> infer_instance

/-- The independently stated complete header, contextual PoW, time, and subsidy meaning. -/
def HeaderCoreAccepted (provider : HeaderPrimitiveProvider) (header : Header)
    (context : HeaderContext) : Prop :=
  ValidTargetBits header.bits ∧ TimeAccepted header context ∧
    expectedDifficultyBits header context = some header.bits ∧ PrimitiveAccepted provider header ∧
      SubsidyAccepted context.height context.subsidy

instance (provider : HeaderPrimitiveProvider) (header : Header) (context : HeaderContext) :
    Decidable (HeaderCoreAccepted provider header context) := by
  unfold HeaderCoreAccepted
  infer_instance

def HeaderMeaning (provider : HeaderPrimitiveProvider) (header : Header)
    (context : HeaderContext) : Prop :=
  HeaderShape header ∧ ParentContextComplete header context ∧
    HeaderCoreAccepted provider header context

instance (provider : HeaderPrimitiveProvider) (header : Header) (context : HeaderContext) :
    Decidable (HeaderMeaning provider header context) := by
  unfold HeaderMeaning
  infer_instance

inductive HeaderOutcome where
  | accept
  | reject
  | incompleteContext
deriving Repr, DecidableEq

end Zcash.Header.Offline
