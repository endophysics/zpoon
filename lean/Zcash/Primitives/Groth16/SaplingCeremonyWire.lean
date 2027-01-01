module

public import Zcash.Primitives.Groth16.ParameterWire

@[expose] public section

namespace Zcash.Primitives.Groth16.SaplingCeremonyWire

open EthLib.Cryptography.Bls
open ParameterWire (Counts Query)

inductive Error where
  | exponent
  | length (expected actual : Nat)
  | queryHeaders
  | contributionHeader
  | key (cause : DecodeError)
  | point (offset : Nat) (cause : DecodeError)
  deriving Repr, DecidableEq

structure FitsG1 (bytes : ByteArray) (point : G1) : Prop where
  affine : KeyWire.Affine₁ point
  finite : point.isInfinity = false
  encoded : KeyWire.encodeG1 point = bytes

structure FitsG2 (bytes : ByteArray) (point : G2) : Prop where
  affine : KeyWire.Affine₂ point
  finite : point.isInfinity = false
  encoded : KeyWire.encodeG2 point = bytes

structure Point₁ (raw : ByteArray) (offset : Nat) where
  point : G1
  canonical : FitsG1 (raw.extract offset (offset + 96)) point

structure Point₂ (raw : ByteArray) (offset : Nat) where
  point : G2
  canonical : FitsG2 (raw.extract offset (offset + 192)) point

private def readG1 (raw : ByteArray) (offset : Nat) : Except Error (Point₁ raw offset) :=
  match h : KeyWire.readG1 (raw.extract offset (offset + 96)) with
  | .error e => .error (.point offset e)
  | .ok p =>
    if f : p.isInfinity = false then
      have fits := KeyWire.readG1_iff.mp h
      .ok ⟨p, ⟨fits.1, f, fits.2⟩⟩
    else .error (.point offset .infinity)

private def readG2 (raw : ByteArray) (offset : Nat) : Except Error (Point₂ raw offset) :=
  match h : KeyWire.readG2 (raw.extract offset (offset + 192)) with
  | .error e => .error (.point offset e)
  | .ok p =>
    if f : p.isInfinity = false then
      have fits := KeyWire.readG2_iff.mp h
      .ok ⟨p, ⟨fits.1, f, fits.2⟩⟩
    else .error (.point offset .infinity)

/-- A dense table retains the proof for every physical slot, independently
    of the point values (in particular, repeated points are not coalesced). -/
structure Table (count : Nat) {α : Type} (P : Nat → α → Prop) where
  values : Array α
  length : values.size = count
  bound : ∀ i (hi : i < values.size), P i values[i]

def Table.get {count : Nat} {α : Type} {P : Nat → α → Prop}
    (t : Table count P) (i : Fin count) : α := t.values[i.val]'(by rw [t.length]; exact i.isLt)

theorem Table.canonical {count : Nat} {α : Type} {P : Nat → α → Prop}
    (t : Table count P) (i : Fin count) : P i.val (t.get i) :=
  t.bound i.val (by rw [t.length]; exact i.isLt)

/-- Fill one preallocated array in forward order. Proofs of slot coverage
    do not allocate another array or repeat the decoding. -/
private def readTable {α : Type} {P : Nat → α → Prop}
    (read : (i : Nat) → Except Error {p : α // P i p}) (count : Nat) :
    Except Error (Table count P) :=
  Nat.zero_add count ▸ go count 0 (Array.emptyWithCapacity count) rfl (by simp)
where
  go (left i : Nat) (values : Array α) (size : values.size = i)
      (valid : ∀ j (hj : j < values.size), P j values[j]) : Except Error (Table (i + left) P) :=
    match left with
    | 0 => .ok ⟨values, size, valid⟩
    | left + 1 =>
      match read i with
      | .error e => .error e
      | .ok p =>
        let next := values.push p.val
        have nextSize : next.size = i + 1 := by simp [next, size]
        have nextValid : ∀ j (hj : j < next.size), P j next[j] := by
          intro j hj
          by_cases small : j < values.size
          · simpa only [next, Array.getElem_push_lt small] using valid j small
          · have pos : j = values.size := by omega
            subst j
            simp only [next, Array.getElem_push_eq]
            exact Eq.mp (congrArg (fun j => P j p.val) size.symm) p.property
        have total : i + 1 + left = i + (left + 1) := by omega
        total ▸ go left (i + 1) next nextSize nextValid

abbrev G1Points (raw : ByteArray) (start count : Nat) := Table count fun i p =>
  let off := start + 96 * i
  FitsG1 (raw.extract off (off + 96)) p

abbrev G2Points (raw : ByteArray) (start count : Nat) := Table count fun i p =>
  let off := start + 192 * i
  FitsG2 (raw.extract off (off + 192)) p

private def readG1Points (raw : ByteArray) (start count : Nat) : Except Error (G1Points raw start count) :=
  readTable (fun i => do
    let p ← readG1 raw (start + 96 * i)
    return ⟨p.point, p.canonical⟩) count

private def readG2Points (raw : ByteArray) (start count : Nat) : Except Error (G2Points raw start count) :=
  readTable (fun i => do
    let p ← readG2 raw (start + 192 * i)
    return ⟨p.point, p.canonical⟩) count

/-- `phase2` 0.2.2 `MPCParameters::new`: alpha, beta in both groups,
    Lagrange bases in G1/G2, alpha- and beta-weighted G1 Lagrange bases,
    then the `m-1` H points. The radix file has no vector headers. -/
def phase1Size (exp : Nat) : Nat :=
  let m := 2 ^ exp
  384 + 480 * m + 96 * (m - 1)

structure Phase1 (raw : ByteArray) (exp : Nat) where
  supported : exp ≤ 21
  fullSize : raw.size = phase1Size exp
  alpha : Point₁ raw 0
  betaG1 : Point₁ raw 96
  betaG2 : Point₂ raw 192
  l1 : G1Points raw 384 (2 ^ exp)
  l2 : G2Points raw (384 + 96 * 2 ^ exp) (2 ^ exp)
  alpha1 : G1Points raw (384 + 288 * 2 ^ exp) (2 ^ exp)
  beta1 : G1Points raw (384 + 384 * 2 ^ exp) (2 ^ exp)
  h : G1Points raw (384 + 480 * 2 ^ exp) (2 ^ exp - 1)

@[no_expose] def readPhase1 (exp : Nat) (raw : ByteArray) : Except Error (Phase1 raw exp) := do
  if supported : exp ≤ 21 then
    if fullSize : raw.size = phase1Size exp then
      let m := 2 ^ exp
      let alpha ← readG1 raw 0
      let betaG1 ← readG1 raw 96
      let betaG2 ← readG2 raw 192
      let t1 := Task.spawn fun _ => readG1Points raw 384 m
      let t2 := Task.spawn fun _ => readG2Points raw (384 + 96 * m) m
      let ta := Task.spawn fun _ => readG1Points raw (384 + 288 * m) m
      let tb := Task.spawn fun _ => readG1Points raw (384 + 384 * m) m
      let th := Task.spawn fun _ => readG1Points raw (384 + 480 * m) (m - 1)
      let l1 ← t1.get
      let l2 ← t2.get
      let alpha1 ← ta.get
      let beta1 ← tb.get
      let h ← th.get
      return ⟨supported, fullSize, alpha, betaG1, betaG2, l1, l2, alpha1, beta1, h⟩
    else throw (.length (phase1Size exp) raw.size)
  else throw .exponent

/-- The four points of a serialized `phase2` 0.2.2 `PublicKey`, in order.
    Its trailing 64 bytes are opaque at this layer. -/
structure Contribution (raw : ByteArray) (offset : Nat) where
  deltaAfter : Point₁ raw offset
  s : Point₁ raw (offset + 96)
  sDelta : Point₁ raw (offset + 192)
  rDelta : Point₂ raw (offset + 288)
  bounded : offset + 544 ≤ raw.size

def Contribution.transcript {raw : ByteArray} {offset : Nat} (_ : Contribution raw offset) : ByteArray :=
  raw.extract (offset + 480) (offset + 544)

def Contribution.bytes {raw : ByteArray} {offset : Nat} (_ : Contribution raw offset) : ByteArray :=
  raw.extract offset (offset + 544)

@[simp] theorem Contribution.transcript_size {raw : ByteArray} {offset : Nat} (c : Contribution raw offset) :
    c.transcript.size = 64 := by
  rw [transcript, ByteArray.size_extract, Nat.min_eq_left c.bounded]
  omega

@[simp] theorem Contribution.bytes_size {raw : ByteArray} {offset : Nat} (c : Contribution raw offset) :
    c.bytes.size = 544 := by
  rw [bytes, ByteArray.size_extract, Nat.min_eq_left c.bounded]
  omega

structure ContributionPoints where
  deltaAfter : G1
  s : G1
  sDelta : G1
  rDelta : G2

structure FitsContribution (raw : ByteArray) (offset : Nat) (p : ContributionPoints) : Prop where
  deltaAfter : FitsG1 (raw.extract offset (offset + 96)) p.deltaAfter
  s : FitsG1 (raw.extract (offset + 96) (offset + 96 + 96)) p.s
  sDelta : FitsG1 (raw.extract (offset + 192) (offset + 192 + 96)) p.sDelta
  rDelta : FitsG2 (raw.extract (offset + 288) (offset + 288 + 192)) p.rDelta

structure Contributions (raw : ByteArray) (start count : Nat) where
  table : Table count (fun i => FitsContribution raw (start + 544 * i))
  bounded : start + 544 * count ≤ raw.size

def Contributions.get {raw : ByteArray} {start count : Nat} (cs : Contributions raw start count)
    (i : Fin count) : Contribution raw (start + 544 * i.val) :=
  let p := cs.table.get i
  have h := cs.table.canonical i
  have endOfTable := cs.bounded
  have idx := i.isLt
  ⟨⟨p.deltaAfter, h.deltaAfter⟩, ⟨p.s, h.s⟩, ⟨p.sDelta, h.sDelta⟩, ⟨p.rDelta, h.rDelta⟩, by omega⟩

private def readContributions (raw : ByteArray) (start count : Nat)
    (bounded : start + 544 * count ≤ raw.size) : Except Error (Contributions raw start count) := do
  let table ← readTable (P := fun i => FitsContribution raw (start + 544 * i)) (fun i => do
    let off := start + 544 * i
    let deltaAfter ← readG1 raw off
    let s ← readG1 raw (off + 96)
    let sDelta ← readG1 raw (off + 192)
    let rDelta ← readG2 raw (off + 288)
    return ⟨⟨deltaAfter.point, s.point, sDelta.point, rDelta.point⟩,
      ⟨deltaAfter.canonical, s.canonical, sDelta.canonical, rDelta.canonical⟩⟩) count
  return ⟨table, bounded⟩

def coreEnd (icCount : Nat) (counts : Counts) : Nat :=
  (ParameterWire.layout icCount counts).bG2.stop

/-- Historical admission demands finite fixed points as well as finite IC
    and query points. This is stronger than Bellman's generic VK reader. -/
structure FiniteKey (key : VerifyingKey) : Prop where
  alpha : key.alpha.isInfinity = false
  betaG1 : key.betaG1.isInfinity = false
  beta : key.beta.isInfinity = false
  gamma : key.gamma.isInfinity = false
  deltaG1 : key.deltaG1.isInfinity = false
  delta : key.delta.isInfinity = false

instance (key : VerifyingKey) : Decidable (FiniteKey key) :=
  decidable_of_iff (key.alpha.isInfinity = false ∧ key.betaG1.isInfinity = false ∧
    key.beta.isInfinity = false ∧ key.gamma.isInfinity = false ∧
    key.deltaG1.isInfinity = false ∧ key.delta.isInfinity = false)
    ⟨fun ⟨a, b1, b2, g, d1, d2⟩ => ⟨a, b1, b2, g, d1, d2⟩,
      fun h => ⟨h.alpha, h.betaG1, h.beta, h.gamma, h.deltaG1, h.delta⟩⟩

structure Phase2 (raw : ByteArray) (icCount : Nat) (counts : Counts) where
  key : VerifyingKey
  keyValid : key.Valid
  keyFinite : FiniteKey key
  keyCount : key.ic.length = icCount
  keyPrefix : key.encode = raw.extract 0 (keySize icCount)
  headers : (ParameterWire.layout icCount counts).HasHeaders raw
  h : G1Points raw ((ParameterWire.layout icCount counts).h.start + 4) counts.h
  l : G1Points raw ((ParameterWire.layout icCount counts).l.start + 4) counts.l
  a : G1Points raw ((ParameterWire.layout icCount counts).a.start + 4) counts.a
  bG1 : G1Points raw ((ParameterWire.layout icCount counts).bG1.start + 4) counts.bG1
  bG2 : G2Points raw ((ParameterWire.layout icCount counts).bG2.start + 4) counts.bG2
  contributionCount : Nat
  contributionHeader : contributionCount < 2 ^ 32 ∧
    raw.extract (coreEnd icCount counts + 64) (coreEnd icCount counts + 68) = KeyWire.countBytes contributionCount
  fullSize : raw.size = coreEnd icCount counts + 68 + 544 * contributionCount
  contributions : Contributions raw (coreEnd icCount counts + 68) contributionCount

def Phase2.csHash {raw : ByteArray} {icCount : Nat} {counts : Counts} (_ : Phase2 raw icCount counts) : ByteArray :=
  raw.extract (coreEnd icCount counts) (coreEnd icCount counts + 64)

@[simp] theorem Phase2.csHash_size {raw : ByteArray} {icCount : Nat} {counts : Counts}
    (p : Phase2 raw icCount counts) : p.csHash.size = 64 := by
  rw [csHash, ByteArray.size_extract, p.fullSize, Nat.min_eq_left (by omega)]
  omega

/-- Read the complete Bellman core and the `phase2` suffix (64-byte circuit
    hash, u32 count, exactly that many 544-byte records). A count is admitted
    only when both the header and the full length encode it. No transcript
    hash, challenge relation, or update equation is checked here. -/
@[no_expose] def readPhase2 (icCount : Nat) (counts : Counts) (raw : ByteArray) :
    Except Error (Phase2 raw icCount counts) := do
  let layout := ParameterWire.layout icCount counts
  let stop := coreEnd icCount counts
  let start := stop + 68
  let n := (raw.size - start) / 544
  if fullSize : raw.size = start + 544 * n then
    if contributionHeader : n < 2 ^ 32 ∧ raw.extract (stop + 64) start = KeyWire.countBytes n then
      if headers : layout.checkHeaders raw = true then
        match decoded : KeyWire.read icCount raw with
        | .error e => throw (.key e)
        | .ok key =>
          if finite : FiniteKey key then
            have fits := KeyWire.read_iff.mp decoded
            let th := Task.spawn fun _ => readG1Points raw (layout.h.start + 4) counts.h
            let tl := Task.spawn fun _ => readG1Points raw (layout.l.start + 4) counts.l
            let ta := Task.spawn fun _ => readG1Points raw (layout.a.start + 4) counts.a
            let tb1 := Task.spawn fun _ => readG1Points raw (layout.bG1.start + 4) counts.bG1
            let tb2 := Task.spawn fun _ => readG2Points raw (layout.bG2.start + 4) counts.bG2
            let h ← th.get
            let l ← tl.get
            let a ← ta.get
            let bG1 ← tb1.get
            let bG2 ← tb2.get
            let cs ← readContributions raw start n (Nat.le_of_eq fullSize.symm)
            return ⟨key, fits.1, finite, fits.2.1, fits.2.2,
              ParameterWire.Layout.checkHeaders_eq_true.mp headers, h, l, a, bG1, bG2,
              n, contributionHeader, fullSize, cs⟩
          else throw (.key .infinity)
      else throw .queryHeaders
    else throw .contributionHeader
  else throw (.length (start + 544 * n) raw.size)

private def checkSlots (q : Query) (raw : ByteArray) (start : Nat) : List ByteArray → Bool
  | [] => true
  | p :: ps => q.pointBytes raw start == p && checkSlots q raw (start + 1) ps

private theorem checkSlots_iff (q : Query) (raw : ByteArray) (start : Nat) (ps : List ByteArray) :
    checkSlots q raw start ps = true ↔ ∀ i (hi : i < ps.length), q.pointBytes raw (start + i) = ps[i] := by
  induction ps generalizing start with
  | nil => simp [checkSlots]
  | cons p ps ih =>
    simp only [checkSlots, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨head, tail⟩ (_ | i) hi
      · simpa using head
      · have idx : start + 1 + i = start + (i + 1) := by omega
        simpa only [idx, List.getElem_cons_succ] using tail i (by simpa using hi)
    · intro h
      refine ⟨?_, ?_⟩
      · exact h 0 (by simp)
      · intro i hi
        have idx : start + 1 + i = start + (i + 1) := by omega
        rw [idx]
        exact h (i + 1) (by simpa using hi)

@[no_expose] def checkQueryBinds (q : Query) (raw : ByteArray) (points : List ByteArray) : Bool :=
  points.length == q.count && checkSlots q raw 0 points

@[simp] theorem checkQueryBinds_iff {q : Query} {raw : ByteArray} {points : List ByteArray} :
    checkQueryBinds q raw points = true ↔ q.Binds raw points := by
  simp [checkQueryBinds, checkSlots_iff, Query.Binds]

structure Commitments where
  h : List ByteArray
  l : List ByteArray
  a : List ByteArray
  bG1 : List ByteArray
  bG2 : List ByteArray

structure Binds (layout : ParameterWire.Layout) (raw : ByteArray) (expected : Commitments) : Prop where
  h : layout.h.Binds raw expected.h
  l : layout.l.Binds raw expected.l
  a : layout.a.Binds raw expected.a
  bG1 : layout.bG1.Binds raw expected.bG1
  bG2 : layout.bG2.Binds raw expected.bG2

def checkBinds (layout : ParameterWire.Layout) (raw : ByteArray) (expected : Commitments) : Bool :=
  checkQueryBinds layout.h raw expected.h && checkQueryBinds layout.l raw expected.l &&
    checkQueryBinds layout.a raw expected.a && checkQueryBinds layout.bG1 raw expected.bG1 &&
    checkQueryBinds layout.bG2 raw expected.bG2

@[simp] theorem checkBinds_iff {layout : ParameterWire.Layout} {raw : ByteArray} {expected : Commitments} :
    checkBinds layout raw expected = true ↔ Binds layout raw expected := by
  simp only [checkBinds, Bool.and_eq_true, checkQueryBinds_iff]
  exact ⟨fun ⟨⟨⟨⟨h, l⟩, a⟩, b1⟩, b2⟩ => ⟨h, l, a, b1, b2⟩,
    fun h => ⟨⟨⟨⟨h.h, h.l⟩, h.a⟩, h.bG1⟩, h.bG2⟩⟩

/-- Given checked commitment bytes, extract the admitted point at that
    very slot, in a form that retains curve, subgroup and finiteness facts. -/
theorem bindsG1Slot {q : Query} {raw : ByteArray} {points : List ByteArray}
    (width : q.width = 96) (table : G1Points raw (q.start + 4) q.count)
    (bound : q.Binds raw points) (i : Fin q.count) :
    FitsG1 (points[i.val]'(by rw [bound.1]; exact i.isLt)) (table.get i) := by
  have bytes := bound.2 i.val (by rw [bound.1]; exact i.isLt)
  rw [← bytes, Query.pointBytes, width]
  exact table.canonical i

theorem bindsG2Slot {q : Query} {raw : ByteArray} {points : List ByteArray}
    (width : q.width = 192) (table : G2Points raw (q.start + 4) q.count)
    (bound : q.Binds raw points) (i : Fin q.count) :
    FitsG2 (points[i.val]'(by rw [bound.1]; exact i.isLt)) (table.get i) := by
  have bytes := bound.2 i.val (by rw [bound.1]; exact i.isLt)
  rw [← bytes, Query.pointBytes, width]
  exact table.canonical i

end Zcash.Primitives.Groth16.SaplingCeremonyWire
