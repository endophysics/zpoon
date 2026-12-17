module
import all Zcash.Commitments.History.NodeSpec

public import Zcash.Commitments.History.NodeExec
public import Zcash.Encoding.Words.Proofs
public import Zcash.Header.CompactProofs

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

attribute [local simp] bind pure Except.bind Except.pure

theorem encodeNode_eq_ok_iff {format : Format} {node : Node} {bytes : ByteArray} :
    encodeNode format node = .ok bytes ↔ Node.Fits format node ∧ bytes = sourceBytes format node := by
  by_cases fits : Node.Fits format node <;> simp [encodeNode, fits, eq_comm]

theorem makeLeaf_eq_ok_iff {format : Format} {input : LeafInput} {node : Node} :
    makeLeaf format input = .ok node ↔ SourceLeaf format input node := by
  constructor
  · intro made
    cases workEq : Header.Compact.workFor input.bits with
    | none => simp [makeLeaf, workEq, throw] at made
    | some work =>
      by_cases fits : Node.Fits format (sourceLeafFields input work)
      · have same : sourceLeafFields input work = node := by simpa [makeLeaf, workEq, fits] using made
        subst node
        exact ⟨rfl, (Header.Compact.workFor_eq_some_iff _ _).mp workEq, fits⟩
      · simp [makeLeaf, workEq, fits, throw] at made
  · intro source
    have workEq := (Header.Compact.workFor_eq_some_iff _ _).mpr source.work
    have fits : Node.Fits format (sourceLeafFields input node.work) := source.fields ▸ source.fits
    simpa [makeLeaf, workEq, fits] using congrArg (Except.ok (ε := DecodeError)) source.fields.symm

/-- `workFor` is the protocol quotient, not evaluation of the raw compact word. -/
theorem SourceLeaf.work_quotient {format : Format} {input : LeafInput} {node : Node}
    (leaf : SourceLeaf format input node) :
    ∃ target, Header.Compact.SourceCompactTarget input.bits target ∧
      node.work = 2 ^ 256 / (target + 1) := leaf.work

theorem sourceParent_work_mod (left right : Node) (digest : Hash32) :
    (sourceParent left right digest).work = (left.work + right.work) % (2 ^ 256) := by
  unfold sourceParent
  rfl

theorem sourceParent_work_exact (left right : Node) (digest : Hash32)
    (noWrap : left.work + right.work < 2 ^ 256) :
    (sourceParent left right digest).work = left.work + right.work := Nat.mod_eq_of_lt noWrap

/-- Work that overflows native `U256 +` is still represented by ZIP 221's
low 256 bits. At the wrap boundary those bits are all zero. -/
theorem sourceParent_work_wrap_boundary (left right : Node) (digest : Hash32)
    (sum : left.work + right.work = 2 ^ 256) : (sourceParent left right digest).work = 0 := by
  rw [sourceParent_work_mod, sum, Nat.mod_self]

/-- Ordered endpoints are not extrema (in particular, timestamps can decrease). -/
theorem sourceParent_boundaries (left right : Node) (digest : Hash32) :
    let parent := sourceParent left right digest
    parent.subtreeCommitment = digest ∧
    parent.firstTime = left.firstTime ∧ parent.lastTime = right.lastTime ∧
    parent.firstBits = left.firstBits ∧ parent.lastBits = right.lastBits ∧
    parent.firstHeight = left.firstHeight ∧ parent.lastHeight = right.lastHeight ∧
    parent.sapling = ⟨left.sapling.firstRoot, right.sapling.lastRoot,
      left.sapling.txCount + right.sapling.txCount⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sourceParent_orchard {left right : Node} {l r : PoolSummary} (digest : Hash32)
    (hl : left.orchard = some l) (hr : right.orchard = some r) :
    (sourceParent left right digest).orchard =
      some ⟨l.firstRoot, r.lastRoot, l.txCount + r.txCount⟩ := by
  change (left.orchard.bind fun l => right.orchard.map (sourcePoolParent l)) = _
  simp [sourcePoolParent, hl, hr]

theorem sourceParent_ironwood {left right : Node} {l r : PoolSummary} (digest : Hash32)
    (hl : left.ironwood = some l) (hr : right.ironwood = some r) :
    (sourceParent left right digest).ironwood =
      some ⟨l.firstRoot, r.lastRoot, l.txCount + r.txCount⟩ := by
  change (left.ironwood.bind fun l => right.ironwood.map (sourcePoolParent l)) = _
  simp [sourcePoolParent, hl, hr]

namespace NodeWire

private def Matches (before after : Cursor) (encoded : ByteArray) : Prop :=
  before.Consumes after encoded.size ∧ before.bytes.extract before.position after.position = encoded

private theorem Matches.append {start middle stop : Cursor} {left right : ByteArray}
    (hl : Matches start middle left) (hr : Matches middle stop right) :
    Matches start stop (left ++ right) := by
  refine ⟨by simpa only [ByteArray.size_append] using hl.1.trans hr.1, ?_⟩
  rw [ByteArray.extract_eq_extract_append_extract middle.position
    hl.1.advances.position_le hr.1.advances.position_le, hl.2, ← hl.1.bytes_eq, hr.2]

private def frame (before body after : ByteArray) : Cursor :=
  let bytes := before ++ body ++ after
  ⟨bytes, before.size, bytes.size⟩

private structure Law (read : Reader α) (fits : α → Prop) (bytes : α → ByteArray) : Prop where
  sound : ∀ {start stop value}, read start = .ok (value, stop) → fits value ∧ Matches start stop (bytes value)
  complete : ∀ (before after) (value : α), fits value →
    let c := frame before (bytes value) after
    read c = .ok (value, c.advance (bytes value).size)

private theorem Law.congr {read : Reader α} {fits fits' : α → Prop} {bytes bytes' : α → ByteArray}
    (law : Law read fits bytes) (hf : ∀ a, fits a ↔ fits' a) (hb : ∀ a, bytes a = bytes' a) :
    Law read fits' bytes' := by
  have ef : fits = fits' := funext fun a => propext (hf a)
  have eb : bytes = bytes' := funext hb
  simpa only [← ef, ← eb] using law

private theorem pairLaw {left : Reader α} {right : Reader β}
    {lf : α → Prop} {rf : β → Prop} {lb : α → ByteArray} {rb : β → ByteArray}
    (lp : Law left lf lb) (rp : Law right rf rb) :
    Law (readPair left right) (fun v => lf v.1 ∧ rf v.2) (fun v => lb v.1 ++ rb v.2) := by
  constructor
  · intro start stop value result
    cases leftOk : left start with
    | error err => simp [readPair, leftOk] at result
    | ok entry =>
      obtain ⟨a, middle⟩ := entry
      cases rightOk : right middle with
      | error err => simp [readPair, leftOk, rightOk] at result
      | ok entry =>
        obtain ⟨b, finish⟩ := entry
        obtain ⟨rfl, rfl⟩ : (a, b) = value ∧ finish = stop := by
          simpa [readPair, leftOk, rightOk] using result
        obtain ⟨af, am⟩ := lp.sound leftOk
        obtain ⟨bf, bm⟩ := rp.sound rightOk
        exact ⟨⟨af, bf⟩, am.append bm⟩
  · intro before after value fits
    obtain ⟨a, b⟩ := value
    have hl := lp.complete before (rb b ++ after) a fits.1
    have hr := rp.complete (before ++ lb a) after b fits.2
    simp only [frame, ByteArray.append_assoc, ByteArray.size_append, Cursor.advance] at hl hr ⊢
    simp [readPair, hl, hr, Nat.add_assoc]

private theorem leLaw (width : Nat) :
    Law (readLE width) (LEValueInRange width) (appendLE ByteArray.empty width) := by
  constructor
  · intro start stop value h
    have spec := (readLE_iff width start value stop).mp h
    refine ⟨LESpec_value_range spec, ?_, appendLE_extract_of_spec spec⟩
    simpa [appendLE_size] using spec.1
  · intro before after value fits
    have spec := appendLE_spec_with_suffix before width value after fits
    have h := readLE_complete width _ _ _ spec
    rw [appendLE_prefix before width value] at h
    simpa only [frame, Cursor.advance, ByteArray.size_append, appendLE_size,
      ByteArray.size_empty, Nat.zero_add] using h

private theorem hashLaw : Law readHash32 (fun _ => True) Hash32.toWireBytes := by
  constructor
  · intro start stop value h
    have spec := (readHash32_iff start value stop).mp h
    have written := spec.source_extract_eq_toWireBytes
    obtain ⟨_, number, _⟩ := spec
    exact ⟨trivial, by simpa using number.1, written⟩
  · intro before after value _
    apply (readHash32_iff _ _ _).mpr
    refine ⟨value.toNat, ?_, ?_⟩
    · exact (readLE_iff 32 _ _ _).mp ((leLaw 32).complete before after value.toNat value.isLt)
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt value.isLt]

private theorem compactLaw :
    Law readCompactSize64 (· ≤ maxCompactSize64) (appendCompactSize64 ByteArray.empty) := by
  constructor
  · intro start stop value h
    have spec := (readCompactSize64_iff start value stop).mp h
    refine ⟨CompactSize64Spec_value_range spec, ?_, appendCompactSize64_extract_of_spec spec⟩
    simpa [appendCompactSize64_size] using spec.consumes
  · intro before after value fits
    have spec := appendCompactSize64_spec_with_suffix before value after fits
    have h := readCompactSize64_complete _ _ _ spec
    rw [appendCompactSize64_prefix before value] at h
    simpa only [frame, Cursor.advance, ByteArray.size_append,
      appendCompactSize64_size, ByteArray.size_empty, Nat.zero_add] using h

private theorem baseLaw : Law readBase (fun base => Node.Fits .v1 (base.node none none))
    (fun base => appendBase ByteArray.empty (base.node none none)) := by
  apply (pairLaw hashLaw (pairLaw (leLaw 4) (pairLaw (leLaw 4) (pairLaw (leLaw 4)
    (pairLaw (leLaw 4) (pairLaw hashLaw (pairLaw hashLaw (pairLaw (leLaw 32)
    (pairLaw compactLaw (pairLaw compactLaw compactLaw)))))))))).congr
  · rintro ⟨hash, ft, lt, fb, lb, fr, lr, work, fh, lh, count⟩
    simp [Base.node, Node.Fits, PoolSummary.Fits, Format.poolsFit, LEValueInRange]
  · rintro ⟨hash, ft, lt, fb, lb, fr, lr, work, fh, lh, count⟩
    symm
    simp only [Base.node, appendBase, appendBeforeWork, appendRoots]
    rw [appendCompactSize64_prefix, appendCompactSize64_prefix, appendCompactSize64_prefix,
      appendLE_prefix, Hash32.appendWireBytes_eq, Hash32.appendWireBytes_eq,
      appendLE_prefix, appendLE_prefix, appendLE_prefix, appendLE_prefix, Hash32.appendWireBytes_eq]
    simp [ByteArray.append_assoc]

private theorem appendPool_chunks (out : ByteArray) (pool : PoolSummary) :
    appendPool out pool = out ++ (pool.firstRoot.toWireBytes ++
      (pool.lastRoot.toWireBytes ++ appendCompactSize64 ByteArray.empty pool.txCount)) := by
  unfold appendPool appendRoots
  rw [appendCompactSize64_prefix, Hash32.appendWireBytes_eq, Hash32.appendWireBytes_eq]
  simp [ByteArray.append_assoc]

private theorem poolLaw : Law readPool (fun pool => pool.summary.Fits)
    (fun pool => appendPool ByteArray.empty pool.summary) := by
  apply (pairLaw hashLaw (pairLaw hashLaw compactLaw)).congr
  · rintro ⟨fr, lr, n⟩
    simp [Pool.summary, PoolSummary.Fits]
  · rintro ⟨fr, lr, n⟩
    simpa [Pool.summary] using (appendPool_chunks ByteArray.empty ⟨fr, lr, n⟩).symm

private theorem appendPool_prefix (out : ByteArray) (pool : PoolSummary) :
    appendPool out pool = out ++ appendPool ByteArray.empty pool := by
  rw [appendPool_chunks out, appendPool_chunks ByteArray.empty, ByteArray.empty_append]

private theorem sourceBytes_v1 (base : Base) :
    sourceBytes .v1 (base.node none none) = appendBase ByteArray.empty (base.node none none) := rfl

private theorem sourceBytes_v2 (base : Base) (orchard : Pool) :
    sourceBytes .v2 (base.node (some orchard.summary) none) =
    appendBase ByteArray.empty (base.node none none) ++ appendPool ByteArray.empty orchard.summary := by
  obtain ⟨hash, ft, lt, fb, lb, fr, lr, work, fh, lh, count⟩ := base
  change appendPool (appendBase ByteArray.empty _) orchard.summary = _
  rw [appendPool_prefix]
  rfl

private theorem sourceBytes_v3 (base : Base) (orchard ironwood : Pool) :
    sourceBytes .v3 (base.node (some orchard.summary) (some ironwood.summary)) =
    (appendBase ByteArray.empty (base.node none none) ++ appendPool ByteArray.empty orchard.summary) ++
      appendPool ByteArray.empty ironwood.summary := by
  obtain ⟨hash, ft, lt, fb, lb, fr, lr, work, fh, lh, count⟩ := base
  change appendPool (appendPool (appendBase ByteArray.empty _) orchard.summary) ironwood.summary = _
  rw [appendPool_prefix, appendPool_prefix]
  rfl

private theorem v2_fits (base : Base) (orchard : Pool) :
    Node.Fits .v2 (base.node (some orchard.summary) none) ↔
      Node.Fits .v1 (base.node none none) ∧ orchard.summary.Fits := by
  obtain ⟨hash, ft, lt, fb, lb, fr, lr, work, fh, lh, count⟩ := base
  simp [Base.node, Node.Fits, Format.poolsFit, and_assoc]

private theorem v3_fits (base : Base) (orchard ironwood : Pool) :
    Node.Fits .v3 (base.node (some orchard.summary) (some ironwood.summary)) ↔
      (Node.Fits .v1 (base.node none none) ∧ orchard.summary.Fits) ∧ ironwood.summary.Fits := by
  obtain ⟨hash, ft, lt, fb, lb, fr, lr, work, fh, lh, count⟩ := base
  simp [Base.node, Node.Fits, Format.poolsFit, and_assoc]

private theorem packLaw {read : Reader α} {fits : α → Prop} {bytes : α → ByteArray}
    {fits' : β → Prop} {bytes' : β → ByteArray} (law : Law read fits bytes) (f : α → β)
    (spec : ∀ a, fits a ↔ fits' (f a)) (encoded : ∀ a, bytes a = bytes' (f a))
    (cover : ∀ b, fits' b → ∃ a, f a = b) : Law (pack read f) fits' bytes' := by
  constructor
  · intro start stop value h
    cases readOk : read start with
    | error e => simp [pack, readOk] at h
    | ok entry =>
      obtain ⟨a, next⟩ := entry
      obtain ⟨rfl, rfl⟩ : f a = value ∧ next = stop := by simpa [pack, readOk] using h
      obtain ⟨bounded, matched⟩ := law.sound readOk
      exact ⟨(spec a).mp bounded, encoded a ▸ matched⟩
  · intro before after value fits
    obtain ⟨a, rfl⟩ := cover value fits
    have h := law.complete before after a ((spec a).mpr fits)
    simp [pack, ← encoded a, h]

private theorem readNodeLaw (format : Format) : Law (readNode format) (Node.Fits format) (sourceBytes format) := by
  cases format with
  | v1 =>
    change Law (pack readBase (fun base => base.node none none)) (Node.Fits .v1) (sourceBytes .v1)
    apply packLaw baseLaw _ (fun _ => Iff.rfl) (fun base => (sourceBytes_v1 base).symm)
    intro node fits
    cases node with
    | mk hash ft lt fb lb sapling work fh lh orchard ironwood =>
      obtain ⟨sf, sl, sc⟩ := sapling
      cases orchard <;> cases ironwood <;> simp [Node.Fits, Format.poolsFit] at fits
      exact ⟨⟨hash, ft, lt, fb, lb, sf, sl, work, fh, lh, sc⟩, rfl⟩
  | v2 =>
    have law := packLaw (pairLaw baseLaw poolLaw)
      (fun p => p.1.node (some p.2.summary) none)
      (fun p => (v2_fits p.1 p.2).symm) (fun p => (sourceBytes_v2 p.1 p.2).symm)
      (fits' := Node.Fits .v2) (bytes' := sourceBytes .v2) (by
        intro node fits
        cases node with
        | mk hash ft lt fb lb sapling work fh lh orchard ironwood =>
          obtain ⟨sf, sl, sc⟩ := sapling
          cases orchard <;> cases ironwood <;> simp [Node.Fits, Format.poolsFit] at fits
          rename_i orchard
          obtain ⟨ofirst, olast, oc⟩ := orchard
          exact ⟨(⟨hash, ft, lt, fb, lb, sf, sl, work, fh, lh, sc⟩, ⟨ofirst, olast, oc⟩), rfl⟩)
    exact law
  | v3 =>
    have law := packLaw (pairLaw (pairLaw baseLaw poolLaw) poolLaw)
      (fun p => p.1.1.node (some p.1.2.summary) (some p.2.summary))
      (fun p => (v3_fits p.1.1 p.1.2 p.2).symm)
      (fun p => (sourceBytes_v3 p.1.1 p.1.2 p.2).symm)
      (fits' := Node.Fits .v3) (bytes' := sourceBytes .v3) (by
        intro node fits
        cases node with
        | mk hash ft lt fb lb sapling work fh lh orchard ironwood =>
          obtain ⟨sf, sl, sc⟩ := sapling
          cases orchard <;> cases ironwood <;> simp [Node.Fits, Format.poolsFit] at fits
          rename_i orchard ironwood
          obtain ⟨ofirst, olast, oc⟩ := orchard
          obtain ⟨ifirst, ilast, ic⟩ := ironwood
          exact ⟨((⟨hash, ft, lt, fb, lb, sf, sl, work, fh, lh, sc⟩, ⟨ofirst, olast, oc⟩),
            ⟨ifirst, ilast, ic⟩), rfl⟩)
    exact law

private theorem compact_width_le (n : Nat) : compactSizeWidth n ≤ 9 := by
  unfold compactSizeWidth
  split <;> (try split) <;> (try split) <;> omega

private theorem appendBase_size (out : ByteArray) (node : Node) :
    (appendBase out node).size = out.size + 144 + compactSizeWidth node.firstHeight +
      compactSizeWidth node.lastHeight + compactSizeWidth node.sapling.txCount := by
  simp [appendBase, appendBeforeWork, appendRoots, Hash32.appendWireBytes, appendLE_size, appendCompactSize64_size]

private theorem appendPool_size (out : ByteArray) (pool : PoolSummary) :
    (appendPool out pool).size = out.size + 64 + compactSizeWidth pool.txCount := by
  simp [appendPool, appendRoots, Hash32.appendWireBytes, appendLE_size, appendCompactSize64_size]

private theorem appendBase_work (node : Node) :
    (appendBase ByteArray.empty node).extract 112 144 = appendLE ByteArray.empty 32 node.work := by
  have beforeSize : (appendBeforeWork ByteArray.empty node).size = 112 := by
    simp [appendBeforeWork, appendRoots, Hash32.appendWireBytes, appendLE_size]
  unfold appendBase
  rw [appendCompactSize64_prefix, appendCompactSize64_prefix, appendCompactSize64_prefix,
    appendLE_prefix (appendBeforeWork ByteArray.empty node)]
  simp only [ByteArray.append_assoc]
  rw [show (112 : Nat) = 112 + 0 from rfl, show (144 : Nat) = 112 + 32 from rfl,
    ByteArray.extract_append_size_add' beforeSize.symm]
  exact ByteArray.extract_append_eq_left (by simp [appendLE_size])

private theorem appendPool_work (out : ByteArray) (pool : PoolSummary) (fits : 144 ≤ out.size) :
    (appendPool out pool).extract 112 144 = out.extract 112 144 := by
  rw [appendPool_prefix, ByteArray.extract_append,
    Nat.sub_eq_zero_of_le fits, Nat.sub_eq_zero_of_le (Nat.le_trans (by decide : 112 ≤ 144) fits)]
  simp

end NodeWire

open NodeWire

/-- A successful read establishes both canonical bytes and the exact cursor extent. -/
theorem readNode_sound {format : Format} {cursor next : Cursor} {node : Node}
    (h : readNode format cursor = .ok (node, next)) :
    Node.Fits format node ∧ cursor.Consumes next (sourceBytes format node).size ∧
      cursor.bytes.extract cursor.position next.position = sourceBytes format node :=
  (readNodeLaw format).sound h

/-- The node round-trips between any existing prefix and suffix, without
consuming a cache entry's padding. -/
theorem readNode_sourceBytes (format : Format) (node : Node) (before after : ByteArray)
    (fits : Node.Fits format node) :
    let bytes := before ++ sourceBytes format node ++ after
    let cursor : Cursor := ⟨bytes, before.size, bytes.size⟩
    readNode format cursor = .ok (node, cursor.advance (sourceBytes format node).size) :=
  (readNodeLaw format).complete before after node fits

/-- Every version writes the work field in bytes 112–143, in little-endian order. -/
theorem sourceBytes_work (format : Format) (node : Node) :
    (sourceBytes format node).extract 112 144 = appendLE ByteArray.empty 32 node.work := by
  have capacityEmpty (n : Nat) : ByteArray.emptyWithCapacity n = ByteArray.empty := rfl
  cases format <;> cases ho : node.orchard <;> cases hi : node.ironwood <;>
    simp only [sourceBytes, ho, hi, Option.elim, capacityEmpty] <;>
    (repeat rw [appendPool_work _ _ (by simp [appendBase_size, appendPool_size] <;> omega)]) <;>
    exact appendBase_work node

/-- The on-wire parent work is the low 256 bits of the sum of child work. -/
theorem sourceParent_work_bytes (format : Format) (left right : Node) (digest : Hash32) :
    (sourceBytes format (sourceParent left right digest)).extract 112 144 =
      appendLE ByteArray.empty 32 ((left.work + right.work) % (2 ^ 256)) :=
  sourceBytes_work format (sourceParent left right digest)

/-- The three mandatory CompactSize fields and one per extension determine
all variability in the node's serialized width. -/
theorem sourceBytes_width {format : Format} {node : Node} (fits : Node.Fits format node) :
    format.nodeMinBytes ≤ (sourceBytes format node).size ∧
      (sourceBytes format node).size ≤ format.nodeMaxBytes := by
  have fmin := compactSizeWidth_positive node.firstHeight
  have lmin := compactSizeWidth_positive node.lastHeight
  have smin := compactSizeWidth_positive node.sapling.txCount
  have fmax := compact_width_le node.firstHeight
  have lmax := compact_width_le node.lastHeight
  have smax := compact_width_le node.sapling.txCount
  have pools : format.poolsFit node.orchard node.ironwood := fits.2.2.2.2.2.2.2.2
  have emptySize (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := rfl
  cases format <;> cases ho : node.orchard <;> cases hi : node.ironwood <;>
    simp [Format.poolsFit, ho, hi] at pools
  · simp [sourceBytes, Format.nodeMinBytes, Format.nodeMaxBytes, appendBase_size, emptySize]
    omega
  · rename_i orchard
    have omin := compactSizeWidth_positive orchard.txCount
    have omax := compact_width_le orchard.txCount
    simp [sourceBytes, ho, Format.nodeMinBytes, Format.nodeMaxBytes, appendBase_size, appendPool_size, emptySize]
    omega
  · rename_i orchard ironwood
    have omin := compactSizeWidth_positive orchard.txCount
    have omax := compact_width_le orchard.txCount
    have imin := compactSizeWidth_positive ironwood.txCount
    have imax := compact_width_le ironwood.txCount
    simp [sourceBytes, ho, hi, Format.nodeMinBytes, Format.nodeMaxBytes, appendBase_size, appendPool_size, emptySize]
    omega

end Zcash.Commitments.History
