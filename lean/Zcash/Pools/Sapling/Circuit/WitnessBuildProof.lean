module

public import Zcash.Pools.Sapling.Circuit.WitnessBuildCore

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction.Tape

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch WitnessInputs WitnessEdwards
open Zcash.Pools.Sapling.Circuit.System (RowFragment)

structure PointAt (s : Tape) (w : XY) (p : Affine) : Prop where
  x : Before s.next w.x
  y : Before s.next w.y
  reads : Reads s.get w p

theorem PointAt.extend {s t : Tape} {w : XY} {p : Affine} (h : PointAt s w p) (e : s.Extends t) :
    PointAt t w p := ⟨before_mono e.next_le h.x, before_mono e.next_le h.y, e.onPoint h.x h.y h.reads⟩

structure BitsAt (s : Tape) (ports : List Var) : Prop where
  before : ∀ v ∈ ports, Before s.next v
  boolean : ∀ v ∈ ports, bit (readBit (s.get v)) = s.get v

theorem BitsAt.extend {s t : Tape} {ports : List Var} (h : BitsAt s ports) (e : s.Extends t) :
    BitsAt t ports := ⟨fun v hv => before_mono e.next_le (h.before v hv),
      fun v hv => by rw [e.get_eq v (h.before v hv)]; exact h.boolean v hv⟩

theorem BitsAt.append {s : Tape} {xs ys : List Var} (hx : BitsAt s xs) (hy : BitsAt s ys) : BitsAt s (xs ++ ys) :=
  ⟨fun v h => (List.mem_append.mp h).elim (hx.before v) (hy.before v),
    fun v h => (List.mem_append.mp h).elim (hx.boolean v) (hy.boolean v)⟩

theorem BitsAt.reads_extend {s t : Tape} {ports : List Var} (h : BitsAt s ports) (e : s.Extends t) :
    ports.map (readBit ∘ t.get) = ports.map (readBit ∘ s.get) :=
  List.map_congr_left (fun v hv => congrArg readBit (e.get_eq v (h.before v hv)))

structure WordAt (s : Tape) (ports : Vector Var width) (x : BitVec width) : Prop where
  bits : BitsAt s ports.toList
  read : readWord s.get ports = x

theorem WordAt.extend {s t : Tape} {ports : Vector Var width} {x : BitVec width}
    (h : WordAt s ports x) (e : s.Extends t) : WordAt t ports x := by
  refine ⟨h.bits.extend e, ?_⟩
  unfold readWord
  rw [h.bits.reads_extend e]
  exact h.read

theorem one_of_primary {k : SaplingCircuitKind} {i : k.Inputs} {s : Tape}
    (h : s.publicInputs = k.primary i) : s.get one = 1 := by
  rw [primary_get h 0]
  cases k <;> rfl

@[simp] theorem word_next (s : Tape) (width n : Nat) : (s.word width n).next = s.next + width := by
  simp [word]

@[simp] theorem word_primary (s : Tape) (width n : Nat) : (s.word width n).publicInputs = s.publicInputs := rfl

theorem word_complete (s : Tape) (x : BitVec width) (row : Nat) (h1 : s.get one = 1) :
    let t := s.word width x.toNat
    let ws := auxSpan s.next width
    t.Checked [⟨row, ws.toList.map boolean⟩] ∧ WordAt t ws x := by
  let vals := wordValues width x.toNat
  have h : (s.word width x.toNat).get = overlay s.get s.next vals := get_push s vals
  refine ⟨Checked.single _ _ ?_ ?_, ⟨⟨?_,?_⟩,?_⟩⟩
  · rw [word_next]; exact wordValues_rows_before s.next width
  · rw [h]; exact wordValues_rows s.get s.next width x.toNat h1
  · rw [word_next]; exact fun v => wordValues_before s.next width
  · rw [h]; exact fun _ => wordValues_bit s.get s.next width x.toNat
  · rw [h]; exact wordValues_read s.get s.next x

theorem point_next (s : Tape) (p : Affine) : (s.checkedPoint p).next = s.next + 21 := by simp [checkedPoint]

theorem point_complete (s : Tape) (p : Affine) (row : Nat)
    (h1 : s.get one = 1) (hn : group.nonSmall (ofAffine p).val = true) :
    let t := s.checkedPoint p
    let w := adjacentPair s.next
    t.Checked [⟨row, checkedBaseRows w (s.next+2)⟩] ∧ PointAt t w p := by
  let s0 := s.push (pointValues p)
  let t := s.checkedPoint p
  let w := adjacentPair s.next
  have he : t.get = overlay s0.get (s.next+2) (checkedBaseValues p) := by
    change (s.push (pointValues p ++ checkedBaseValues p)).get = _
    rw [get_push, overlay_append, pointValues_size, get_push]
  have hl : Reads s0.get w p := by
    rw [show s0.get = overlay s.get s.next (pointValues p) from get_push ..]
    exact point_writes ..
  have hx : Before (s.next+2) w.x := by simp [w, adjacentPair]
  have hy : Before (s.next+2) w.y := by simp [w, adjacentPair]
  have ⟨r,b⟩ := checkedBaseValues_complete s0.get (s.next+2) w p h1 hl hx hy hn
  refine ⟨Checked.single _ _ ?_ ?_, ⟨?_,?_,?_⟩⟩
  · rw [point_next]; exact b
  · rw [he]; exact r
  · rw [point_next]; exact before_mono (by omega) hx
  · rw [point_next]; exact before_mono (by omega) hy
  · rw [he]; exact reads_preserved _ _ _ hx hy hl

@[simp] theorem addition_next (s : Tape) (p q : XY) : (s.addition p q).next = s.next + 6 := by simp [addition]

theorem addition_complete (s : Tape) (loc : AdditionRegion) (P Q : Affine)
    (h1 : s.get one = 1) (hidx : s.next = loc.aux) (hl : PointAt s loc.left P) (hr : PointAt s loc.right Q) :
    let t := s.addition loc.left loc.right
    t.Checked [⟨loc.row, loc.rows⟩] ∧ PointAt t loc.out (P+Q) := by
  let t := s.addition loc.left loc.right
  have he : t.get = overlay s.get loc.aux (addValues P Q) := by
    change (s.push (addFromPorts s.get loc.left loc.right)).get = _
    rw [get_push, hidx, addFromPorts_eq _ _ _ P Q hl.reads hr.reads]
  have lx := hidx ▸ hl.x
  have ly := hidx ▸ hl.y
  have rx := hidx ▸ hr.x
  have ry := hidx ▸ hr.y
  refine ⟨Checked.single _ _ ?_ ?_, ⟨?_,?_,?_⟩⟩
  · rw [addition_next, hidx]; exact add_before _ _ _ lx ly rx ry
  · rw [he]; exact add_rows _ _ _ _ _ _ h1 hl.reads hr.reads lx ly rx ry
  · simp [AdditionRegion.out, adjacentPair, hidx]
  · simp [AdditionRegion.out, adjacentPair, hidx]
  · rw [he]; exact add_writes ..

theorem bindPoint {s : Tape} (p w : XY) (P : Affine) (h1 : s.get one = 1)
    (hp : PointAt s p P) (hw : PointAt s w P) :
    Holds s.get [inputize p.x w.x, inputize p.y w.y] := by
  simp only [holds_cons, holds_nil, and_true, inputize_holds _ h1]
  exact ⟨hp.reads.1.trans hw.reads.1.symm, hp.reads.2.trans hw.reads.2.symm⟩

theorem bindPoint_before (s : Tape) (p w : XY) (px : Before s.next p.x) (py : Before s.next p.y)
    (wx : Before s.next w.x) (wy : Before s.next w.y) :
    RowsBefore s.next [inputize p.x w.x, inputize p.y w.y] := by simp [inputize, RowBefore, px, py, wx, wy]

theorem fixedWord_next (s : Tape) (r : FixedRegion width) :
    (s.fixedWord r).next = WitnessFixed.fixedEnd s.next (groupBits r.bits.toList) := by
  unfold fixedWord
  rw [next_push, WitnessFixed.fixedValues_size]

theorem fixedWord_complete (s : Tape) (r : FixedRegion width) (x : BitVec width)
    (h1 : s.get one = 1) (hidx : s.next = r.mulAux) (hne : r.bits.toList ≠ []) (hs : WordAt s r.bits x) :
    let t := s.fixedWord r
    t.Checked [fixedBody r] ∧ PointAt t r.out (x.toNat • r.base) := by
  let t := s.fixedWord r
  have he : t.get = overlay s.get r.mulAux (WitnessFixed.fixedValues s.get r.base (groupBits r.bits.toList)) := by
    change (s.push _).get = _
    rw [get_push, hidx]
  have b (v : Var) (hv : v ∈ r.bits.toList) : Before r.mulAux v := hidx ▸ hs.bits.before v hv
  have e : x.toNat = bitsNat (r.bits.toList.map (readBit ∘ s.get)) := by rw [← hs.read, readWord_toNat]
  have hgroup : groupBits r.bits.toList ≠ [] := by
    intro eq
    revert eq
    generalize h : r.bits.toList = ws at hne
    cases ws with
    | nil => contradiction
    | cons hd tl => cases tl with
      | nil => simp [groupBits]
      | cons hd' tl' => cases tl' <;> simp [groupBits]
  have ho := WitnessFixed.fixed_out_before r.mulAux (groupBits r.bits.toList) hgroup
  refine ⟨Checked.single _ _ ?_ ?_, ⟨?_,?_,?_⟩⟩
  · rw [fixedWord_next, hidx]; exact WitnessFixed.fixed_bits_before r.base r.mulAux r.bits.toList b
  · rw [he]; exact WitnessFixed.fixed_bits_rows s.get r.base r.mulAux r.bits.toList h1 hs.bits.boolean b
  · rw [fixedWord_next, hidx]; exact ho.1
  · rw [fixedWord_next, hidx]; exact ho.2
  · rw [he, e]; exact WitnessFixed.fixed_bits_reads s.get r.base r.mulAux r.bits.toList h1 hs.bits.boolean b hne

theorem variableWord_complete (s : Tape) (w : XY) (P : Affine) (b : Var) (bs : List Var)
    (inv : Var → Bool) (row : Nat) (h1 : s.get one = 1) (hp : PointAt s w P) (hb : BitsAt s (b :: bs)) :
    let t := s.variableWord P (b :: bs) inv
    let out := mulOut w s.next (b :: bs)
    t.Checked [⟨row, mulRows w s.next (b :: bs) inv⟩] ∧
      PointAt t out (bitsNat ((b :: bs).map (readSelect s.get inv)) • P) := by
  let t := s.variableWord P (b :: bs) inv
  have he : t.get = overlay s.get s.next (WitnessVariable.values P ((b :: bs).map (readSelect s.get inv))) := get_push ..
  have nn : t.next = s.next + 2 + 13 * bs.length := by
    simp only [t, variableWord, next_push, List.map_cons, WitnessVariable.values_size, List.length_map]
    omega
  obtain ⟨r, rb, point, px, py⟩ := WitnessVariable.complete s.get s.next w P b bs inv h1 hp.reads hb.boolean
    ⟨hp.x,hp.y,hb.before⟩
  exact ⟨Checked.single _ _ (nn ▸ rb) (he ▸ r), ⟨nn ▸ px, nn ▸ py, he ▸ point⟩⟩

structure ReprAt (s : Tape) (site : System.Strict.ReprSite) (ports : List Var) (p : Point) : Prop where
  bits : BitsAt s ports
  repr : ports.map (readBit ∘ s.get) = NoteTree.leBits 256 p.representation.toNat

theorem ReprAt.extend {s t : Tape} {site : System.Strict.ReprSite} {ports : List Var} {p : Point}
    (h : ReprAt s site ports p) (e : s.Extends t) : ReprAt t site ports p :=
  ⟨h.bits.extend e, (h.bits.reads_extend e).trans h.repr⟩

theorem reprPoint_complete (s : Tape) (site : System.Strict.ReprSite) (p : Affine)
    {u v : System.Strict.Block} {ports : List Var} (hidx : s.next = site.firstAux)
    (hCompile : site.compile = some (u,v)) (hPorts : site.ports = some ports)
    (hRange : site.checkRange = true) (h1 : s.get one = 1) (hp : PointAt s site.point p) :
    let t := s.reprPoint site
    t.Checked [⟨site.firstRow,u.rows ++ v.rows⟩] ∧ ReprAt t site ports (ofAffine p).val := by
  let t := s.reprPoint site
  have he : t.get = overlay s.get site.firstAux (site.witnessValues s.get) := by
    change (s.push _).get = _
    rw [get_push, hidx]
  have hn : t.next = site.firstAux + (site.witnessValues s.get).size := by simp [t, reprPoint, hidx]
  obtain ⟨_,r,rb,bits,read⟩ := site.witnessValues_spec s.get hCompile hPorts hRange h1 (hidx ▸ hp.x) (hidx ▸ hp.y)
  exact ⟨Checked.single _ _ (hn ▸ rb) (he ▸ r),
    ⟨⟨fun w hw => hn ▸ (bits w hw).2, fun w hw => he ▸ (bits w hw).1⟩, he ▸ hp.reads.point ▸ read⟩⟩

end Zcash.Pools.Sapling.Circuit.WitnessConstruction.Tape
