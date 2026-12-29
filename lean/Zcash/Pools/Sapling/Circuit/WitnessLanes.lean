module

public import Zcash.Pools.Sapling.Circuit.WitnessBuildProof

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch
open Zcash.Pools.Sapling.Circuit.System (RowFragment)
open Zcash.Primitives.Pedersen (pointSpec affine commitSpec)
open Zcash.Primitives.Pedersen.Protocol (noteBits noteRandomness noteCommit_refines segmentMeaning)

/-- The selected region for either circuit. The semantic value and randomness
    words use the same widths even though their global locations differ. -/
def valueRegion : SaplingCircuitKind → ValueRegion
  | .spend => spendValueRegion
  | .output => outputValueRegion

def valueStart : SaplingCircuitKind → Nat
  | .spend => 27812
  | .output => 0

def noteRegion : SaplingCircuitKind → NoteRegion
  | .spend => spendNoteRegion
  | .output => outputNoteRegion

def noteRandomizationStart : SaplingCircuitKind → Nat
  | .spend => 31605
  | .output => 6813

def valuePoint (v : UInt64) (rcv : ScalarBits) : Affine :=
  v.toNat • valueAffine + rcv.val • valueRandomnessAffine

theorem valuePoint_semantics (v : UInt64) (rcv : ScalarBits) :
    (ofAffine (valuePoint v rcv)).val = group.valueCommit v rcv := by
  have p := congrArg Subtype.val (ofAffine_toAffine ⟨group.valueBase,laws.valueBaseSubgroup.1⟩)
  have q := congrArg Subtype.val (ofAffine_toAffine ⟨group.randomnessBase,laws.randomnessBaseSubgroup.1⟩)
  change _ = Coordinates.add (group.scale _ group.valueBase) (group.scale _ group.randomnessBase)
  change (ofAffine valueAffine).val = group.valueBase at p
  change (ofAffine valueRandomnessAffine).val = group.randomnessBase at q
  rw [← p, ← q, ← nsmul_represented, ← nsmul_represented, add_refines, toAffine_ofAffine, toAffine_ofAffine]
  rfl

theorem notePoint_semantics (gd pk : Zcash.Types.Hash32) (v : UInt64) (rcm : ScalarBits) :
    (ofAffine (pointSpec (noteBits gd pk v) segmentMeaning + rcm.val • affine noteRandomness)).val =
      Concrete.primitives.noteCommit rcm gd pk v := by
  change _ = Zcash.Primitives.Pedersen.Protocol.noteCommit rcm gd pk v
  rw [noteCommit_refines, commitSpec]
  congr 2

namespace Tape

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

@[simp] theorem fixedWord_primary (s : Tape) (r : FixedRegion width) :
    (s.fixedWord r).publicInputs = s.publicInputs := primary_push s _
@[simp] theorem checkedPoint_primary (s : Tape) (p : Affine) :
    (s.checkedPoint p).publicInputs = s.publicInputs := primary_push s _
@[simp] theorem reprPoint_primary (s : Tape) (site : System.Strict.ReprSite) :
    (s.reprPoint site).publicInputs = s.publicInputs := primary_push s _
@[simp] theorem variableWord_primary (s : Tape) (p : Affine) (bits : List Var) (inv : Var → Bool) :
    (s.variableWord p bits inv).publicInputs = s.publicInputs := primary_push s _
@[simp] theorem pedersen_primary (s : Tape) (site : HashRegions.Site) :
    (s.pedersen site).publicInputs = s.publicInputs := primary_push s _
@[simp] theorem addition_primary (s : Tape) (p q : XY) : (s.addition p q).publicInputs = s.publicInputs :=
  primary_push s _
@[simp] theorem value_primary (s : Tape) (region : ValueRegion) (v : UInt64) (rcv : ScalarBits) :
    (s.value region v rcv).publicInputs = s.publicInputs := by
  simp only [value, addition_primary, fixedWord_primary, word_primary]
@[simp] theorem noteRandomization_primary (s : Tape) (region : NoteRegion) (rcm : ScalarBits) :
    (s.noteRandomization region rcm).publicInputs = s.publicInputs := by
  simp only [noteRandomization, addition_primary, fixedWord_primary, word_primary]

theorem word_extends (s : Tape) (width n : Nat) : s.Extends (s.word width n) := push_extends ..
theorem fixedWord_extends (s : Tape) (r : FixedRegion width) : s.Extends (s.fixedWord r) := push_extends ..
theorem checkedPoint_extends (s : Tape) (p : Affine) : s.Extends (s.checkedPoint p) := push_extends ..
theorem reprPoint_extends (s : Tape) (site : System.Strict.ReprSite) : s.Extends (s.reprPoint site) := push_extends ..
theorem variableWord_extends (s : Tape) (p : Affine) (bits : List Var) (inv : Var → Bool) :
    s.Extends (s.variableWord p bits inv) := push_extends ..
theorem pedersen_extends (s : Tape) (site : HashRegions.Site) : s.Extends (s.pedersen site) := push_extends ..
theorem addition_extends (s : Tape) (p q : XY) : s.Extends (s.addition p q) := push_extends ..

theorem value_extends (s : Tape) (region : ValueRegion) (v : UInt64) (rcv : ScalarBits) :
    s.Extends (s.value region v rcv) := by
  unfold value
  exact (word_extends ..).trans ((fixedWord_extends ..).trans ((word_extends ..).trans
    ((fixedWord_extends ..).trans (addition_extends ..))))

theorem noteRandomization_extends (s : Tape) (region : NoteRegion) (rcm : ScalarBits) :
    s.Extends (s.noteRandomization region rcm) := by
  unfold noteRandomization
  exact (word_extends ..).trans ((fixedWord_extends ..).trans (addition_extends ..))

private theorem word_nonempty (w : Vector Var width) (hw : 0 < width) : w.toList ≠ [] := by
  intro h
  have r := congrArg List.length h
  exact hw.ne' (by simpa using r)

theorem reprPoint_next (s : Tape) (site : System.Strict.ReprSite) {u v : System.Strict.Block}
    (hc : site.compile = some (u,v)) : (s.reprPoint site).next = s.next + 774 := by
  simp [reprPoint, site.witnessValues_size_eq_774 s.get hc]

theorem variableWord_next (s : Tape) (P : Affine) (b : Var) (bs : List Var) (inv : Var → Bool) :
    (s.variableWord P (b :: bs) inv).next = s.next + (2 + 13 * bs.length) := by
  simp [variableWord, WitnessVariable.values_size]

theorem pedersen_next (s : Tape) (site : HashRegions.Site) (hidx : s.next = site.firstAux) :
    (s.pedersen site).next = site.compiled.next := by
  rw [pedersen, next_push, hidx, site.witnessValues_next]

theorem pedersen_complete (s : Tape) (site : HashRegions.Site) (bits : BitVec width)
    (h1 : s.get one = 1) (hidx : s.next = site.firstAux)
    (hcount : 0 < Zcash.Primitives.Pedersen.segmentCount width) (hmax : Zcash.Primitives.Pedersen.segmentCount width ≤ 4)
    (hb : BitsAt s site.wires) (ho : site.compiled.out.x = site.out.x ∧ site.compiled.out.y = site.out.y)
    (hm : NoteTree.leBits width bits.toNat =
      NoteTree.leBits 6 site.personalization.toNat ++ site.wires.map (readBit ∘ s.get)) :
    let t := s.pedersen site
    t.Checked [site.fragment] ∧ PointAt t site.out (pointSpec bits segmentMeaning) := by
  let t := s.pedersen site
  have he : t.get = WitnessPatch.overlay s.get site.firstAux (site.witnessValues s.get) := by
    change (s.push _).get = _
    rw [get_push, hidx]
  have hn := pedersen_next s site hidx
  obtain ⟨r,b,pr,x,y⟩ := site.witnessValues_spec bits s.get h1 hcount hmax hb.boolean
    (fun v hv => hidx ▸ hb.before v hv) hm
  refine ⟨Checked.single _ _ (hn ▸ b) (he ▸ r), ⟨?_,?_,?_⟩⟩
  · rw [hn, ← ho.1]; exact x
  · rw [hn, ← ho.2]; exact y
  · unfold Reads at pr ⊢
    rw [he, ← ho.1, ← ho.2]
    exact pr

attribute [local irreducible] WitnessFixed.fixedValues fixedRows
  WitnessInputs.wordValues WitnessEdwards.addFromPorts

/-- Generic literal binding of the two public value-coordinate rows and all
    auxiliary rows, with the readback tied to the supplied words. -/
theorem value_complete (k : SaplingCircuitKind) (s : Tape) (v : UInt64) (rcv : ScalarBits)
    (h1 : s.get one = 1) (hidx : s.next = valueStart k)
    (pub : Reads s.get (valueRegion k).publicPoint (valuePoint v rcv)) :
    let r := valueRegion k
    let t := s.value r v rcv
    t.next = r.addAux + 6 ∧ t.Checked ([fixedBits r.value] ++ valueTail r) ∧
      WordAt t r.value.bits v.toBitVec ∧ WordAt t r.randomness.bits (BitVec.ofFin rcv) := by
  let r := valueRegion k
  let t1 := s.word 64 v.toNat
  let t2 := t1.fixedWord r.value
  let t3 := t2.word 252 rcv.val
  let t4 := t3.fixedWord r.randomness
  let t5 := t4.addition r.value.out r.randomness.out
  let loc : AdditionRegion := ⟨r.value.out,r.randomness.out,r.addRow,r.addAux⟩
  have vBits : auxSpan s.next 64 = r.value.bits := by rw [hidx]; cases k <;> rfl
  have nv : t1.next = r.value.mulAux := by rw [word_next, hidx]; cases k <;> rfl
  have nr : t2.next + 252 = r.randomness.mulAux := by
    rw [fixedWord_next, nv, WitnessFixed.fixedEnd_groupBits, Vector.length_toList]
    cases k <;> rfl
  have rb : auxSpan t2.next 252 = r.randomness.bits := by
    have e : t2.next = r.randomness.mulAux - 252 := by omega
    rw [e]; cases k <;> rfl
  have na : t4.next = r.addAux := by
    rw [fixedWord_next, word_next, nr, WitnessFixed.fixedEnd_groupBits, Vector.length_toList]
    cases k <;> rfl
  obtain ⟨vRow,vWord⟩ := word_complete s v.toBitVec r.value.bitRow h1
  rw [vBits] at vRow vWord
  obtain ⟨vRows, vPoint⟩ := fixedWord_complete t1 r.value v.toBitVec h1 nv (word_nonempty _ (by decide)) vWord
  obtain ⟨rRow,rWord⟩ := word_complete t2 (BitVec.ofFin rcv) r.randomness.bitRow h1
  rw [rb] at rRow rWord
  obtain ⟨rRows,rPoint⟩ := fixedWord_complete t3 r.randomness (BitVec.ofFin rcv) h1
    (by simpa only [t3, word_next] using nr) (word_nonempty _ (by decide)) rWord
  have e12 : t1.Extends t2 := fixedWord_extends ..
  have e23 : t2.Extends t3 := word_extends ..
  have e34 : t3.Extends t4 := fixedWord_extends ..
  have e45 : t4.Extends t5 := addition_extends ..
  obtain ⟨addRows0, vp⟩ := addition_complete t4 loc (v.toNat • r.value.base) (rcv.val • r.randomness.base)
    h1 na ((vPoint.extend e23).extend e34) rPoint
  have b1 : r.value.base = valueAffine := by cases k <;> rfl
  have b2 : r.randomness.base = valueRandomnessAffine := by cases k <;> rfl
  rw [b1,b2] at vp
  have e05 : s.Extends t5 := (word_extends s 64 v.toNat).trans (e12.trans (e23.trans (e34.trans e45)))
  have pRead : Reads t5.get r.publicPoint (valuePoint v rcv) := e05.onPoint trivial trivial pub
  have pAt : PointAt t5 r.publicPoint (valuePoint v rcv) := ⟨trivial,trivial,pRead⟩
  have pRows := bindPoint r.publicPoint loc.out (valuePoint v rcv) (s := t5) h1 pAt vp
  have pBefore := bindPoint_before t5 r.publicPoint loc.out pAt.x pAt.y vp.x vp.y
  have addLast : t5.Checked [⟨r.addRow,r.addRows⟩] := by
    have rb0 := addRows0.before ⟨loc.row,loc.rows⟩ (by simp)
    have rh0 := addRows0.holds ⟨loc.row,loc.rows⟩ (by simp)
    exact Checked.single _ _ ((rowsBefore_append ..).mpr ⟨rb0,pBefore⟩)
      ((holds_append ..).mpr ⟨rh0,pRows⟩)
  refine ⟨?_, ?_, vWord.extend (e12.trans (e23.trans (e34.trans e45))), rWord.extend (e34.trans e45)⟩
  · change t5.next = _
    rw [addition_next, na]
  · change t5.Checked ([fixedBits r.value] ++ valueTail r)
    have vRow' : t1.Checked [fixedBits r.value] := vRow
    have rRow' : t3.Checked [fixedBits r.randomness] := rRow
    have a1 := (vRow'.extend e12).append vRows
    have a2 := (a1.extend e23).append rRow'
    have a3 := (a2.extend e34).append rRows
    have a4 := (a3.extend e45).append addLast
    simpa only [valueTail, List.cons_append, List.nil_append] using a4

/-- Randomize the note-content result already on the exact commitment ports. -/
theorem noteRandomization_complete (k : SaplingCircuitKind) (s : Tape) (rcm : ScalarBits) (P : Affine)
    (h1 : s.get one = 1) (hidx : s.next = noteRandomizationStart k) (hc : PointAt s (noteRegion k).content P) :
    let r := noteRegion k
    let t := s.noteRandomization r rcm
    t.next = r.addAux + 6 ∧ t.Checked (noteTail r) ∧ WordAt t r.randomness.bits (BitVec.ofFin rcm) ∧
      PointAt t r.addition.out (P + rcm.val • affine noteRandomness) := by
  let r := noteRegion k
  let t1 := s.word 252 rcm.val
  let t2 := t1.fixedWord r.randomness
  let t3 := t2.addition r.content r.randomness.out
  have w : auxSpan s.next 252 = r.randomness.bits := by rw [hidx]; cases k <;> rfl
  have nr : t1.next = r.randomness.mulAux := by rw [word_next,hidx]; cases k <;> rfl
  have na : t2.next = r.addAux := by
    rw [fixedWord_next,nr,WitnessFixed.fixedEnd_groupBits,Vector.length_toList]
    cases k <;> rfl
  obtain ⟨rRow,rWord⟩ := word_complete s (BitVec.ofFin rcm) r.randomness.bitRow h1
  rw [w] at rRow rWord
  obtain ⟨rRows,rPoint⟩ := fixedWord_complete t1 r.randomness (BitVec.ofFin rcm) h1 nr
    (word_nonempty _ (by decide)) rWord
  have e01 : s.Extends t1 := word_extends ..
  have e12 : t1.Extends t2 := fixedWord_extends ..
  have e23 : t2.Extends t3 := addition_extends ..
  obtain ⟨aRows,aPoint⟩ := addition_complete t2 r.addition P (rcm.val • r.randomness.base) h1 na
    (hc.extend (e01.trans e12)) rPoint
  have b : r.randomness.base = affine noteRandomness := by cases k <;> rfl
  rw [b] at aPoint
  refine ⟨?_, ?_, rWord.extend (e12.trans e23), aPoint⟩
  · change t3.next = _
    rw [addition_next,na]
  · change t3.Checked (noteTail r)
    have rRow' : t1.Checked [fixedBits r.randomness] := rRow
    have a1 := (rRow'.extend e12).append rRows
    have a2 := (a1.extend e23).append aRows
    have row : r.addition.row = r.addRow := rfl
    simpa only [row,noteTail,List.cons_append,List.nil_append] using a2

end Tape
end Zcash.Pools.Sapling.Circuit.WitnessConstruction
