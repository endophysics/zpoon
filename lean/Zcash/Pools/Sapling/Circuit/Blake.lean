module

public import Zcash.Pools.Sapling.Circuit.BlakeSchedule
public import Zcash.Primitives.SaplingPRF.Proofs
import Std.Tactic.BVDecide

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS
open Zcash.Types
open Zcash.Primitives
open Blake2s256

/-- The SDK splits its 512 existing Booleans into sixteen low-bit-first words. -/
def inputWords (input : Vector Wire 512) : Words 16 :=
  Vector.ofFn fun i : Fin 16 => .wires <| Vector.ofFn fun j : Fin 32 =>
    input[32 * i.val + j.val]'(by omega)

def message (get : Lookup) (input : Vector Wire 512) : ByteArray :=
  let m := (inputWords input).read get
  ⟨(Vector.ofFn fun i : Fin 64 =>
    UInt8.ofBitVec (m[i.val / 4].extractLsb' (8 * (i.val % 4)) 8)).toArray⟩

@[simp] theorem message_size (get : Lookup) (input : Vector Wire 512) :
    (message get input).size = 64 := by simp [message, ByteArray.size]

private theorem input_bits (get : Lookup) (input : Vector Wire 512)
    (h : ∀ i : Fin 512, input[i].IsBit get) : (inputWords input).Bits get := by
  intro i
  simp only [inputWords, Fin.getElem_fin, Vector.getElem_ofFn, UInt32Ref.IsBitWord]
  intro j
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using h ⟨32 * i.val + j.val, by omega⟩

private theorem octets (w : BitVec 32) :
    (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8) = w := by
  bv_decide

private theorem block_message (get : Lookup) (input : Vector Wire 512) :
    Model.block (message get input) 0 = (inputWords input).read get := by
  let m := (inputWords input).read get
  have byte (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 4) :
      (Model.padded (message get input) (4 * i + j)).toBitVec = m[i].extractLsb' (8 * j) 8 := by
    have bound : 4 * i + j < 64 := by omega
    have quot : (4 * i + j) / 4 = i := by omega
    have rem : (4 * i + j) % 4 = j := by omega
    simp [Model.padded, message, getElem?_pos, bound, quot, rem, m]
  apply Vector.ext
  intro i hi
  simp only [Model.block, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, Model.word]
  rw [byte i hi 3 (by decide), byte i hi 2 (by decide), byte i hi 1 (by decide), byte i hi 0 (by decide)]
  exact octets m[i]

def workInitial (p : Personalization) : Vector (BitVec 32) 16 :=
  let t : BitVec 64 := 64
  let v := Model.initial p ++ Compression.IV.map UInt32.toBitVec
  let v := v.set 12 (v[12] ^^^ t.setWidth 32)
  let v := v.set 13 (v[13] ^^^ (t >>> 32).setWidth 32)
  v.set 14 (~~~v[14])

def roundsProg (p : Personalization) (input : Vector Wire 512) : Program (Words 16) :=
  rounds (inputWords input) ((workInitial p).map .constant) 10

def feedProg (p : Personalization) (v : Words 16) : Program (Words 8) :=
  feed ((Model.initial p).map .constant) v

structure Block where
  rows : List Constraint
  output : Words 8
  nextAux : Nat

def Block.ofRuns (rounds : Run (Words 16)) (feed : Run (Words 8)) : Block :=
  ⟨render [] rounds.actions ++ render [] feed.actions, feed.output, feed.nextAux⟩

/-- Compare the exact ordered coefficient triples, not names, counts, or
    values observed on one witness. -/
def Block.Matches (b : Block) (s : System) (row : Nat) : Prop :=
  ((s.rows.drop row).take b.rows.length) = b.rows

instance (b : Block) (s : System) (row : Nat) : Decidable (b.Matches s row) :=
  inferInstanceAs (Decidable (_ = _))

def Block.digest (b : Block) (get : Lookup) : Digest := Model.output (b.output.read get)

/-- The 256 Boolean outputs, in the same little-endian bit order as Bellman
    hands to IVK truncation and nullifier multipacking. -/
def Block.digestBits (b : Block) (get : Lookup) : BitVec 256 :=
  Hash32.ofWireBytes32 (b.digest get).val (b.digest get).property

/-- Raw variable identity and the `Boolean::Not` flag at one output position. -/
def Block.outputWire (b : Block) (i : Fin 256) : Option Wire :=
  match b.output[i.val / 32]'(by omega) with
  | .constant _ => none
  | .wires w => some (w[i.val % 32]'(Nat.mod_lt _ (by decide)))

private theorem constants_bits (get : Lookup) (v : Vector (BitVec 32) n) :
    Words.Bits get (v.map UInt32Ref.constant) := by
  intro i
  simp [UInt32Ref.IsBitWord]

@[simp] private theorem constants_read (get : Lookup) (v : Vector (BitVec 32) n) :
    Words.read get (v.map UInt32Ref.constant) = v := by
  simp [Words.read, Vector.map_map, Function.comp_def, UInt32Ref.read]

private theorem hash64 (p : Personalization) (msg : ByteArray) (h : msg.size = 64) :
    Model.hash p msg = Model.output
      (Vector.ofFn fun i : Fin 8 =>
        let v := Compression.Spec.rounds (Model.block msg 0) (workInitial p) 10
        (Model.initial p)[i] ^^^ v[i] ^^^ v[i.val + 8]) := by
  simp only [Model.hash, h, show Model.blockCount 64 - 1 = 0 from rfl, Model.fullBlocks]
  rfl

theorem stages_sound (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (get : Lookup) (hOne : get one = 1) (hBits : ∀ i : Fin 512, input[i].IsBit get)
    (r : Run (Words 16)) (f : Run (Words 8))
    (hr : (roundsProg p input).run start = r)
    (hf : (feedProg p r.output).run r.nextAux = f)
    (holds : ∀ row ∈ (Block.ofRuns r f).rows, row.Holds get) :
    (Block.ofRuns r f).output.Bits get ∧
      (Block.ofRuns r f).digest get = Model.hash p (message get input) := by
  have verified (strict : Bool) := rounds_verified get strict (inputWords input)
    ((workInitial p).map .constant) 10 (input_bits get input hBits) (constants_bits get (workInitial p))
  have roundRows : ∀ row ∈ render [] ((roundsProg p input).run start).actions, row.Holds get := by
    rw [hr]
    exact fun row hm => holds row (List.mem_append_left _ hm)
  have hRound := (roundsProg p input).run_rendered start get hOne _ _ (verified false) (verified true) roundRows
  rw [hr] at hRound
  have hFeed (strict : Bool) := feed_verified get strict ((Model.initial p).map .constant) r.output
    (constants_bits get (Model.initial p)) hRound.1
  have feedRows : ∀ row ∈ render [] ((feedProg p r.output).run r.nextAux).actions, row.Holds get := by
    rw [hf]
    exact fun row hm => holds row (List.mem_append_right _ hm)
  have hOut := (feedProg p r.output).run_rendered r.nextAux get hOne _ _ (hFeed false) (hFeed true) feedRows
  rw [hf] at hOut
  refine ⟨hOut.1, ?_⟩
  change Model.output (f.output.read get) = _
  rw [hOut.2 rfl, hash64 p _ (message_size get input), block_message]
  have rv := hRound.2 rfl
  simp only [constants_read] at rv
  congr 1
  apply Vector.ext
  intro i hi
  have readAt (k : Nat) (hk : k < 16) :
      r.output[k].read get = (r.output.read get)[k] :=
    (Words.read_get get r.output ⟨k, hk⟩).symm
  have hc : ((Model.initial p).map UInt32Ref.constant)[i].read get = (Model.initial p)[i] := by
    rw [Vector.getElem_map]
    rfl
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, hc, readAt, rv]

structure Compiled (p : Personalization) (input : Vector Wire 512) where
  block : Block
  sound : ∀ (get : Lookup), get one = 1 → (∀ i : Fin 512, input[i].IsBit get) →
    (∀ row ∈ block.rows, row.Holds get) →
    block.output.Bits get ∧ block.digest get = Model.hash p (message get input)

/-- Deterministic symbolic replay for one full, final 64-byte block. The MultiEq
    flush at the end of mixing precedes the final feed-forward allocation. -/
def compileCertified (p : Personalization) (start : Nat) (input : Vector Wire 512) : Compiled p input :=
  let r := (roundsProg p input).run start
  let f := (feedProg p r.output).run r.nextAux
  ⟨Block.ofRuns r f, fun get hOne hBits => stages_sound p start input get hOne hBits r f (Eq.refl r) (Eq.refl f)⟩

def compile (p : Personalization) (start : Nat) (input : Vector Wire 512) : Block :=
  (compileCertified p start input).block

/-- Soundness against arbitrary Fr assignments satisfying the compiled rows
    and the Boolean representation domain at the two input ports. -/
theorem compile_sound_rows (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (get : Lookup) (hOne : get one = 1) (hBits : ∀ i : Fin 512, input[i].IsBit get)
    (holds : ∀ row ∈ (compile p start input).rows, row.Holds get) :
    (compile p start input).output.Bits get ∧
      (compile p start input).digest get = Model.hash p (message get input) :=
  (compileCertified p start input).sound get hOne hBits holds

theorem compile_sound (p : Personalization) (start : Nat) (input : Vector Wire 512)
    (s : System) (row : Nat) (assignment : Assignment) (h : Satisfied s assignment)
    (atRows : (compile p start input).Matches s row)
    (hBits : ∀ i : Fin 512, input[i].IsBit assignment.get) :
    (compile p start input).output.Bits assignment.get ∧
      (compile p start input).digest assignment.get = Model.hash p (message assignment.get input) := by
  have hOne : assignment.get one = 1 := by
    simp [Assignment.get, one, h.2.1.2.2]
  apply compile_sound_rows p start input _ hOne hBits
  intro r hr
  rw [← atRows] at hr
  exact h.2.2 r (List.mem_of_mem_drop (List.mem_of_mem_take hr))

/-- Preserve all 32 nullifier bytes, in `(nk,rho)` order. -/
theorem nullifier (start : Nat) (input : Vector Wire 512) (get : Lookup)
    (nk rho : Digest) (ports : message get input = SaplingPRF.Spec.message nk rho)
    (hOne : get one = 1) (hBits : ∀ i : Fin 512, input[i].IsBit get)
    (holds : ∀ row ∈ (compile SaplingPRF.nfPersonalization start input).rows, row.Holds get) :
    (compile SaplingPRF.nfPersonalization start input).digest get = SaplingPRF.Spec.prfNf nk rho := by
  rw [(compile_sound_rows SaplingPRF.nfPersonalization start input get hOne hBits holds).2, ports]
  rfl

private theorem Block.lowIvk (b : Block) (get : Lookup) :
    (b.digestBits get).setWidth 251 = BitVec.ofFin (SaplingPRF.truncateIvk (b.digest get)) := rfl

/-- Exactly the low 251 bits drive `pk_d`; the five upper digest bits are
    still constrained, but are not part of this scalar. -/
theorem ivk (start : Nat) (input : Vector Wire 512) (get : Lookup)
    (ak nk : Digest) (ports : message get input = SaplingPRF.Spec.message ak nk)
    (hOne : get one = 1) (hBits : ∀ i : Fin 512, input[i].IsBit get)
    (holds : ∀ row ∈ (compile SaplingPRF.ivkPersonalization start input).rows, row.Holds get) :
    ((compile SaplingPRF.ivkPersonalization start input).digestBits get).setWidth 251 =
      BitVec.ofFin (SaplingPRF.Spec.crhIvk ak nk) := by
  have h := (compile_sound_rows SaplingPRF.ivkPersonalization start input get hOne hBits holds).2
  rw [ports] at h
  have low := congrArg (fun d : Digest => SaplingPRF.truncateIvk d) h
  rw [Block.lowIvk]
  apply congrArg BitVec.ofFin
  refine low.trans ?_
  apply Fin.ext
  exact SaplingPRF.truncateIvk_val _

end Zcash.Pools.Sapling.Circuit.Blake
