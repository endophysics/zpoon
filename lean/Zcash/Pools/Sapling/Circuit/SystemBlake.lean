module

public import Zcash.Pools.Sapling.Circuit.SystemStrictRange
public import Zcash.Pools.Sapling.Circuit.BlakeBits
public import Zcash.Pools.Sapling.Circuit.BlakeSpend

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System

open R1CS
open Blake (Wire)
open Zcash.Primitives

/-- The SDK splits its little-endian nullifier bits into 254- and 2-bit
    limbs. Each complemented Boolean contributes both literal terms in
    source order, not a normalized/coalesced coefficient. -/
def selectOutput (b : Blake.Block) (offset width : Nat) (within : offset + width ≤ 256) :
    Option (Vector Wire width) :=
  let port (i : Fin width) := b.outputWire ⟨offset + i.val, by omega⟩
  if h : ∀ i, (port i).isSome then some (Vector.ofFn fun i => (port i).get (h i)) else none

theorem selectOutput_get (b : Blake.Block) (offset width : Nat) (within : offset + width ≤ 256)
    (w : Vector Wire width) (hw : selectOutput b offset width within = some w) (i : Fin width) :
    b.outputWire ⟨offset + i.val, by omega⟩ = some w[i] := by
  unfold selectOutput at hw
  dsimp only at hw
  split at hw
  · have he := Option.some.inj hw
    rw [← he, Fin.getElem_fin, Vector.getElem_ofFn]
    exact (Option.some_get _).symm
  · simp only [reduceCtorEq] at hw

theorem outputWire_boolean (b : Blake.Block) (σ : Var → Fr) (i : Fin 256) (w : Wire)
    (h : b.outputWire i = some w) (hb : b.output.Bits σ) : w.IsBit σ := by
  have hs := hb ⟨i.val / 32, by omega⟩
  simp only [Fin.getElem_fin] at hs
  unfold Blake.Block.outputWire at h
  cases e : b.output[i.val / 32]'(by omega) with
  | constant => simp only [e, reduceCtorEq] at h
  | wires x =>
    simp only [e, Option.some.injEq] at h
    simp only [e, Blake.UInt32Ref.IsBitWord] at hs
    exact h ▸ hs ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩

theorem selectOutput_word (b : Blake.Block) (offset width : Nat) (within : offset + width ≤ 256)
    (w : Vector Wire width) (hw : selectOutput b offset width within = some w) (σ : Var → Fr) :
    Blake.readWires σ w = (b.digestBits σ).extractLsb' offset width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Blake.readWires_get σ w ⟨i, hi⟩, BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  exact (b.digestBits_wire σ ⟨offset + i, by omega⟩ _ (selectOutput_get b offset width within w hw ⟨i, hi⟩)).symm

def packOutput (slot : Nat) (w : Vector Wire n) : Constraint :=
  ⟨Blake.wiresLC w, GadgetRows.wire (.primary 0), GadgetRows.wire (.primary slot)⟩

theorem packOutput_holds (slot : Nat) (w : Vector Wire n) (σ : Var → Fr)
    (h1 : σ (.primary 0) = 1) (hw : ∀ i : Fin n, w[i].IsBit σ) :
    (packOutput slot w).Holds σ ↔ σ (.primary slot) = ((Blake.readWires σ w).toNat : Fr) := by
  simp [packOutput, Constraint.Holds, Blake.eval_wiresLC σ h1 w hw, h1, eq_comm]

def ivkFragment : RowFragment := ⟨Blake.Spend.ivkStartRow, Blake.Spend.ivkBlock.rows⟩
def nfFragment : RowFragment := ⟨Blake.Spend.nfStartRow, Blake.Spend.nfBlock.rows⟩

def packFragment (lo : Option (Vector Wire 254)) (hi : Option (Vector Wire 2)) : Option RowFragment := do
  let low ← lo
  let high ← hi
  pure ⟨98775, [packOutput 6 low, packOutput 7 high]⟩

def nfPackFragment : Option RowFragment :=
  packFragment (selectOutput Blake.Spend.nfBlock 0 254 (by decide))
    (selectOutput Blake.Spend.nfBlock 254 2 (by decide))

def blakeFragments : Option (List RowFragment) := do
  let pack ← nfPackFragment
  pure [ivkFragment, nfFragment, pack]

def reprPorts (ports : Vector Wire n) : List Var := ports.toList.map (·.var)

def checkPack (s : R1CS.System) (lo : Option (Vector Wire 254)) (hi : Option (Vector Wire 2)) : Bool :=
  match packFragment lo hi with
  | none => false
  | some fragment => fragment.check s

def checkNullifierPack (s : R1CS.System) : Bool :=
  checkPack s (selectOutput Blake.Spend.nfBlock 0 254 (by decide))
    (selectOutput Blake.Spend.nfBlock 254 2 (by decide))

theorem checkPack_data (s : R1CS.System) (lo : Option (Vector Wire 254)) (hi : Option (Vector Wire 2))
    (h : checkPack s lo hi = true) :
    ∃ low high, lo = some low ∧ hi = some high ∧
      (RowFragment.mk 98775 [packOutput 6 low, packOutput 7 high]).check s = true := by
  cases lo with
  | none => exact Bool.noConfusion h
  | some low =>
    cases hi with
    | none => exact Bool.noConfusion h
    | some high => exact ⟨low, high, rfl, rfl, h⟩

def checkPrfInputs (s : R1CS.System) : Bool :=
  Strict.akSite.checkPorts s (reprPorts Blake.Spend.akPorts) &&
  Strict.nkSite.checkPorts s (reprPorts Blake.Spend.nkPorts) &&
  Strict.rhoSite.checkPorts s (reprPorts Blake.Spend.rhoPorts)

theorem checked_reprBits (site : Strict.ReprSite) (s : R1CS.System) (a : Assignment)
    (h : Satisfied s a) (ports : Vector Wire n) (hc : site.checkPorts s (reprPorts ports) = true) :
    ∀ i : Fin n, ports[i].IsBit a.get := by
  intro i
  have hm : ports[i].var ∈ reprPorts ports := by
    apply List.mem_map.mpr
    exact ⟨ports[i], by simp, rfl⟩
  exact (site.ports_boolean s a h _ hc _ hm).symm

theorem checked_appendBits (a : Assignment) (x : Vector Wire m) (y : Vector Wire n)
    (hx : ∀ i : Fin m, x[i].IsBit a.get) (hy : ∀ i : Fin n, y[i].IsBit a.get) :
    ∀ i : Fin (m + n), (x ++ y)[i].IsBit a.get := by
  intro i
  by_cases hi : i.val < m
  · simpa only [Fin.getElem_fin, Vector.getElem_append_left hi] using hx ⟨i.val, hi⟩
  · have hb : i.val - m < n := by omega
    simpa only [Fin.getElem_fin, Vector.getElem_append_right i.isLt (Nat.le_of_not_gt hi)] using
      hy ⟨i.val - m, hb⟩

/-- The selected CRH and PRF submatrices compute Blake2s on exactly the
    checked representation-wire vectors. Integer canonicity of those point
    representatives is a separate strict-unpacking interpretation step. -/
theorem capture_prf_rows (artifact : Artifact.Validated .spend) (assignment : Assignment)
    (h : Satisfied artifact.system assignment) (hi : checkPrfInputs artifact.system = true)
    (ivk : ivkFragment.check artifact.system = true) (nf : nfFragment.check artifact.system = true) :
    (Blake.Spend.ivkBlock.output.Bits assignment.get ∧
      Blake.Spend.ivkBlock.digest assignment.get = Blake2s256.Model.hash SaplingPRF.ivkPersonalization
        (Blake.message assignment.get Blake.Spend.ivkInput)) ∧
    (Blake.Spend.nfBlock.output.Bits assignment.get ∧
      Blake.Spend.nfBlock.digest assignment.get = Blake2s256.Model.hash SaplingPRF.nfPersonalization
        (Blake.message assignment.get Blake.Spend.nfInput)) := by
  simp only [checkPrfInputs, Bool.and_eq_true] at hi
  have ha := checked_reprBits Strict.akSite _ _ h Blake.Spend.akPorts hi.1.1
  have hn := checked_reprBits Strict.nkSite _ _ h Blake.Spend.nkPorts hi.1.2
  have hr := checked_reprBits Strict.rhoSite _ _ h Blake.Spend.rhoPorts hi.2
  exact ⟨Blake.compile_sound_rows _ _ _ _ (get_one h)
      (checked_appendBits _ _ _ ha hn) (ivkFragment.holds _ _ h ivk),
    Blake.compile_sound_rows _ _ _ _ (get_one h)
      (checked_appendBits _ _ _ hn hr) (nfFragment.holds _ _ h nf)⟩

theorem packOutput_value (slot : Nat) (w : Vector Wire n) (σ : Var → Fr)
    (h1 : σ (.primary 0) = 1) (hw : ∀ i : Fin n, w[i].IsBit σ)
    (bound : 2^n ≤ Statement.jubjubQ) (h : (packOutput slot w).Holds σ) :
    (σ (.primary slot)).val = (Blake.readWires σ w).toNat := by
  rw [(packOutput_holds slot w σ h1 hw).mp h,
    ZMod.val_natCast_of_lt ((Blake.readWires σ w).isLt.trans_le bound)]

theorem extractLsb_value (x : BitVec n) (offset width : Nat) :
    (x.extractLsb' offset width).toNat = (x.toNat / 2^offset) % 2^width := by
  change (BitVec.ofNat width (x.toNat >>> offset)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-- The selected multipack rows bind precisely the low 254 and high 2
    numeric digest bits, including the correct polarity of every Boolean. -/
theorem capture_nullifier_limbs (artifact : Artifact.Validated .spend) (a : Assignment)
    (h : Satisfied artifact.system a) (hc : checkNullifierPack artifact.system = true)
    (bits : Blake.Spend.nfBlock.output.Bits a.get) :
    (a.get (.primary 6)).val = (Blake.Spend.nfBlock.digestBits a.get).toNat % 2^254 ∧
    (a.get (.primary 7)).val = (Blake.Spend.nfBlock.digestBits a.get).toNat / 2^254 := by
  let b := Blake.Spend.nfBlock
  have value : ∀ off len (bounded : off + len ≤ 256) (w : Vector Wire len) (slot : Nat),
      selectOutput b off len bounded = some w → 2^len ≤ Statement.jubjubQ →
      (packOutput slot w).Holds a.get →
        (a.get (.primary slot)).val = ((b.digestBits a.get).toNat / 2^off) % 2^len := by
    intro off len bounded w slot hw bound holds
    rw [packOutput_value slot w a.get (get_one h) _ bound holds,
      selectOutput_word b off len bounded w hw, extractLsb_value]
    exact fun i => outputWire_boolean b a.get _ _ (selectOutput_get b off len bounded w hw i) bits
  obtain ⟨lo, hi, hlo, hhi, hm⟩ :=
    checkPack_data artifact.system (selectOutput b 0 254 (by decide)) (selectOutput b 254 2 (by decide)) hc
  let f : RowFragment := ⟨98775, [packOutput 6 lo, packOutput 7 hi]⟩
  have rows := f.holds _ _ h hm
  have hlow := value 0 254 (by decide) lo 6 hlo (by decide) (rows _ (by simp [f]))
  have hhigh := value 254 2 (by decide) hi 7 hhi (by decide) (rows _ (by simp [f]))
  have hbound : (b.digestBits a.get).toNat / 2^254 < 2^2 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr ((b.digestBits a.get).isLt.trans_le (by decide))
  exact ⟨by simpa only [Nat.pow_zero, Nat.div_one] using hlow,
    by simpa only [Nat.mod_eq_of_lt hbound] using hhigh⟩

/-- The low 251 signed output wires are exactly the SDK IVK scalar word. -/
theorem ivk_output_word (w : Vector Wire 251)
    (hw : selectOutput Blake.Spend.ivkBlock 0 251 (by decide) = some w) (σ : Var → Fr) :
    Blake.readWires σ w = (Blake.Spend.ivkBlock.digestBits σ).setWidth 251 := by
  rw [selectOutput_word Blake.Spend.ivkBlock 0 251 (by decide) w hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

end Zcash.Pools.Sapling.Circuit.System
