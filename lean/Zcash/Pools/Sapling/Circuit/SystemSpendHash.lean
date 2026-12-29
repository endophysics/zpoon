module

public import Zcash.Pools.Sapling.Circuit.SystemBlake
public import Zcash.Pools.Sapling.Circuit.SpendRows
public import Zcash.Pools.Sapling.Circuit.SpendKeyRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System

open R1CS Statement Zcash.Types
open Zcash.Primitives
open Zcash.Encoding.Fields (byteAt byteValue)

/-- Read an octet of the canonical point representation in SDK wire order. -/
theorem wire_octet_bit (x : Hash32) (i : Fin 32) (j : Fin 8) :
    (x.toWireBytes[i.val]'(by simp)).toBitVec.getLsbD j.val = x.getLsbD (8 * i.val + j.val) := by
  have h := congrArg (fun w : Hash32 => w.getLsbD (8 * i.val + j.val)) x.ofWireBytes32_toWireBytes
  have hi : 8 * i.val + j.val < 256 := by omega
  simp only [Hash32.ofWireBytes32, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] at h
  rw [Blake.littleEndian_bit _ 0 32 _ hi, Nat.zero_add,
    show (8 * i.val + j.val) / 8 = i.val by omega,
    show (8 * i.val + j.val) % 8 = j.val by omega] at h
  simp only [byteValue, byteAt, getElem?_pos (c := x.toWireBytes) i.val (by simp)] at h
  exact h

theorem byteArray_eq_of_bits {a b : ByteArray} (size : a.size = b.size)
    (each : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size),
      ∀ j < 8, (a[i]'ha).toBitVec.getLsbD j = (b[i]'hb).toBitVec.getLsbD j) : a = b :=
  ByteArray.ext_getElem size (fun i ha hb => UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq (each i ha hb)))

theorem byteArray_get_bit (bytes : ByteArray) (i j : Nat) (hi : i < bytes.size) :
    (bytes.data[i]?.getD 0).toBitVec.getLsbD j = (bytes[i]'hi).toBitVec.getLsbD j := by
  have hd : i < bytes.data.size := hi
  rw [getElem?_pos (c := bytes.data) i hd, Option.getD_some]
  rfl

theorem vector_append_get_right {a : Vector α m} {b : Vector α n} {i j : Nat}
    (hi : i < m + n) (hm : m ≤ i) (hj : j < n) (index : i - m = j) :
    (a ++ b)[i]'hi = b[j]'hj := by
  subst j
  exact Vector.getElem_append_right hi hm

theorem byteArray_append_get_right {a b : ByteArray} {i j : Nat} (hi : i < (a ++ b).size)
    (ha : a.size ≤ i) (hj : j < b.size) (index : i - a.size = j) :
    (a ++ b)[i]'hi = b[j]'hj := by
  subst j
  exact ByteArray.getElem_append_right ha

/-- Connect canonical signed point representations to the actual paired
    512-bit Blake message, preserving byte and bit order at the midpoint. -/
theorem message_of_ports (σ : Var → Fr) (l r : Vector Blake.Wire 256) (x y : Hash32)
    (hl : ∀ i : Fin 256, l[i].read σ = x.getLsbD i.val)
    (hr : ∀ i : Fin 256, r[i].read σ = y.getLsbD i.val) :
    Blake.message σ (l ++ r) = SaplingPRF.message x y := by
  let msg := Blake.message σ (l ++ r)
  let a := x.toWireBytes
  let b := y.toWireBytes
  have hs : msg.size = 64 := Blake.message_size _ _
  have ha : a.size = 32 := x.toWireBytes_size
  have hb : b.size = 32 := y.toWireBytes_size
  refine Eq.trans (byteArray_eq_of_bits (a := msg) (b := a ++ b) ?_ ?_) (SaplingPRF.message_eq x y).symm
  · rw [hs, ByteArray.size_append, ha, hb]
  intro i hi hy j hj
  have hi' : i < 64 := hs ▸ hi
  have he := Blake.message_octet_bit σ (l ++ r) ⟨i, hi'⟩ ⟨j, hj⟩
  refine (byteArray_get_bit msg i j hi).symm.trans (he.trans ?_)
  by_cases hin : i < 32
  · have hbit : 8 * i + j < 256 := by omega
    have hw := (Vector.getElem_append_left (xs := l) (ys := r) hbit)
    have hbyte := ByteArray.getElem_append_left (a := a) (b := b) (h := hy) (ha.symm ▸ hin)
    exact (congrArg (Blake.Wire.read σ) hw).trans ((hl ⟨8 * i + j, hbit⟩).trans
      ((wire_octet_bit x ⟨i, hin⟩ ⟨j, hj⟩).symm.trans (congrArg (fun z : UInt8 => z.toBitVec.getLsbD j) hbyte.symm)))
  · have hbit : 256 ≤ 8 * i + j := by omega
    have ht : 8 * i + j < 512 := by omega
    have hb' : 8 * (i - 32) + j < 256 := by omega
    have hoff : 8 * i + j - 256 = 8 * (i - 32) + j := by omega
    have hw' := vector_append_get_right (a := l) (b := r) ht hbit hb' hoff
    have hi2 : i - 32 < 32 := by omega
    have hA : a.size ≤ i := ha.symm ▸ Nat.le_of_not_gt hin
    have hB : i - 32 < b.size := hb.symm ▸ hi2
    have hsub : i - a.size = i - 32 := congrArg (i - ·) ha
    have hbyte' := byteArray_append_get_right (a := a) (b := b) hy hA hB hsub
    exact (congrArg (Blake.Wire.read σ) hw').trans ((hr ⟨8 * (i - 32) + j, hb'⟩).trans
      ((wire_octet_bit y ⟨i - 32, hi2⟩ ⟨j, hj⟩).symm.trans
        (congrArg (fun z : UInt8 => z.toBitVec.getLsbD j) hbyte'.symm)))

theorem canonical_port_read (site : Strict.ReprSite) (s : R1CS.System) (a : Assignment)
    (h : Satisfied s a) (ports : Vector Blake.Wire 256)
    (hc : site.checkPorts s (reprPorts ports) = true) (hr : site.checkRange = true)
    (hpol : ∀ i : Fin 256, ports[i].inverted = false) (i : Fin 256) :
    ports[i].read a.get = (site.point.read a.get).representation.getLsbD i.val := by
  have hb := site.reprBits_of_checked s a h (reprPorts ports) hc hr
  have hi := congrArg (fun xs : List Bool => xs[i.val]?) hb
  have hlen : i.val < ports.toList.length := by simp
  have hfn : i.val < (NoteTree.leBits 256 (site.point.read a.get).representation.toNat).length :=
    List.length_ofFn.symm ▸ i.isLt
  have hport : i.val < ((reprPorts ports).map (readBit ∘ a.get)).length := by simp [reprPorts]
  rw [List.getElem?_eq_getElem hport, List.getElem?_eq_getElem hfn, Option.some.injEq] at hi
  have hp := hpol i
  simp only [Fin.getElem_fin] at hp
  simpa only [reprPorts, List.getElem_map, Vector.getElem_toList, NoteTree.leBits, List.getElem_ofFn,
    Function.comp_apply, Blake.Wire.read, hp, Bool.xor_false, Fin.getElem_fin, BitVec.getLsbD] using hi

def checkPrfRanges : Bool :=
  Strict.akSite.checkRange && Strict.nkSite.checkRange && Strict.rhoSite.checkRange

theorem ivk_digest_rewrite (b : Blake.Block) (σ : Var → Fr) (ak nk : Hash32)
    (h : b.digest σ = Blake2s256.Model.hash SaplingPRF.ivkPersonalization (SaplingPRF.message ak nk)) :
    ((b.digestBits σ).setWidth 251).toFin = SaplingPRF.crhIvk ak nk := by
  exact congrArg SaplingPRF.truncateIvk (h.trans (Blake2s256.hash_eq_model _ _).symm)

theorem nf_digest_rewrite (b : Blake.Block) (σ : Var → Fr) (nk rho : Hash32)
    (h : b.digest σ = Blake2s256.Model.hash SaplingPRF.nfPersonalization (SaplingPRF.message nk rho)) :
    b.digestBits σ = SaplingPRF.prfNf nk rho := by
  exact congrArg (fun d : Blake2s256.Digest => Hash32.ofWireBytes32 d.val d.property)
    (h.trans (Blake2s256.hash_eq_model _ _).symm)

/-- The selected hash stages, now bound to the exact canonical point wires
    rather than an externally supplied byte preimage. -/
theorem capture_prf_meaning (artifact : Artifact.Validated .spend) (a : Assignment)
    (h : Satisfied artifact.system a) (ports : checkPrfInputs artifact.system = true)
    (ranges : checkPrfRanges = true) (ivk : ivkFragment.check artifact.system = true)
    (nf : nfFragment.check artifact.system = true) :
    let ak := (Strict.akSite.point.read a.get).representation
    let nk := (Strict.nkSite.point.read a.get).representation
    let rho := (Strict.rhoSite.point.read a.get).representation
    ((Blake.Spend.ivkBlock.digestBits a.get).setWidth 251).toFin = SaplingPRF.crhIvk ak nk ∧
      Blake.Spend.nfBlock.digestBits a.get = SaplingPRF.prfNf nk rho := by
  dsimp only
  have hprf := capture_prf_rows artifact a h ports ivk nf
  simp only [checkPrfInputs, checkPrfRanges, Bool.and_eq_true] at ports ranges
  have hca := canonical_port_read Strict.akSite _ _ h Blake.Spend.akPorts ports.1.1 ranges.1.1
    (fun i => by rw [Fin.getElem_fin, Blake.Spend.akPorts, Vector.getElem_map])
  have hcn := canonical_port_read Strict.nkSite _ _ h Blake.Spend.nkPorts ports.1.2 ranges.1.2
    (fun i => by rw [Fin.getElem_fin, Blake.Spend.nkPorts, Vector.getElem_map])
  have hcr := canonical_port_read Strict.rhoSite _ _ h Blake.Spend.rhoPorts ports.2 ranges.2
    (fun i => by rw [Fin.getElem_fin, Blake.Spend.rhoPorts, Vector.getElem_map])
  have hivk : Blake.message a.get Blake.Spend.ivkInput = SaplingPRF.message
      (Strict.akSite.point.read a.get).representation (Strict.nkSite.point.read a.get).representation :=
    message_of_ports _ _ _ _ _ hca hcn
  have hnf : Blake.message a.get Blake.Spend.nfInput = SaplingPRF.message
      (Strict.nkSite.point.read a.get).representation (Strict.rhoSite.point.read a.get).representation :=
    message_of_ports _ _ _ _ _ hcn hcr
  exact ⟨ivk_digest_rewrite Blake.Spend.ivkBlock a.get _ _
      (hprf.1.2.trans (congrArg (Blake2s256.Model.hash _) hivk)),
    nf_digest_rewrite Blake.Spend.nfBlock a.get _ _
      (hprf.2.2.trans (congrArg (Blake2s256.Model.hash _) hnf))⟩

def selectedIvkWires : Vector Blake.Wire 251 :=
  spendIvkBits.map fun v => ⟨v, spendIvkInverted v⟩

def checkOutputSelection (actual : Option (Vector Blake.Wire n)) (expected : Vector Blake.Wire n) : Bool :=
  decide (actual = some expected)

theorem checkOutputSelection_eq (actual : Option (Vector Blake.Wire n)) (expected : Vector Blake.Wire n)
    (h : checkOutputSelection actual expected = true) : actual = some expected :=
  of_decide_eq_true h

def checkIvkSelection : Bool :=
  checkOutputSelection (selectOutput Blake.Spend.ivkBlock 0 251 (by decide)) selectedIvkWires

def spendPrfMatches (s : R1CS.System) : Bool :=
  checkPrfInputs s && checkPrfRanges && ivkFragment.check s && nfFragment.check s &&
    checkNullifierPack s && checkIvkSelection

set_option maxRecDepth 4096 in
theorem selectedIvk_value (σ : Var → Fr) :
    Blake.readWires σ selectedIvkWires = BitVec.ofFin (spendIvkValue σ) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Blake.readWires_get σ selectedIvkWires ⟨i, hi⟩]
  change selectedIvkWires[i].read σ =
    (bitsNat (spendIvkBits.toList.map (GadgetRows.readSelect σ spendIvkInverted))).testBit i
  have hb : i < (spendIvkBits.toList.map (GadgetRows.readSelect σ spendIvkInverted)).length := by
    simpa using hi
  rw [Strict.bitsNat_bit, List.getElem?_eq_getElem hb]
  simp only [selectedIvkWires, Vector.getElem_map, List.getElem_map, Vector.getElem_toList,
    Option.getD_some, Blake.Wire.read, GadgetRows.readSelect]
  cases spendIvkInverted spendIvkBits[i] <;> cases readBit (σ spendIvkBits[i]) <;> rfl

/-- All three Spend hash-related readbacks consumed by the point/witness
    proof, including the exact low-251 selection and the two public limbs. -/
structure SpendPrfRead (a : Assignment) : Prop where
  ivkBoolean : ∀ b ∈ spendIvkBits.toList, bit (readBit (a.get b)) = a.get b
  ivkRead : spendIvkValue a.get = Concrete.primitives.crhIvk
    (spendLayout.authorizationKey.read a.get).representation
    (spendProofKeyRegion.out.read a.get).representation
  nfRead : BitVec.ofNat 256 ((a.get (.primary 6)).val + 2^254 * (a.get (.primary 7)).val) =
    Concrete.primitives.prfNf (spendProofKeyRegion.out.read a.get).representation
      (spendRhoAddition.out.read a.get).representation

theorem packed_digest_eq (digest : Hash32) (lo hi : Nat)
    (hl : lo = digest.toNat % 2^254) (hh : hi = digest.toNat / 2^254) :
    BitVec.ofNat 256 (lo + 2^254 * hi) = digest := by
  rw [hl, hh, Nat.mod_add_div]
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt digest.isLt

set_option maxRecDepth 4096 in
theorem capture_spend_prf (artifact : Artifact.Validated .spend) (a : Assignment)
    (h : Satisfied artifact.system a) (hc : spendPrfMatches artifact.system = true) :
    SpendPrfRead a := by
  simp only [spendPrfMatches, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ports, ranges⟩, ivk⟩, nf⟩, pack⟩, selection⟩ := hc
  have hRaw := capture_prf_rows artifact a h ports ivk nf
  have hMeaning := capture_prf_meaning artifact a h ports ranges ivk nf
  have hselect := checkOutputSelection_eq
    (selectOutput Blake.Spend.ivkBlock 0 251 (by decide)) selectedIvkWires selection
  have hIvk := (ivk_output_word selectedIvkWires hselect a.get).symm.trans (selectedIvk_value a.get)
  have hloHi := capture_nullifier_limbs artifact a h pack hRaw.2.1
  constructor
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < 251 := by simpa using hi
    have hbit := outputWire_boolean Blake.Spend.ivkBlock a.get _ _
      (selectOutput_get Blake.Spend.ivkBlock 0 251 (by decide) selectedIvkWires hselect ⟨i, hi'⟩) hRaw.1.1
    simpa only [selectedIvkWires, Blake.Wire.IsBit, Vector.getElem_toList, Fin.getElem_fin,
      Vector.getElem_map] using hbit.symm
  · have hIvk' : spendIvkValue a.get = ((Blake.Spend.ivkBlock.digestBits a.get).setWidth 251).toFin :=
      congrArg BitVec.toFin hIvk.symm
    exact hIvk'.trans hMeaning.1
  · exact (packed_digest_eq (Blake.Spend.nfBlock.digestBits a.get) _ _ hloHi.1 hloHi.2).trans hMeaning.2

end Zcash.Pools.Sapling.Circuit.System
