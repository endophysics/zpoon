module

public import Zcash.Pools.Sapling.Circuit.BlakeProducerTrace
public import Zcash.Pools.Sapling.Circuit.SystemSpendHash

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System

open R1CS Zcash.Types Zcash.Primitives

private theorem port_before_of_all (input : Vector Blake.Wire n) (start : Nat)
    (h : input.toList.all (fun w => decide (Blake.Before start w.var)) = true)
    (i : Fin n) : WitnessPatch.Before start input[i].var := by
  have hw : input[i] ∈ input.toList := by simp
  exact (of_decide_eq_true (List.all_eq_true.mp h _ hw) : Blake.Before start input[i].var)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ivkInputBefore (i : Fin 512) : WitnessPatch.Before 3579 Blake.Spend.ivkInput[i].var :=
  port_before_of_all Blake.Spend.ivkInput 3579 (by decide +kernel) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nfInputBefore (i : Fin 512) : WitnessPatch.Before 77678 Blake.Spend.nfInput[i].var :=
  port_before_of_all Blake.Spend.nfInput 77678 (by decide +kernel) i

theorem ivkValues_end (σ : Var → Fr) : 3579 + (ivkValues σ).size = Blake.Spend.ivkBlock.nextAux :=
  (Blake.compileValues_layout SaplingPRF.ivkPersonalization 3579 Blake.Spend.ivkInput ivkInputBefore σ).1

theorem nfValues_end (σ : Var → Fr) : 77678 + (nfValues σ).size = Blake.Spend.nfBlock.nextAux :=
  (Blake.compileValues_layout SaplingPRF.nfPersonalization 77678 Blake.Spend.nfInput nfInputBefore σ).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem ivkEnd : Blake.Spend.ivkBlock.nextAux = 24539 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem nfEnd : Blake.Spend.nfBlock.nextAux = 98638 := by decide +kernel

@[simp] theorem ivkValues_size (σ : Var → Fr) : (ivkValues σ).size = 20960 := by
  have h := (ivkValues_end σ).trans ivkEnd
  omega

@[simp] theorem nfValues_size (σ : Var → Fr) : (nfValues σ).size = 20960 := by
  have h := (nfValues_end σ).trans nfEnd
  omega

theorem ivkRowsBefore : WitnessPatch.RowsBefore 24539 ivkFragment.rows :=
  ivkEnd ▸ (Blake.compileValues_layout SaplingPRF.ivkPersonalization 3579 Blake.Spend.ivkInput
    ivkInputBefore (fun _ => 0)).2.1

theorem nfRowsBefore : WitnessPatch.RowsBefore 98638 nfFragment.rows :=
  nfEnd ▸ (Blake.compileValues_layout SaplingPRF.nfPersonalization 77678 Blake.Spend.nfInput
    nfInputBefore (fun _ => 0)).2.1

private theorem outputWire_before (b : Blake.Block) (n : Nat)
    (h : ∀ i : Fin 8, ∀ w ∈ b.output[i].wiresUsed, WitnessPatch.Before n w.var)
    (i : Fin 256) (w : Blake.Wire) (hw : b.outputWire i = some w) : WitnessPatch.Before n w.var := by
  have scope := h ⟨i.val / 32, by omega⟩
  simp only [Fin.getElem_fin] at scope
  unfold Blake.Block.outputWire at hw
  cases e : b.output[i.val / 32]'(by omega) with
  | constant => simp [e] at hw
  | wires x =>
    rw [e] at hw scope
    rw [← Option.some.inj hw]
    exact scope _ (by simp [Blake.UInt32Ref.wiresUsed])

theorem ivkOutputBefore (i : Fin 256) (w : Blake.Wire) (hw : Blake.Spend.ivkBlock.outputWire i = some w) :
    WitnessPatch.Before 24539 w.var :=
  outputWire_before _ _ (ivkEnd ▸ (Blake.compileValues_layout SaplingPRF.ivkPersonalization 3579 Blake.Spend.ivkInput
    ivkInputBefore (fun _ => 0)).2.2) i w hw

theorem nfOutputBefore (i : Fin 256) (w : Blake.Wire) (hw : Blake.Spend.nfBlock.outputWire i = some w) :
    WitnessPatch.Before 98638 w.var :=
  outputWire_before _ _ (nfEnd ▸ (Blake.compileValues_layout SaplingPRF.nfPersonalization 77678 Blake.Spend.nfInput
    nfInputBefore (fun _ => 0)).2.2) i w hw

theorem ivkValues_complete (σ : Var → Fr) (hOne : σ (.primary 0) = 1)
    (hBits : ∀ i : Fin 512, Blake.Spend.ivkInput[i].IsBit σ) :
    let τ := WitnessPatch.overlay σ 3579 (ivkValues σ)
    GadgetRows.Holds τ Blake.Spend.ivkBlock.rows ∧ Blake.Spend.ivkBlock.output.Bits τ ∧
      Blake.Spend.ivkBlock.digest τ = Blake2s256.Model.hash SaplingPRF.ivkPersonalization
        (Blake.message σ Blake.Spend.ivkInput) :=
  Blake.compileValues_complete SaplingPRF.ivkPersonalization 3579 Blake.Spend.ivkInput ivkInputBefore σ hOne hBits

theorem nfValues_complete (σ : Var → Fr) (hOne : σ (.primary 0) = 1)
    (hBits : ∀ i : Fin 512, Blake.Spend.nfInput[i].IsBit σ) :
    let τ := WitnessPatch.overlay σ 77678 (nfValues σ)
    GadgetRows.Holds τ Blake.Spend.nfBlock.rows ∧ Blake.Spend.nfBlock.output.Bits τ ∧
      Blake.Spend.nfBlock.digest τ = Blake2s256.Model.hash SaplingPRF.nfPersonalization
        (Blake.message σ Blake.Spend.nfInput) :=
  Blake.compileValues_complete SaplingPRF.nfPersonalization 77678 Blake.Spend.nfInput nfInputBefore σ hOne hBits

private theorem digest_overlay (b : Blake.Block) (σ : Var → Fr) (start : Nat) (values : Array Fr)
    (before : ∀ i : Fin 256, ∀ w, b.outputWire i = some w → WitnessPatch.Before start w.var) :
    b.digestBits (WitnessPatch.overlay σ start values) = b.digestBits σ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 256 := ⟨i, hi⟩
  change (b.digestBits (WitnessPatch.overlay σ start values)).getLsbD j.val = (b.digestBits σ).getLsbD j.val
  cases e : b.outputWire j with
  | some w =>
    rw [b.digestBits_wire _ _ _ e, b.digestBits_wire _ _ _ e]
    unfold Blake.Wire.read
    rw [WitnessPatch.overlay_before _ _ _ (before j w e)]
  | none =>
    rw [b.digestBits_get, b.digestBits_get]
    unfold Blake.Block.outputWire at e
    cases hx : b.output[i / 32]'(by omega) with
    | constant => simp only [Blake.UInt32Ref.read]
    | wires => simp [j, hx] at e

theorem ivkDigest_overlay (σ : Var → Fr) (start : Nat) (values : Array Fr) (h : 24539 ≤ start) :
    Blake.Spend.ivkBlock.digestBits (WitnessPatch.overlay σ start values) = Blake.Spend.ivkBlock.digestBits σ :=
  digest_overlay _ _ _ _ fun i w hw => WitnessPatch.before_mono h (ivkOutputBefore i w hw)

theorem nfDigest_overlay (σ : Var → Fr) (start : Nat) (values : Array Fr) (h : 98638 ≤ start) :
    Blake.Spend.nfBlock.digestBits (WitnessPatch.overlay σ start values) = Blake.Spend.nfBlock.digestBits σ :=
  digest_overlay _ _ _ _ fun i w hw => WitnessPatch.before_mono h (nfOutputBefore i w hw)

/-- Signed IVK selection readback from already-constructed hash rows, using
    the two incoming representation words in their original bit order. -/
theorem ivkValues_selected (σ : Var → Fr) (hOne : σ (.primary 0) = 1)
    (hBits : ∀ i : Fin 512, Blake.Spend.ivkInput[i].IsBit σ) (ak nk : Hash32)
    (hAk : ∀ i : Fin 256, Blake.Spend.akPorts[i].read σ = ak.getLsbD i.val)
    (hNk : ∀ i : Fin 256, Blake.Spend.nkPorts[i].read σ = nk.getLsbD i.val)
    (selection : checkIvkSelection = true) :
    let τ := WitnessPatch.overlay σ 3579 (ivkValues σ)
    (∀ i : Fin 251, selectedIvkWires[i].IsBit τ) ∧ spendIvkValue τ = SaplingPRF.crhIvk ak nk := by
  let τ := WitnessPatch.overlay σ 3579 (ivkValues σ)
  obtain ⟨_, bits, digest⟩ := ivkValues_complete σ hOne hBits
  have message := message_of_ports σ Blake.Spend.akPorts Blake.Spend.nkPorts ak nk hAk hNk
  have selected := checkOutputSelection_eq (selectOutput Blake.Spend.ivkBlock 0 251 (by decide)) selectedIvkWires selection
  refine ⟨fun i => outputWire_boolean _ _ _ _ (selectOutput_get _ _ _ _ _ selected i) bits, ?_⟩
  have he := (selectedIvk_value τ).symm.trans (ivk_output_word selectedIvkWires selected τ)
  exact (congrArg BitVec.toFin he).trans (ivk_digest_rewrite _ _ _ _ (digest.trans (congrArg (Blake2s256.Model.hash _) message)))

private theorem packFragment_data (low : Option (Vector Blake.Wire 254)) (high : Option (Vector Blake.Wire 2))
    {f : RowFragment} (hf : packFragment low high = some f) :
    ∃ (lo : Vector Blake.Wire 254) (hi : Vector Blake.Wire 2),
      low = some lo ∧ high = some hi ∧ f = ⟨98775, [packOutput 6 lo, packOutput 7 hi]⟩ := by
  cases low with
  | none => simp [packFragment] at hf
  | some lo =>
    cases high with
    | none => simp [packFragment] at hf
    | some hi => exact ⟨lo, hi, rfl, rfl, (Option.some.inj hf).symm⟩

private theorem nfPackFragment_data {f : RowFragment} (hf : nfPackFragment = some f) :
    ∃ (lo : Vector Blake.Wire 254) (hi : Vector Blake.Wire 2),
      selectOutput Blake.Spend.nfBlock 0 254 (by decide) = some lo ∧
      selectOutput Blake.Spend.nfBlock 254 2 (by decide) = some hi ∧ f = ⟨98775, [packOutput 6 lo, packOutput 7 hi]⟩ :=
  packFragment_data (selectOutput Blake.Spend.nfBlock 0 254 (by decide))
    (selectOutput Blake.Spend.nfBlock 254 2 (by decide)) hf

theorem nfPackRowsBefore {f : RowFragment} (hf : nfPackFragment = some f) :
    WitnessPatch.RowsBefore 98638 f.rows := by
  obtain ⟨lo, hi, hlo, hhi, rfl⟩ := nfPackFragment_data hf
  have pack {n off : Nat} (w : Vector Blake.Wire n) (bound : off + n ≤ 256) (slot : Nat)
      (hw : selectOutput Blake.Spend.nfBlock off n bound = some w) :
      WitnessPatch.RowBefore 98638 (packOutput slot w) :=
    ⟨Blake.wiresLC_before w (fun i => nfOutputBefore _ _ (selectOutput_get _ _ _ _ _ hw i)),
      by simp [packOutput, WitnessPatch.Before], by simp [packOutput, WitnessPatch.Before]⟩
  exact (WitnessPatch.rowsBefore_cons ..).mpr ⟨pack lo (by decide) 6 hlo,
    (WitnessPatch.rowsBefore_cons ..).mpr ⟨pack hi (by decide) 7 hhi, by simp⟩⟩

/-- The exact final two checked multipack rows require no new auxiliary
    values; the supplied primary limbs must already encode the full digest. -/
theorem nfPack_complete (σ : Var → Fr) (hOne : σ (.primary 0) = 1)
    (bits : Blake.Spend.nfBlock.output.Bits σ) (digest : Hash32)
    (hDigest : Blake.Spend.nfBlock.digestBits σ = digest)
    (pLo : σ (.primary 6) = ((digest.toNat % 2^254 : Nat) : Fr))
    (pHi : σ (.primary 7) = ((digest.toNat / 2^254 : Nat) : Fr))
    {f : RowFragment} (hf : nfPackFragment = some f) : GadgetRows.Holds σ f.rows := by
  obtain ⟨lo, hi, hlo, hhi, rfl⟩ := nfPackFragment_data hf
  have pack {n off : Nat} (w : Vector Blake.Wire n) (bound : off + n ≤ 256) (slot : Nat)
      (hw : selectOutput Blake.Spend.nfBlock off n bound = some w)
      (primary : σ (.primary slot) = (((digest.toNat / 2^off) % 2^n : Nat) : Fr)) :
      (packOutput slot w).Holds σ := by
    apply (packOutput_holds slot w σ hOne (fun i => outputWire_boolean _ _ _ _
      (selectOutput_get _ _ _ _ _ hw i) bits)).mpr
    rw [selectOutput_word _ _ _ _ _ hw, hDigest, extractLsb_value]
    exact primary
  have hbound : digest.toNat / 2^254 < 2^2 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (digest.isLt.trans_le (by decide))
  exact (GadgetRows.holds_cons ..).mpr ⟨pack (off := 0) lo (by decide) 6 hlo (by simpa using pLo),
    (GadgetRows.holds_single ..).mpr (pack (off := 254) hi (by decide) 7 hhi (by rw [Nat.mod_eq_of_lt hbound]; exact pHi))⟩

/-- Produce the nullifier hash region and discharge its actual checked
    multipacking from semantic primary inputs. -/
theorem nfPackValues_complete (σ : Var → Fr) (hOne : σ (.primary 0) = 1)
    (hBits : ∀ i : Fin 512, Blake.Spend.nfInput[i].IsBit σ) (nk rho : Hash32)
    (hNk : ∀ i : Fin 256, Blake.Spend.nkPorts[i].read σ = nk.getLsbD i.val)
    (hRho : ∀ i : Fin 256, Blake.Spend.rhoPorts[i].read σ = rho.getLsbD i.val)
    (pLo : σ (.primary 6) = (((SaplingPRF.prfNf nk rho).toNat % 2^254 : Nat) : Fr))
    (pHi : σ (.primary 7) = (((SaplingPRF.prfNf nk rho).toNat / 2^254 : Nat) : Fr))
    {f : RowFragment} (hf : nfPackFragment = some f) :
    let τ := WitnessPatch.overlay σ 77678 (nfValues σ)
    GadgetRows.Holds τ (nfFragment.rows ++ f.rows) ∧ Blake.Spend.nfBlock.digestBits τ = SaplingPRF.prfNf nk rho := by
  let τ := WitnessPatch.overlay σ 77678 (nfValues σ)
  obtain ⟨rows, output, digest⟩ := nfValues_complete σ hOne hBits
  have msg := message_of_ports σ Blake.Spend.nkPorts Blake.Spend.rhoPorts nk rho hNk hRho
  have hd := nf_digest_rewrite _ τ nk rho (digest.trans (congrArg (Blake2s256.Model.hash _) msg))
  have hpack := nfPack_complete τ hOne output _ hd pLo pHi hf
  exact ⟨fun r hr => (List.mem_append.mp hr).elim (rows r) (hpack r), hd⟩

/-- A structural fragment match transports constructed row satisfaction to
    the precise slice of the selected matrix, not a row-count surrogate. -/
theorem RowFragment.constructed_slice (f : RowFragment) (s : R1CS.System) (σ : Var → Fr)
    (same : f.check s = true) (built : GadgetRows.Holds σ f.rows) :
    GadgetRows.Holds σ ((s.rows.drop f.start).take f.rows.length) := by
  rw [((sameRows_eq_true _ _).mp same)]
  exact built

end Zcash.Pools.Sapling.Circuit.System
