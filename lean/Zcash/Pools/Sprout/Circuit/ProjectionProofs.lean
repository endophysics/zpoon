module

public import Zcash.Pools.Sprout.Circuit.JoinSplitCore

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

attribute [local irreducible] valueMSB

theorem LayoutMeaning.stable {s : Build} {l : Layout} (hb : LayoutBounds s l) :
    Program.Stable s (LayoutMeaning l) := by
  intro x y he hx
  have left := sum_read_agrees he hb.header.vpubOld (hb.old 0).value (hb.old 1).value
  have right := sum_read_agrees he hb.header.vpubNew (hb.new 0).value (hb.new 1).value
  exact ⟨HeaderValid.stable hb.header x y he hx.header,
    fun i => (hx.old i).agrees he (hb.old i) hb.header.hSig hb.header.anchor,
    fun i => (hx.new i).agrees he (hb.new i) hb.header.phi hb.header.hSig,
    left ▸ hx.bound, left.symm.trans (hx.conserved.trans right)⟩

theorem LayoutProduced.stable {s : Build} {l : Layout} (hb : LayoutBounds s l) (source : Source) :
    Program.Stable s (LayoutProduced source l) := fun x y he hx =>
  ⟨HeaderRealizes.stable hb.header source x y he hx.header,
    fun i => (hx.old i).agrees he (hb.old i), fun i => (hx.new i).agrees he (hb.new i)⟩

theorem LayoutMeaning.statement {l : Layout} {get : Lookup} (h : LayoutMeaning l get) :
    Holds (projectInputs l get) (projectWitness l get) := by
  refine ⟨fun i => (h.old i).membership, fun i => (h.old i).enforcement,
    ⟨h.conserved, h.bound⟩, ?_, fun i => (h.old i).authority, ?_,
    fun i => (h.new i).rho_eq, ?_⟩
  · intro i
    fin_cases i <;> first | exact (h.old 0).nullifier | exact (h.old 1).nullifier
  · intro i
    fin_cases i <;> first | exact (h.old 0).mac | exact (h.old 1).mac
  · intro i
    fin_cases i <;> first | exact (h.new 0).commitment_eq | exact (h.new 1).commitment_eq

theorem LayoutProduced.public_eq {p : PublicInputs} {w : Witness} {l : Layout} {get : Lookup}
    (h : LayoutProduced (some (p, w)) l get) : projectInputs l get = p := by
  have anchor : readHash get l.anchor = p.anchor := h.header.anchor
  have sig : readHash get l.hSig = p.hSig := h.header.hSig
  have vo : readAmount get l.vpubOld = p.vpubOld := h.header.vpubOld
  have vn : readAmount get l.vpubNew = p.vpubNew := h.header.vpubNew
  have nf0 : readHash get (l.old.get 0).nullifier = p.nullifier0 := (h.old 0).2.1
  have nf1 : readHash get (l.old.get 1).nullifier = p.nullifier1 := (h.old 1).2.1
  have mac0 : readHash get (l.old.get 0).mac = p.mac0 := (h.old 0).2.2
  have mac1 : readHash get (l.old.get 1).mac = p.mac1 := (h.old 1).2.2
  have cm0 : readHash get (l.new.get 0).commitment = p.commitment0 := (h.new 0).2
  have cm1 : readHash get (l.new.get 1).commitment = p.commitment1 := (h.new 1).2
  simp only [projectInputs, anchor, sig, vo, vn, nf0, nf1, mac0, mac1, cm0, cm1]

theorem LayoutProduced.witness_eq {p : PublicInputs} {w : Witness} {l : Layout} {get : Lookup}
    (h : LayoutProduced (some (p, w)) l get) : projectWitness l get = w := by
  have old : (fun i => projectOld get (l.old.get i)) = w.old := funext fun i => (h.old i).1
  have new : (fun i => projectNew get (l.new.get i)) = w.new := funext fun i => (h.new i).1
  have phi : readSecret get l.phi = w.phi := h.header.phi
  simp only [projectWitness, old, new, phi]

private theorem word_list_valid {bits : Vector Bit n} {get : Lookup} {b : Bit}
    (hv : BitsValid get bits) (hb : b ∈ bits.toList) : b.Valid get := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  simpa using hv ⟨i, by simpa using hi⟩

private theorem word_list_bounds {bits : Vector Bit n} {s : Build} {b : Bit}
    (hv : BitsBounds s bits) (hb : b ∈ bits.toList) : b.InBounds s := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  simpa using hv ⟨i, by simpa using hi⟩

theorem LayoutMeaning.public_valid {l : Layout} {get : Lookup} (hv : LayoutMeaning l get) :
    ∀ b ∈ publicWires l, b.Valid get := by
  intro b hb
  simp only [publicWires, List.append_assoc, List.mem_append] at hb
  rcases hb with ha | hs | hn0 | hm0 | hn1 | hm1 | hc0 | hc1 | ho | hn
  · exact word_list_valid hv.header.anchor ha
  · exact word_list_valid hv.header.hSig hs
  · exact word_list_valid (hv.old 0).valid.nullifier hn0
  · exact word_list_valid (hv.old 0).valid.mac hm0
  · exact word_list_valid (hv.old 1).valid.nullifier hn1
  · exact word_list_valid (hv.old 1).valid.mac hm1
  · exact word_list_valid (hv.new 0).commitment hc0
  · exact word_list_valid (hv.new 1).commitment hc1
  · exact word_list_valid (valueMSB_valid get l.vpubOld hv.header.vpubOld) ho
  · exact word_list_valid (valueMSB_valid get l.vpubNew hv.header.vpubNew) hn

theorem LayoutBounds.public_bounds {l : Layout} {s : Build} (hb : LayoutBounds s l) :
    ∀ b ∈ publicWires l, b.InBounds s := by
  intro b h
  simp only [publicWires, List.append_assoc, List.mem_append] at h
  rcases h with ha | hs | hn0 | hm0 | hn1 | hm1 | hc0 | hc1 | ho | hn
  · exact word_list_bounds hb.header.anchor ha
  · exact word_list_bounds hb.header.hSig hs
  · exact word_list_bounds (hb.old 0).nullifier hn0
  · exact word_list_bounds (hb.old 0).mac hm0
  · exact word_list_bounds (hb.old 1).nullifier hn1
  · exact word_list_bounds (hb.old 1).mac hm1
  · exact word_list_bounds (hb.new 0).commitment hc0
  · exact word_list_bounds (hb.new 1).commitment hc1
  · exact word_list_bounds (valueMSB_bounds s l.vpubOld hb.header.vpubOld) ho
  · exact word_list_bounds (valueMSB_bounds s l.vpubNew hb.header.vpubNew) hn

theorem LayoutBounds.public_lcs {l : Layout} {s : Build} (hb : LayoutBounds s l) (hOne : s.InBounds (.primary 0)) :
    ∀ terms ∈ (publicWires l).map Bit.lc, terms.InBounds s.primaryCount s.auxCount := by
  intro terms h
  obtain ⟨b, hm, rfl⟩ := List.mem_map.mp h
  exact Bit.lc_inBounds b s hOne (hb.public_bounds b hm)

theorem LayoutMeaning.public_evaluations {l : Layout} {get : Lookup} (h : LayoutMeaning l get)
    (one : get (.primary 0) = 1) :
    ((publicWires l).map Bit.lc).map (LC.eval get) =
      (publicBits (projectInputs l get)).map bitScalar := by
  rw [← publicWires_read, List.map_map, List.map_map]
  apply List.map_congr_left
  intro b hb
  change b.lc.eval get = bitScalar (b.read get)
  rw [Bit.eval_lc b get one, h.public_valid b hb]
  cases b.read get <;> rfl

end Zcash.Pools.Sprout.Circuit.JoinSplit
