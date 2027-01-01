module

public import Zcash.Primitives.PHGR.Key

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open Zcash.Primitives.PHGR

private theorem coordinate_complete {bytes start v} (h : MontgomeryCoordinate bytes start v) :
    readKeyCoordinate bytes start = .ok ⟨v, h⟩ := by
  simp only [readKeyCoordinate, dite_eq_left h.1]
  apply congrArg Except.ok
  apply Subtype.ext
  change Fq.ofNat ((montgomeryWord bytes start * montgomeryInv) % q) = v
  rw [← h.2, Fq.ofNat_toNat]

private theorem g1_complete {bytes start p} (h : KeyG1At bytes start p) :
    readKeyG1 bytes start = .ok ⟨p, h⟩ := by
  obtain ⟨x, y, rfl, flag, hx, hy, curve⟩ := h
  simp only [readKeyG1, dite_eq_left flag, coordinate_complete hx, coordinate_complete hy,
    bind, Except.bind, dite_eq_left ((G1.onCurve_eq_true _).mpr curve), pure, Except.pure]

private theorem g2_complete {bytes start p} (h : KeyG2At bytes start p) :
    readKeyG2 bytes start = .ok ⟨p, h⟩ := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, rfl, flag, ha, hb, hc, hd, _, subgroup⟩ := h
  simp only [readKeyG2, dite_eq_left flag, coordinate_complete ha, coordinate_complete hb,
    coordinate_complete hc, coordinate_complete hd, bind, Except.bind, Fq2.re, Fq2.im,
    dite_eq_left ((G2.inSubgroup_eq_true _).mpr subgroup), pure, Except.pure]

private theorem query_complete {bytes start points n} (h : KeyQueryAt bytes start points)
    (len : points.length = n) : readKeyQuery bytes start n = .ok ⟨points, len, h⟩ := by
  subst n
  induction h with
  | nil => rfl
  | cons point _ tail =>
    simp only [List.length_cons, readKeyQuery, g1_complete point, bind, Except.bind, tail,
      pure, Except.pure]

/-- The selected PHGR key stream is read completely from its independent
coordinate, layout, and ordered query definitions. -/
theorem phgrDecode_complete {bytes key} (h : KeyCoordinates bytes key) :
    decodeKey bytes = .ok ⟨key, h⟩ := by
  have query := query_complete h.ic h.icArity
  simp only [decodeKey, dite_eq_left h.size, dite_eq_left h.header, g2_complete h.alphaA,
    g1_complete h.alphaB, g2_complete h.alphaC, g2_complete h.gamma, g1_complete h.gammaBeta1,
    g2_complete h.gammaBeta2, g2_complete h.rCZ, g1_complete h.icBase, query,
    bind, Except.bind, pure, Except.pure]

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
