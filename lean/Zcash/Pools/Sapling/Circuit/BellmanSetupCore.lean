module

public import Zcash.Pools.Sapling.Circuit.BellmanSetupQueries
public import Zcash.Pools.Sapling.Circuit.BellmanSetupUpdate

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupCore

open R1CS BellmanParameters BellmanSetupPairing BellmanSetupBasis BellmanSetupUpdate
open Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (G1 G2)

/-- The decoded final key and the two freshly scaled queries. The other
    three queries are checked directly against their original wire slots. -/
structure Final where
  key : VerifyingKey
  h : Nat → G1
  l : Nat → G1

structure Admitted (f : Final) (raw : ByteArray) (counts : ParameterWire.Counts) : Prop where
  valid : f.key.Valid
  keyPrefix : raw.extract 0 (keySize f.key.ic.length) = f.key.encode
  headers : (ParameterWire.layout f.key.ic.length counts).HasHeaders raw
  h : ∀ i < counts.h, G1.Valid (f.h i) ∧ (f.h i).inSubgroup = true ∧
    (ParameterWire.layout f.key.ic.length counts).h.pointBytes raw i = KeyWire.encodeG1 (f.h i)
  l : ∀ i < counts.l, G1.Valid (f.l i) ∧ (f.l i).inSubgroup = true ∧ (f.l i).isInfinity = false ∧
    (ParameterWire.layout f.key.ic.length counts).l.pointBytes raw i = KeyWire.encodeG1 (f.l i)

def checkOrdered1 (q : ParameterWire.Query) (raw : ByteArray) (xs : Array G1) : Bool :=
  xs.size == q.count && (List.range q.count).all fun i =>
    q.pointBytes raw i == KeyWire.encodeG1 (at1 xs i)

def checkOrdered2 (q : ParameterWire.Query) (raw : ByteArray) (xs : Array G2) : Bool :=
  xs.size == q.count && (List.range q.count).all fun i =>
    q.pointBytes raw i == KeyWire.encodeG2 (at2 xs i)

private theorem ordered1_sound {q : ParameterWire.Query} {raw : ByteArray} {xs : Array G1}
    (h : checkOrdered1 q raw xs = true) : q.Binds raw (xs.toList.map KeyWire.encodeG1) := by
  simp only [checkOrdered1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have hi' : i < xs.size := by simpa using hi
  simpa only [at1, List.getElem_map, Array.getElem_toList, Array.getElem?_eq_getElem hi', Option.getD_some] using
    h.2 i (h.1 ▸ hi')

private theorem ordered2_sound {q : ParameterWire.Query} {raw : ByteArray} {xs : Array G2}
    (h : checkOrdered2 q raw xs = true) : q.Binds raw (xs.toList.map KeyWire.encodeG2) := by
  simp only [checkOrdered2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have hi' : i < xs.size := by simpa using hi
  simpa only [at2, List.getElem_map, Array.getElem_toList, Array.getElem?_eq_getElem hi', Option.getD_some] using
    h.2 i (h.1 ▸ hi')

/-- No slot of the IC, including the first (constant) wire, is implicit. -/
def checkIC (xs : List G1) (ys : Array G1) : Bool :=
  xs.length == ys.size && (List.range ys.size).all fun i =>
    (xs[i]?.getD G1.zero).projectiveEq (at1 ys i)

private theorem checkIC_sound {xs : List G1} {ys : Array G1}
    (vx : ∀ x ∈ xs, G1.Valid x) (vy : ∀ y ∈ ys.toList, G1.Valid y)
    (h : checkIC xs ys = true) : xs.map G1.toPoint = ys.toList.map G1.toPoint := by
  simp only [checkIC, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine List.ext_getElem (by simpa using h.1) fun i hi hj => ?_
  have hi' : i < xs.length := by simpa using hi
  have hj' : i < ys.toList.length := by simpa using hj
  simpa only [List.getElem_map] using (G1.projectiveEq_eq_true_iff_toPoint_eq
    (vx _ (List.getElem_mem hi')) (vy _ (List.getElem_mem hj'))).mp (by
      have hb : i < ys.size := by simpa using hj'
      simpa only [at1, List.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hb,
        Array.getElem_toList, Option.getD_some] using h.2 i hb)

private theorem map_encode1 {ps : List G1} {ss : List Fr} (valid : ∀ p ∈ ps, G1.Valid p)
    (points : ps.map G1.toPoint = ss.map (G1.toPoint ∘ commitG1)) :
    ps.map KeyWire.encodeG1 = ss.map (KeyWire.encodeG1 ∘ commitG1) := by
  have len : ps.length = ss.length := by simpa using congrArg List.length points
  refine List.ext_getElem (by simpa using len) fun i hi hj => ?_
  have hi' : i < ps.length := by simpa using hi
  have hj' : i < ss.length := by simpa using hj
  have eq := congrArg (·[i]?) points
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq, Function.comp_apply] at eq
  simpa only [List.getElem_map, Function.comp_apply] using
    encode1_congr (valid _ (List.getElem_mem hi')) (commit1 (ss[i]'hj')).1 eq

private theorem map_encode2 {ps : List G2} {ss : List Fr} (valid : ∀ p ∈ ps, G2.Valid p)
    (points : ps.map G2.toPoint = ss.map (G2.toPoint ∘ commitG2)) :
    ps.map KeyWire.encodeG2 = ss.map (KeyWire.encodeG2 ∘ commitG2) := by
  have len : ps.length = ss.length := by simpa using congrArg List.length points
  refine List.ext_getElem (by simpa using len) fun i hi hj => ?_
  have hi' : i < ps.length := by simpa using hi
  have hj' : i < ss.length := by simpa using hj
  have eq := congrArg (·[i]?) points
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq, Function.comp_apply] at eq
  simpa only [List.getElem_map, Function.comp_apply] using
    encode2_congr (valid _ (List.getElem_mem hi')) (commit2 (ss[i]'hj')).1 eq

def check (p : Points) (q : BellmanSetupQueries.Queries) (f : Final)
    (raw : ByteArray) (counts : ParameterWire.Counts) (eval : Evaluator := .lean) : Bool :=
  let layout := ParameterWire.layout f.key.ic.length counts
  f.key.alpha.projectiveEq p.alpha && f.key.betaG1.projectiveEq p.betaG1 &&
    G1.projectiveEq f.key.beta p.betaG2 && G1.projectiveEq f.key.gamma G2.generator &&
    !f.key.delta.isInfinity && eval.run f.key.deltaG1 G2.generator G1.generator f.key.delta &&
    checkIC f.key.ic q.ic && checkOrdered1 layout.a raw q.a && checkOrdered1 layout.bG1 raw q.b1 &&
    checkOrdered2 layout.bG2 raw q.b2 && p.h.size == counts.h && q.l.size == counts.l &&
    checkScaling counts.h (at1 p.h) f.h f.key.delta eval &&
    checkScaling counts.l (at1 q.l) f.l f.key.delta eval

set_option maxHeartbeats 600000 in
/-- From checked original slots, obtain the full, unmodified `Matches`
    predicate. The witness is existential; the executable handles points only. -/
theorem check_sound {sys : System} {p : Points} {q : BellmanSetupQueries.Queries} {f : Final}
    {raw : ByteArray} {counts : ParameterWire.Counts} {τ α β : Fr} {eval : Evaluator}
    (dom : BellmanQAP.Supported sys)
    (basis : Consistent p sys τ α β)
    (queries : q.Matches sys ⟨τ, α, β, 1, 1⟩)
    (wire : Admitted f raw counts)
    (decided : check p q f raw counts eval = true) :
    ∃ s : Scalars, s.gamma = 1 ∧ Matches sys s f.key raw counts := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, eval.exactCompare] at decided
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb1⟩, hb2⟩, hg⟩, df⟩, cd⟩, ic⟩, aq⟩, b1q⟩, b2q⟩, nh⟩, nl⟩, sh⟩, sl⟩ := decided
  obtain ⟨δ, rd⟩ := rep2_exists wire.valid.delta
  obtain ⟨δ1, rd1⟩ := rep1_exists wire.valid.deltaG1
  have sameD : δ1 = δ := by simpa only [mul_one, one_mul] using (compare_iff rd1 gen2 gen1 rd).mp cd
  subst δ1
  have deltaNZ := rep2_finite rd df
  let init : Scalars := ⟨τ, α, β, 1, 1⟩
  let s : Scalars := ⟨τ, α, β, 1, δ⟩
  have hcount : counts.h = BellmanQAP.domainSize sys - 1 := nh.symm.trans basis.covers.h
  have lcount : counts.l = sys.auxCount := nl.symm.trans queries.lengths.2.1
  have initialL (i : Nat) (hi : i < counts.l) : Rep1 (at1 q.l i) (combined sys init (.aux i)) := by
    have hj : i < q.l.size := nl ▸ hi
    have hk : i < sys.auxCount := lcount ▸ hi
    have eq := (queries.atSlot i).2.1
    simp only [lScalars, List.getElem?_map, Array.getElem?_eq_getElem hj,
      List.getElem?_range hk, Option.map_some, Option.some.injEq, Function.comp_apply,
      div_one] at eq
    have hva : i < q.l.toList.length := by simpa using hj
    have hv : G1.Valid ((q.l.toList)[i]'hva) :=
      queries.valid.l _ (List.getElem_mem hva)
    have hg : G1.toPoint q.l[i] = G1.toPoint (commitG1 (combined sys init (.aux i))) := eq
    simp only [at1, Array.getElem?_eq_getElem hj, Option.getD_some]
    exact ⟨by simpa only [Array.getElem_toList] using hv, hg.trans (commit1 _).2⟩
  have fh := checkScaling_sound rd deltaNZ (fun i hi => basis.h i (hcount ▸ hi))
    (fun i hi => ⟨(wire.h i hi).1, (wire.h i hi).2.1⟩) sh
  have fl := checkScaling_sound rd deltaNZ initialL
    (fun i hi => ⟨(wire.l i hi).1, (wire.l i hi).2.1⟩) sl
  refine ⟨s, rfl, ⟨dom, ⟨basis.alphaNZ, basis.betaNZ, one_ne_zero, deltaNZ, basis.tauNZ, basis.zNZ⟩,
    ⟨wire.valid, ?_, ?_, ?_, ?_, rep1_point rd1, rep2_point rd, ?_⟩,
    wire.keyPrefix, wire.headers, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ((G1.projectiveEq_eq_true_iff_toPoint_eq wire.valid.alpha.1 basis.alphaRep.1).mp ha).trans
      (rep1_point basis.alphaRep)
  · exact ((G1.projectiveEq_eq_true_iff_toPoint_eq wire.valid.betaG1.1 basis.betaG1.1).mp hb1).trans
      (rep1_point basis.betaG1)
  · exact ((G2.projectiveEq_eq_true_iff_toPoint_eq wire.valid.beta.1 basis.betaG2.1).mp hb2).trans
      (rep2_point basis.betaG2)
  · exact ((G2.projectiveEq_eq_true_iff_toPoint_eq wire.valid.gamma.1 gen2.1).mp hg).trans
      (rep2_point gen2)
  · exact (checkIC_sound (fun a h => (wire.valid.ic a h).1) queries.valid.ic ic).trans queries.ic
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact rep1_finite (fl i (lcount.symm ▸ List.mem_range.mp hi))
      (wire.l i (lcount.symm ▸ List.mem_range.mp hi)).2.2.1
  · refine ⟨?_, ?_⟩
    · change ((hScalars sys s).map (KeyWire.encodeG1 ∘ commitG1)).length = counts.h
      simpa [hScalars] using hcount.symm
    · intro i hi
      have hi' : i < counts.h := by simpa [hScalars, hcount] using hi
      exact (wire.h i hi').2.2.trans (by
        simpa [hScalars, s, Function.comp_apply] using encode1_congr (fh i hi').1 (commit1 _).1 (rep1_point (fh i hi')))
  · refine ⟨?_, ?_⟩
    · change ((lScalars sys s).map (KeyWire.encodeG1 ∘ commitG1)).length = counts.l
      simpa [lScalars] using lcount.symm
    · intro i hi
      have hi' : i < counts.l := by simpa [lScalars, lcount] using hi
      exact (wire.l i hi').2.2.2.trans (by
        simpa [lScalars, s, init, combined, Function.comp_apply] using
          encode1_congr (fl i hi').1 (commit1 _).1 (rep1_point (fl i hi')))
  · have eq : aScalars sys s = aScalars sys init := rfl
    rw [eq, ← map_encode1 queries.valid.a queries.a]
    exact ordered1_sound aq
  · have eq : bScalars sys s = bScalars sys init := rfl
    rw [eq, ← map_encode1 queries.valid.b1 queries.b1]
    exact ordered1_sound b1q
  · have eq : bScalars sys s = bScalars sys init := rfl
    rw [eq, ← map_encode2 queries.valid.b2 queries.b2]
    exact ordered2_sound b2q

end Zcash.Pools.Sapling.Circuit.BellmanSetupCore
