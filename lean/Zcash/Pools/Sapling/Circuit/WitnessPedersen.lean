module

public import Zcash.Pools.Sapling.Circuit.SignedWindowsProducer
public import Zcash.Pools.Sapling.Circuit.WitnessEdwards
public import Zcash.Pools.Sapling.Circuit.HashRegions

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HashRegions

open Statement Statement.Jubjub R1CS GadgetRows WitnessPatch WitnessEdwards
open Zcash.Primitives.Pedersen

/-- Extend the Montgomery segment traces with the Edwards accumulator rows.
    All segments read the same semantic inputs, never a downstream output. -/
def witnessSegments (width : Nat) (ports : Nat → SignedWindows.Port) (aux : Nat) (σ : Var → Fr) :
    Nat → Array Fr
  | 0 => SignedWindows.segmentValues σ ports 0 (segmentLength width 0) 0
  | extra + 1 =>
    let pre := witnessSegments width ports aux σ extra
    let prior := compile width ports aux extra
    let next := compileSegment width ports (extra+1) prior.next
    let seg := SignedWindows.segmentValues σ ports (63*(extra+1)) (segmentLength width (extra+1)) (extra+1)
    let τ := overlay (overlay σ aux pre) prior.next seg
    pre ++ seg ++ addFromPorts τ next.out prior.out

theorem witnessSegments_next (width : Nat) (ports : Nat → SignedWindows.Port) (aux : Nat)
    (σ : Var → Fr) (extra : Nat) :
    aux + (witnessSegments width ports aux σ extra).size = (compile width ports aux extra).next := by
  induction extra with
  | zero => exact SignedWindows.segmentValues_next σ ports 0 (segmentLength width 0) 0 aux
  | succ i ih =>
    simp only [witnessSegments, compile, appendSegment, Array.size_append, addFromPorts_size]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ih]
    exact congrArg (· + 6) (SignedWindows.segmentValues_next σ ports (63*(i+1))
      (segmentLength width (i+1)) (i+1) (compile width ports aux i).next)

/-- All occupied rows and output coordinates are in the emitted prefix. -/
def PortBefore (aux : Nat) (ports : Nat → SignedWindows.Port) : Prop :=
  ∀ k j, ports k = .wire (.aux j) → j < aux

private theorem segment_length_pos (w i : Nat) (h : i < segmentCount w) : 0 < segmentLength w i := by
  simp only [segmentLength, segmentCount, chunkCount] at *
  omega

private theorem segment_spec (bits : BitVec width) (ports : Nat → SignedWindows.Port)
    (i aux : Nat) (σ : Var → Fr) (hi : i < segmentCount width) (hmax : i < 4)
    (h1 : σ one = 1) (hb : ∀ k, ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hp : PortBefore aux ports) :
    let c := compileSegment width ports i aux
    let vals := SignedWindows.segmentValues σ ports (63*i) (segmentLength width i) i
    let τ := overlay σ aux vals
    Holds τ c.rows ∧ RowsBefore c.next c.rows ∧ Reads τ c.out (segment bits i • Protocol.segmentMeaning i) ∧
      Before c.next c.out.x ∧ Before c.next c.out.y := by
  have hlen := segment_length_pos width i hi
  have hport : ∀ k j, 3 * (63 * i) ≤ k → k < 3 * (63 * i + segmentLength width i) →
      ports k = .wire (.aux j) → j < aux := fun k j _ _ h => hp k j h
  have h := SignedWindows.segmentValues_segment_correct bits i aux ports σ hmax hlen h1
    (fun k _ _ => hb k) (fun k j a b h => .inl (hport k j a b h))
  have b := SignedWindows.compile_before (Protocol.segmentMeaning i) ports (63*i) (segmentLength width i)
    aux hlen hport
  exact ⟨h.1, b.1, h.2, b.2.1, b.2.2⟩

private theorem selector_eval_preservation (σ : Var → Fr) (ports : Nat → SignedWindows.Port)
    (first : Nat) (vals : Array Fr) (hp : PortBefore first ports) (k : Nat) :
    ((ports k).lc 1).eval (overlay σ first vals) = ((ports k).lc 1).eval σ := by
  cases e : ports k with
  | constant b => cases b <;> simp [Selector.lc]
  | wire v =>
    have hv : Before first v := by
      cases v with
      | primary => trivial
      | aux j => exact hp _ _ e
    simp [Selector.lc, overlay_before σ first vals hv]

set_option maxHeartbeats 800000 in
theorem witnessSegments_spec (bits : BitVec width) (ports : Nat → SignedWindows.Port)
    (aux extra : Nat) (σ : Var → Fr) (hcount : extra < segmentCount width) (hmax : extra < 4)
    (h1 : σ one = 1) (hbits : ∀ k, ((ports k).lc 1).eval σ = bit (bits.getLsbD k))
    (hp : PortBefore aux ports) :
    let c := compile width ports aux extra
    let τ := overlay σ aux (witnessSegments width ports aux σ extra)
    Holds τ c.rows ∧ RowsBefore c.next c.rows ∧ Reads τ c.out (groupSegments bits Protocol.segmentMeaning (extra+1)) ∧
      Before c.next c.out.x ∧ Before c.next c.out.y := by
  have hboth : let c := compile width ports aux extra
      let τ := overlay σ aux (witnessSegments width ports aux σ extra)
      Holds τ c.rows ∧ RowsBefore c.next c.rows ∧ Before c.next c.out.x ∧ Before c.next c.out.y := by
    induction extra with
    | zero =>
      have h := segment_spec bits ports 0 aux σ hcount hmax h1 hbits hp
      exact ⟨h.1, h.2.1, h.2.2.2⟩
    | succ i ih =>
      let pre := witnessSegments width ports aux σ i
      let prior := compile width ports aux i
      let next := compileSegment width ports (i+1) prior.next
      let seg := SignedWindows.segmentValues σ ports (63*(i+1)) (segmentLength width (i+1)) (i+1)
      let τ0 := overlay σ aux pre
      let τ1 := overlay τ0 prior.next seg
      have e0 : aux + pre.size = prior.next := witnessSegments_next width ports aux σ i
      have e1 : prior.next + seg.size = next.next := SignedWindows.segmentValues_next σ ports _ _ _ _
      have hprior := ih (by omega) (by omega)
      have hseg0 := segment_spec bits ports (i+1) prior.next τ0 hcount hmax h1
        (fun k => (selector_eval_preservation σ ports aux pre hp k).trans (hbits k))
        (fun k j h => (hp k j h).trans_le (by omega))
      have same : SignedWindows.segmentValues τ0 ports (63*(i+1)) (segmentLength width (i+1)) (i+1) = seg := by
        apply SignedWindows.segmentValues_congr
        intro k
        cases e : ports k with
        | constant => simp [Selector.read]
        | wire v =>
          have hv : Before aux v := by
            cases v with
            | primary => trivial
            | aux j => exact hp _ _ e
          simp [Selector.read, show τ0 v = σ v from overlay_before σ aux pre hv]
      dsimp only at hseg0
      rw [same] at hseg0
      have rprior := compile_reads bits ports aux i τ0 (by omega) (by omega) h1
        (fun k => (selector_eval_preservation σ ports aux pre hp k).trans (hbits k)) hprior.1
      let hprev := reads_preserved τ0 prior.next seg hprior.2.2.1 hprior.2.2.2 rprior
      have px := before_mono (show prior.next ≤ next.next by omega) hprior.2.2.1
      have py := before_mono (show prior.next ≤ next.next by omega) hprior.2.2.2
      let patch := addFromPorts τ1 next.out prior.out
      have he := addFromPorts_eq τ1 next.out prior.out _ _ hseg0.2.2.1 hprev
      have added := add_rows τ1 next.next next.out prior.out _ _ h1 hseg0.2.2.1 hprev
        hseg0.2.2.2.1 hseg0.2.2.2.2 px py
      have addedBefore := add_before next.next next.out prior.out hseg0.2.2.2.1 hseg0.2.2.2.2 px py
      have prevRows := (overlay_rows τ0 prior.next seg hprior.2.1).mpr hprior.1
      have prevBefore := rowsBefore_mono (show prior.next ≤ next.next by omega) hprior.2.1
      have both := (holds_append ..).mpr ⟨prevRows,hseg0.1⟩
      have bothBefore := (rowsBefore_append ..).mpr ⟨prevBefore,hseg0.2.1⟩
      have eq : overlay σ aux (witnessSegments width ports aux σ (i+1)) = overlay τ1 next.next patch := by
        change overlay σ aux (pre ++ seg ++ patch) = _
        rw [overlay_append, overlay_append, Array.size_append, ← Nat.add_assoc, e0, e1]
      simp only [compile, appendSegment, holds_append, rowsBefore_append]
      let emitted := addValues (segment bits (i + 1) • Protocol.segmentMeaning (i + 1))
        (groupSegments bits Protocol.segmentMeaning (i + 1))
      rw [eq, show patch = emitted from he]
      have still := (overlay_rows τ1 next.next emitted bothBefore).mpr both
      have more := Nat.le_add_right next.next 6
      refine ⟨⟨(holds_append ..).mp still, added⟩,
        ⟨⟨rowsBefore_mono more prevBefore, rowsBefore_mono more hseg0.2.1⟩,addedBefore⟩, ?_⟩
      simp [adjacentPair]
  have hτ (k : Nat) := (selector_eval_preservation σ ports aux (witnessSegments width ports aux σ extra) hp k).trans (hbits k)
  exact ⟨hboth.1, hboth.2.1, compile_reads bits ports aux extra _ hcount hmax h1 hτ hboth.1, hboth.2.2⟩

/-- Build all scratch wires and the output of one note or Merkle hash site. -/
def Site.witnessValues (s : Site) (σ : Var → Fr) : Array Fr :=
  witnessSegments s.width s.port s.firstAux σ (segmentCount s.width - 1)

theorem Site.witnessValues_next (s : Site) (σ : Var → Fr) :
    s.firstAux + (s.witnessValues σ).size = s.compiled.next :=
  witnessSegments_next ..

theorem Site.port_before (s : Site) (h : ∀ v ∈ s.wires, Before s.firstAux v) : PortBefore s.firstAux s.port := by
  intro k j eq
  have e : s.port k = s.literals[k]?.getD (.constant false) := by simp [Site.port]
  rw [e] at eq
  cases he : s.literals[k]? with
  | none => simp [he] at eq
  | some p =>
    have hp := List.mem_of_getElem? he
    rw [he, Option.getD_some] at eq
    subst p
    simp only [Site.literals, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, _, hfalse⟩ | ⟨v,hv,heq⟩
    · cases hfalse
    · cases heq
      exact h _ hv

theorem Site.witnessValues_spec {width : Nat} (s : Site) (bits : BitVec width) (σ : Var → Fr)
    (h1 : σ one = 1) (hcount : 0 < segmentCount width) (hmax : segmentCount width ≤ 4)
    (hb : ∀ v ∈ s.wires, bit (readBit (σ v)) = σ v)
    (hp : ∀ v ∈ s.wires, Before s.firstAux v)
    (hm : NoteTree.leBits width bits.toNat =
      NoteTree.leBits 6 s.personalization.toNat ++ s.wires.map (readBit ∘ σ)) :
    let τ := overlay σ s.firstAux (s.witnessValues σ)
    Holds τ s.fragment.rows ∧ RowsBefore s.compiled.next s.fragment.rows ∧
      Reads τ s.compiled.out (pointSpec bits Protocol.segmentMeaning) ∧
      Before s.compiled.next s.compiled.out.x ∧ Before s.compiled.next s.compiled.out.y := by
  have hw : width = s.width := by
    simpa only [Site.width, NoteTree.leBits_length, List.length_append, List.length_map] using
      congrArg List.length hm
  subst width
  have q := witnessSegments_spec bits s.port s.firstAux (segmentCount s.width - 1) σ
    (by omega) (by omega) h1 (s.port_eval bits σ h1 hb hm) (s.port_before hp)
  have e : segmentCount s.width - 1 + 1 = segmentCount s.width := by omega
  dsimp only at q
  simpa only [e, groupPedersen, Site.fragment, Site.compiled, Site.witnessValues] using q

end Zcash.Pools.Sapling.Circuit.HashRegions
