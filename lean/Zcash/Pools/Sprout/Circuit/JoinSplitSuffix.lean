module

public import Zcash.Pools.Sprout.Circuit.ProjectionProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sapling.Circuit.R1CS

private def withPorts (q : Program Layout) : Program Layout := do
  let layout ← q
  packRows ((publicWires layout).map Bit.lc) (List.range 9)
  densityRows (List.range 10)
  pure layout

private theorem program_eq_withPorts (source : Source) : program source = withPorts (core source) := rfl

private theorem prePack_count {q : Program Layout}
    (count : ((withPorts q).run Build.empty).2.primaryCount = 10) :
    (q.run Build.empty).2.primaryCount = 1 := by
  simp only [withPorts, Program.run_bind, Program.run_pure] at count
  rw [densityRows_primaryCount, packRows_primaryCount_add, List.length_range] at count
  omega

private theorem layoutBounds_mono {l : Layout} {s t : Build}
    (hb : LayoutBounds s l) (he : s.Extends t) : LayoutBounds t l :=
  ⟨hb.header.mono he, fun i => (hb.old i).mono he, fun i => (hb.new i).mono he⟩

private theorem suffix_flow (q : Program Layout) (source : Source)
    (hf : Program.Flow Build.empty q (fun _ => True) (fun _ => SourceHolds source)
      LayoutMeaning (LayoutProduced source))
    (hb : LayoutBounds (q.run Build.empty).2 (q.run Build.empty).1)
    (count : ((withPorts q).run Build.empty).2.primaryCount = 10) :
    Program.Flow Build.empty (withPorts q) (fun _ => True) (fun _ => SourceHolds source)
      LayoutMeaning (LayoutProduced source) := by
  let r := q.run Build.empty
  let bits := (publicWires r.1).map Bit.lc
  let t := ((packRows bits (List.range 9)).run r.2).2
  have p := packRows_verified r.2 bits (prePack_count count) (hb.public_lcs (hf.scoped Build.scoped_empty).1)
  have bt := layoutBounds_mono hb p.extends
  have d := densityRows_verified t (packRows_primaryCount _ _ (prePack_count count))
  unfold withPorts
  refine hf.bind ?_
  refine (((Program.Flow.checked p).unconstrained (LayoutMeaning.stable hb) (LayoutProduced.stable hb source)).mono
    (fun _ x => x) (fun _ x => x) (fun _ _ x => x.2) (fun _ _ _ x => x.2)).bind ?_
  refine ((Program.Flow.checked d).unconstrained (LayoutMeaning.stable bt) (LayoutProduced.stable bt source)).bind ?_
  exact Program.Flow.pure (fun _ hS => hS.2) (fun _ hC => ⟨hC.1.2, hC.2.2⟩)

/-- The suffix neither changes message or witness wires nor asks the
    producer for additional semantic input. -/
theorem run_flow_fromSlots (oldStep : OldStageCorrect) (newStep : NewStageCorrect) (source : Source)
    (count : ((program source).run Build.empty).2.primaryCount = 10) :
    Program.Flow Build.empty (program source) (fun _ => True) (fun _ => SourceHolds source)
      LayoutMeaning (LayoutProduced source) := by
  rw [program_eq_withPorts] at count ⊢
  obtain ⟨hf, hb⟩ := core_flow_fromSlots oldStep newStep Build.empty Build.scoped_empty source
  exact suffix_flow _ _ hf hb count

private theorem suffix_packing_rows (q : Program Layout) (get : Lookup)
    (count : ((withPorts q).run Build.empty).2.primaryCount = 10)
    (rows : ((withPorts q).run Build.empty).2.RowsHold get) :
    ∀ i, i < 9 → (multipackRow i ((publicWires ((withPorts q).run Build.empty).1).map Bit.lc)).Holds get := by
  let r := q.run Build.empty
  let bits := (publicWires r.1).map Bit.lc
  let t := ((packRows bits (List.range 9)).run r.2).2
  have d := densityRows_verified t (packRows_primaryCount _ _ (prePack_count count))
  simp only [withPorts, Program.run_bind, Program.run_pure] at rows ⊢
  exact fun i hi => packRows_row r.2 bits (List.range 9) get (d.extends.rowsHold rows) i (List.mem_range.mpr hi)

theorem run_packing_rows {source : Source} (get : Lookup)
    (count : ((program source).run Build.empty).2.primaryCount = 10)
    (rows : ((program source).run Build.empty).2.RowsHold get) :
    ∀ i, i < 9 → (multipackRow i ((publicWires ((program source).run Build.empty).1).map Bit.lc)).Holds get := by
  rw [program_eq_withPorts] at count rows ⊢
  exact suffix_packing_rows _ get count rows

end Zcash.Pools.Sprout.Circuit.JoinSplit
