module

public import Zcash.Transaction.Digest.V5.EffectsProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Pools
open Zcash.Transaction.SignatureDigest.V3 (orderedJoin_eq_foldr)

private theorem header_message_unique {view : Zcash.Transaction.V5.View} {left right : ByteArray}
    (a : HeaderMessage view left) (b : HeaderMessage view right) : left = right := by
  obtain ⟨av, ag, ab, al, ae, hv, hg, hb, hl, he, aj⟩ := a
  obtain ⟨bv, bg, bb, bl, be, kv, kg, kb, kl, ke, bj⟩ := b
  rw [orderedJoin_eq_foldr aj, orderedJoin_eq_foldr bj, hv.2.trans kv.2.symm,
    hg.2.trans kg.2.symm, hb.2.trans kb.2.symm, hl.2.trans kl.2.symm, he.2.trans ke.2.symm]

private theorem header_unique {view : Zcash.Transaction.V5.View} {left right : Node}
    (a : HeaderNodeSpec view left) (b : HeaderNodeSpec view right) : left = right := by
  obtain ⟨l, lm, rfl⟩ := a
  obtain ⟨r, rm, rfl⟩ := b
  rw [header_message_unique lm rm]

private theorem spend_compact_fields_unique {spends : List Sapling.WireV5.Spend.View}
    {left right : List ByteArray} (a : SaplingSpendCompactFields spends left)
    (b : SaplingSpendCompactFields spends right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [first.trans other.symm, ih rest]

private theorem spend_noncompact_field_unique {anchor : Zcash.Types.Hash32}
    {spend : Sapling.WireV5.Spend.View} {left right : ByteArray}
    (a : SaplingSpendNoncompactField anchor spend left)
    (b : SaplingSpendNoncompactField anchor spend right) : left = right := by
  obtain ⟨_, _, _, rfl, rfl, rfl, aj⟩ := a
  obtain ⟨_, _, _, rfl, rfl, rfl, bj⟩ := b
  exact (orderedJoin_eq_foldr aj).trans (orderedJoin_eq_foldr bj).symm

private theorem spend_noncompact_fields_unique {anchor : Zcash.Types.Hash32}
    {spends : List Sapling.WireV5.Spend.View} {left right : List ByteArray}
    (a : SaplingSpendNoncompactFields anchor spends left)
    (b : SaplingSpendNoncompactFields anchor spends right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [spend_noncompact_field_unique first other, ih rest]

private theorem output_compact_field_unique {bytes : ByteArray} {output : Sapling.WireV5.Output.View}
    {left right : ByteArray} (a : SaplingOutputCompactField bytes output left)
    (b : SaplingOutputCompactField bytes output right) : left = right := by
  obtain ⟨_, _, _, rfl, rfl, rfl, aj⟩ := a
  obtain ⟨_, _, _, rfl, rfl, rfl, bj⟩ := b
  exact (orderedJoin_eq_foldr aj).trans (orderedJoin_eq_foldr bj).symm

private theorem output_compact_fields_unique {bytes : ByteArray} {outputs : List Sapling.WireV5.Output.View}
    {left right : List ByteArray} (a : SaplingOutputCompactFields bytes outputs left)
    (b : SaplingOutputCompactFields bytes outputs right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [output_compact_field_unique first other, ih rest]

private theorem output_memo_fields_unique {bytes : ByteArray} {outputs : List Sapling.WireV5.Output.View}
    {left right : List ByteArray} (a : SaplingOutputMemoFields bytes outputs left)
    (b : SaplingOutputMemoFields bytes outputs right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [first.trans other.symm, ih rest]

private theorem output_noncompact_field_unique {bytes : ByteArray}
    {output : Sapling.WireV5.Output.View} {left right : ByteArray}
    (a : SaplingOutputNoncompactField bytes output left)
    (b : SaplingOutputNoncompactField bytes output right) : left = right := by
  obtain ⟨_, _, _, rfl, rfl, rfl, aj⟩ := a
  obtain ⟨_, _, _, rfl, rfl, rfl, bj⟩ := b
  exact (orderedJoin_eq_foldr aj).trans (orderedJoin_eq_foldr bj).symm

private theorem output_noncompact_fields_unique {bytes : ByteArray} {outputs : List Sapling.WireV5.Output.View}
    {left right : List ByteArray} (a : SaplingOutputNoncompactFields bytes outputs left)
    (b : SaplingOutputNoncompactFields bytes outputs right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [output_noncompact_field_unique first other, ih rest]

private theorem message_unique {Fields : List ByteArray → Prop}
    (unique : ∀ {l r}, Fields l → Fields r → l = r) {left right : ByteArray}
    (a : ∃ fields, Fields fields ∧ Zcash.Transaction.SignatureDigest.V3.OrderedJoin fields left)
    (b : ∃ fields, Fields fields ∧ Zcash.Transaction.SignatureDigest.V3.OrderedJoin fields right) : left = right := by
  obtain ⟨_, af, aj⟩ := a
  obtain ⟨_, bf, bj⟩ := b
  rw [orderedJoin_eq_foldr aj, orderedJoin_eq_foldr bj, unique af bf]

private theorem spends_unique {view : Zcash.Transaction.V5.View} {left right : Node}
    (a : SaplingSpendsNodeSpec view left) (b : SaplingSpendsNodeSpec view right) : left = right := by
  by_cases empty : view.sapling.spends = []
  · simp only [SaplingSpendsNodeSpec, empty, ite_true] at a b
    exact a.trans b.symm
  · simp only [SaplingSpendsNodeSpec, ite_eq_right empty] at a b
    obtain ⟨la, lc, ln, lcm, lnm, lap, lcs, lns, rfl, rfl, rfl⟩ := a
    obtain ⟨ra, rc, rn, rcm, rnm, rap, rcs, rns, rfl, rfl, rfl⟩ := b
    have sameAnchor : la = ra := Option.some.inj (lap.symm.trans rap)
    subst ra
    have c := message_unique (fun h k => spend_compact_fields_unique h k) lcs rcs
    have n := message_unique (fun h k => spend_noncompact_fields_unique h k) lns rns
    rw [c, n]

private theorem outputs_unique {view : Zcash.Transaction.V5.View} {left right : Node}
    (a : SaplingOutputsNodeSpec view left) (b : SaplingOutputsNodeSpec view right) : left = right := by
  by_cases empty : view.sapling.outputs = []
  · simp only [SaplingOutputsNodeSpec, empty, ite_true] at a b
    exact a.trans b.symm
  · simp only [SaplingOutputsNodeSpec, ite_eq_right empty] at a b
    obtain ⟨lc, lm, ln, lcm, lmm, lnm, lcs, lms, lns, rfl, rfl, rfl, rfl⟩ := a
    obtain ⟨rc, rm, rn, rcm, rmm, rnm, rcs, rms, rns, rfl, rfl, rfl, rfl⟩ := b
    have c := message_unique (fun h k => output_compact_fields_unique h k) lcs rcs
    have m := message_unique (fun h k => output_memo_fields_unique h k) lms rms
    have n := message_unique (fun h k => output_noncompact_fields_unique h k) lns rns
    rw [c, m, n]

private theorem sapling_unique {view : Zcash.Transaction.V5.View} {left right : Node}
    (a : SaplingNodeSpec view left) (b : SaplingNodeSpec view right) : left = right := by
  by_cases empty : view.sapling.spends = [] ∧ view.sapling.outputs = []
  · simp only [SaplingNodeSpec, empty] at a b
    exact a.trans b.symm
  · simp only [SaplingNodeSpec, ite_eq_right empty] at a b
    obtain ⟨ls, lo, lb, lbm, lss, los, lba, lbe, rfl⟩ := a
    obtain ⟨rs, ro, rb, rbm, rss, ros, rba, rbe, rfl⟩ := b
    have sameBalance : lb = rb := Option.some.inj (lba.symm.trans rba)
    subst rb
    rw [spends_unique lss rss, outputs_unique los ros, lbe.2.trans rbe.2.symm]

/-- Independent source meaning fixes all four named effect branches, including
all repeated source fields and each absent-versus-active tree distinction. -/
theorem ComponentsSpec.canonical {view : Zcash.Transaction.V5.View} {header transparent sapling orchard : Node}
    (source : ComponentsSpec view header transparent sapling orchard) :
    header = headerNode view ∧ transparent = transparentNode view ∧
      sapling = saplingNode view ∧ orchard = orchardNode view := by
  obtain ⟨wire, headerSource, transparentSource, saplingSource, orchardSource⟩ := source
  have canonical := components_spec_of_exact_source wire
  exact ⟨header_unique headerSource canonical.2.1, (transparentNode_spec_iff wire _).mp transparentSource,
    sapling_unique saplingSource canonical.2.2.2.1, (orchardNode_spec_iff wire _).mp orchardSource⟩

end Zcash.Transaction.Digest.V5
