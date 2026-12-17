module

public import Zcash.Experimental.NU8.Zip219.LegacyProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.V5.LocalityProofs
public import Zcash.Transaction.V6.LocalityProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Encoding.Fields
open Zcash.Transaction

/-- An actual indexed V5 block occurrence supplies an exactly bounded source
cursor and the decoder's facts, without any digest assumption. -/
theorem block_v5_source {raw : ByteArray} {block : Zcash.Block.Supported.View}
    {index : Nat} {view : V5.View}
    (parsed : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block)
    (member : block.transactions[index]? = some (.v5 view)) :
    let c := { view.cursor with limit := view.next.position }
    Zcash.Block.Supported.Occurs raw index view.span ∧
    c.bytes = raw ∧ c.position = view.span.start ∧ c.limit = view.span.stop ∧
    Source5 c (legacyFacts 5 view.branchId.toNat view.inputs view.sapling) ∧
    decode5 c = .ok (legacyFacts 5 view.branchId.toNat view.inputs view.sapling) := by
  have wire := (Zcash.Block.Supported.decodeExact_view_iff _ _).mp parsed
  have occurrence := wire.v5_transaction_at member
  have restricted := occurrence.1.restrict_exact
  have source : Source5 { view.cursor with limit := view.next.position }
      (legacyFacts 5 view.branchId.toNat view.inputs view.sapling) := by
    refine ⟨view.replaceSource { view.cursor with limit := view.next.position }, restricted, ?_⟩
    apply (legacyFields_iff _ _ _ _ _).mpr
    rfl
  exact ⟨Zcash.Block.Supported.occurs_v5_of_getElem? parsed member, occurrence.2.1,
    occurrence.1.2.1.symm, rfl, source, (decode5_iff _ _).mpr source⟩

/-- V6 uses the same original indexed block occurrence, including Ironwood in
its bounded transaction interval. -/
theorem block_v6_source {raw : ByteArray} {block : Zcash.Block.Supported.View}
    {index : Nat} {view : V6.View}
    (parsed : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block)
    (member : block.transactions[index]? = some (.v6 view)) :
    let c := { view.cursor with limit := view.next.position }
    Zcash.Block.Supported.Occurs raw index view.span ∧
    c.bytes = raw ∧ c.position = view.span.start ∧ c.limit = view.span.stop ∧
    Source6 c (legacyFacts 6 view.branchId.toNat view.inputs view.sapling) ∧
    decode6 c = .ok (legacyFacts 6 view.branchId.toNat view.inputs view.sapling) := by
  have wire := (Zcash.Block.Supported.decodeExact_view_iff _ _).mp parsed
  have occurrence := wire.v6_transaction_at member
  have restricted := occurrence.1.restrict_exact
  have source : Source6 { view.cursor with limit := view.next.position }
      (legacyFacts 6 view.branchId.toNat view.inputs view.sapling) := by
    refine ⟨view.replaceSource { view.cursor with limit := view.next.position }, restricted, ?_⟩
    apply (legacyFields_iff _ _ _ _ _).mpr
    rfl
  exact ⟨Zcash.Block.Supported.occurs_v6_of_getElem? parsed member, occurrence.2.1,
    occurrence.1.2.1.symm, rfl, source, (decode6_iff _ _).mpr source⟩

end Zcash.Experimental.NU8.Zip219
