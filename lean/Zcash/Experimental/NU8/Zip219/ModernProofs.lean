module

public import Zcash.Experimental.NU8.Zip219.ModernExec
public import Zcash.Transaction.V7.Shielded.ProjectionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Encoding.Fields Zcash.Transaction.V7 Shielded.Laws

theorem coinbase7_iff (v : Envelope.View) :
    coinbase7 v = true ↔ ∃ e ∈ v.effects, e.item.key.typeId = 1 := by
  simp [coinbase7, List.any_eq_true]

theorem modernFields_iff (v : Envelope.View) (s : Option SaplingEntry) (f : Facts) :
    ModernFields v s f ↔ facts7 v s = f := by
  have coin : (f.coinbase = true ↔ coinbase7 v = true) ↔ f.coinbase = coinbase7 v := by
    cases f.coinbase <;> cases coinbase7 v <;> simp
  simp only [ModernFields, ← coinbase7_iff, coin]
  cases f <;> cases s <;> simp [facts7, eq_comm, and_assoc, and_left_comm, and_comm]

theorem decode7_iff (c : Cursor) (f : Facts) : decode7 c = .ok f ↔ Source7 c f := by
  have known (v : Envelope.View) : (v.join 2).variant.all (· == 0) = true ↔ supportedSapling v := by
    unfold supportedSapling
    cases (v.join 2).variant <;> simp
  simp only [decode7, bind_ok, Prod.exists, map_ok, guard_ok, pure_ok, known,
    Envelope.decodeExact_iff, Shielded.selectSapling_iff, Source7, modernFields_iff]
  constructor
  · rintro ⟨v,n,⟨wire,last⟩,variant,s,⟨selected,cost⟩,fields⟩
    exact ⟨v,n,s,wire,last,variant,selected,cost,fields⟩
  · rintro ⟨v,n,s,wire,last,variant,selected,cost,fields⟩
    exact ⟨v,n,⟨wire,last⟩,variant,s,⟨selected,cost⟩,fields⟩

/-- Even a variant found *only* in the delta map is not absence. -/
theorem unsupported_variant {c n : Cursor} {v : Envelope.View} {k : Envelope.Key}
    (wire : Envelope.ViewWireSpec c v n) (last : n.position = c.limit)
    (mem : k ∈ Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths)
    (sapling : k.typeId = 2) (unknown : k.variant ≠ 0) :
    decode7 c = .error .unsupportedSapling := by
  have joined := wire.join_variant mem
  rw [sapling] at joined
  have read := (Envelope.decodeExact_iff ..).2 ⟨wire,last⟩
  simp [decode7, read, Except.mapError, bind, Except.bind, joined, unknown]

theorem absent_original_maps {c : Cursor} {f : Facts} (src : Source7 c f) (absent : f.present = false) :
    f.balance = 0 ∧ f.outputs = 0 ∧ ∃ v n, Envelope.ViewWireSpec c v n ∧ n.position = c.limit ∧
      ∀ k ∈ Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths, k.typeId ≠ 2 := by
  obtain ⟨v,n,s,wire,last,known,sel,_,fields⟩ := src
  cases s with
  | some x => simp [ModernFields, absent] at fields
  | none =>
    have missing : (v.join 2).variant = none := known.resolve_right sel
    have read := (modernFields_iff ..).1 fields
    subst f
    refine ⟨rfl,rfl,v,n,wire,last,?_⟩
    intro k mem id
    have joined := wire.join_variant mem
    rw [id, missing] at joined
    contradiction

/-- Both payloads and the optional *physical* signed value are owned by the
same original envelope. The no-delta alternative retains all Output records. -/
theorem selected_balance_source {c : Cursor} {f : Facts} (src : Source7 c f) (has : f.present = true) :
    ∃ (v : Envelope.View) (n : Cursor) (s : SaplingEntry), Envelope.ViewWireSpec c v n ∧ n.position = c.limit ∧
      s.owner.Original v 2 ∧ Shielded.Sapling.BodySpec s.owner.effectCursor s.owner.authCursor s.body ∧
      v.effects[s.owner.effect.1]? = some s.owner.effect.2 ∧
      v.auths[s.owner.auth.1]? = some s.owner.auth.2 ∧
      f.outputs = s.body.effects.outputs.length ∧ f.spends = s.body.effects.spends.length ∧
      ((f.physical = none ∧ (∀ d ∈ v.deltas, d.item.key.typeId ≠ 2) ∧ f.balance = 0) ∨
        ∃ (i : Nat) (d : Envelope.Located Int), v.deltas[i]? = some d ∧ d.item.key = ⟨2,0⟩ ∧ f.physical = some d.item.body ∧
          f.balance = signedI64Value c.bytes d.valueSpan.start ∧ f.balance ≠ 0) := by
  obtain ⟨v,n,s,wire,last,_,sel,_,fields⟩ := src
  cases s with
  | none => simp [ModernFields, has] at fields
  | some s =>
    have read := (modernFields_iff ..).1 fields
    subst f
    have orig : s.owner.Original v 2 := sel.1
    have records := orig.records wire
    refine ⟨v,n,s,wire,last,orig,sel.2,records.1,records.2.1,rfl,rfl,?_⟩
    rcases orig.balance_source wire with ⟨missing,omitted,zero⟩ | ⟨i,d,entry,idx,key,_,signed,nz⟩
    · exact .inl ⟨by simp [facts7, Shielded.Owner.physical, missing], omitted, zero⟩
    · exact .inr ⟨i,d,idx,key,by simp [facts7, Shielded.Owner.physical, entry],signed,nz⟩

end Zcash.Experimental.NU8.Zip219
