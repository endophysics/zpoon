module

public import Zcash.Experimental.NU8.Block.WireProofs
public import Zcash.Transaction.V7.Envelope.PayloadProofs
public import Zcash.Transaction.V7.Envelope.Proofs
public import Zcash.Transaction.V7.Transparent.ProjectionProofs
public import Zcash.Transaction.V7.Shielded.ProjectionProofs
public import Zcash.Transaction.Digest.V7.Source

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Wire

open Zcash.Encoding.Fields
abbrev Block := Zcash.Experimental.NU8.Block.Wire.View

/-- The bound is derived from the independent block grammar, not from a
successful budgeted decoder or a supplied count summary. It holds for prefixes
as well as exact blocks. -/
theorem block_transactions_bound {c n : Cursor} {v : Block}
    (wire : Zcash.Experimental.NU8.Block.Wire.ViewWireSpec c v n) :
    v.transactions.length ≤ c.remaining / 10 := by
  simpa [Zcash.Experimental.NU8.Block.Wire.minimumTransactionBytes] using
    (Zcash.Block.Framing.WireSpec.default_budget wire (by decide)
      Zcash.Experimental.NU8.Block.Wire.txMinimum)

/-- In particular this is the interface for an independently exactly framed
original byte array. -/
theorem exact_block_transactions_bound {raw : ByteArray} {v : Block}
    (wire : Zcash.Experimental.NU8.Block.Wire.ViewWireSpec
      ⟨raw, 0, raw.size⟩ v ⟨raw, raw.size, raw.size⟩) :
    v.transactions.length ≤ raw.size / 10 := by
  simpa [Cursor.remaining] using block_transactions_bound wire

theorem block_prefix_budget_mono {small large : Nat} {c n : Cursor} {v : Block}
    (decoded : Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget small c = .ok (v, n))
    (more : small ≤ large) :
    Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget large c = .ok (v, n) := by
  obtain ⟨wire, fit⟩ := (Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget_iff _ _ _ _).1 decoded
  exact (Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget_iff _ _ _ _).2
    ⟨wire, Nat.le_trans fit more⟩

theorem block_exact_budget_mono {small large : Nat} {c : Cursor} {v : Block}
    (decoded : Zcash.Experimental.NU8.Block.Wire.decodeExactWithBudget small c = .ok v)
    (more : small ≤ large) :
    Zcash.Experimental.NU8.Block.Wire.decodeExactWithBudget large c = .ok v := by
  obtain ⟨wire, fit⟩ := (Zcash.Experimental.NU8.Block.Wire.decodeExactWithBudget_iff _ _ _).1 decoded
  exact (Zcash.Experimental.NU8.Block.Wire.decodeExactWithBudget_iff _ _ _).2
    ⟨wire, Nat.le_trans fit more⟩

/-- This is the actual shared guard used by block framing, V7 maps and V7
vectors. An infeasible count is classified as truncation before the budget
check or the element loop, even if it also exceeds the budget. -/
theorem counted_infeasible {α ε δ : Type} (width budget count : Nat)
    (reader : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (onFieldError : DecodeError → δ) (c : Cursor)
    (positive : 0 < width) (tooLong : c.remaining < count * width) :
    readCountedBody width budget count reader onError onFieldError c =
      .error (onFieldError .truncated) := by
  simp [readCountedBody, Nat.ne_of_gt positive, Nat.not_le_of_gt tooLong]

/-- A feasible count over the explicit allowance is refused before the loop. -/
theorem counted_over_budget {α ε δ : Type} (width budget count : Nat)
    (reader : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (onFieldError : DecodeError → δ) (c : Cursor)
    (positive : 0 < width) (fits : count * width ≤ c.remaining) (over : budget < count) :
    readCountedBody width budget count reader onError onFieldError c =
      .error (onFieldError .resourceRefused) := by
  simp [readCountedBody, Nat.ne_of_gt positive, fits, Nat.not_le_of_gt over]

/-- The block reader first reads the header and canonical count. A count that
cannot fit the remaining transaction extent is malformed, not a budget
refusal, and no transaction callback is entered. -/
theorem block_infeasible_count {c afterHeader afterCount : Cursor}
    {header : Zcash.Header.Wire.View} {count budget : Nat}
    (headerRead : Zcash.Header.Wire.decodePrefix c = .ok (header, afterHeader))
    (countRead : readCompactSize64 afterHeader = .ok (count, afterCount))
    (tooLong : afterCount.remaining < count * 10) :
    Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget budget c =
      .error (.malformed .truncated) := by
  simp [Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget,
    Zcash.Experimental.NU8.Block.Wire.minimumTransactionBytes,
    Zcash.Block.Framing.decodePrefixWithBudget, headerRead, countRead, bind,
    Except.bind, Except.mapError, readCountedBody, Nat.not_le_of_gt tooLong,
    Zcash.Block.Framing.fieldError]

theorem block_over_budget {c afterHeader afterCount : Cursor}
    {header : Zcash.Header.Wire.View} {count budget : Nat}
    (headerRead : Zcash.Header.Wire.decodePrefix c = .ok (header, afterHeader))
    (countRead : readCompactSize64 afterHeader = .ok (count, afterCount))
    (fits : count * 10 ≤ afterCount.remaining) (over : budget < count) :
    Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget budget c =
      .error .resourceRefused := by
  simp [Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget,
    Zcash.Experimental.NU8.Block.Wire.minimumTransactionBytes,
    Zcash.Block.Framing.decodePrefixWithBudget, headerRead, countRead, bind,
    Except.bind, Except.mapError, readCountedBody, fits, Nat.not_le_of_gt over,
    Zcash.Block.Framing.fieldError]

/-- An oversized opaque payload is refused before any source slice is made. -/
theorem bytes_truncated (count : Nat) (c : Cursor)
    (valid : c.Valid) (tooLong : c.remaining < count) :
    readBytes count c = .error .truncated := by
  simp [readBytes, consume, valid, Nat.not_le_of_gt tooLong, bind, Except.bind]

/-- An observation of precisely the element calls made by the production
loop, including the failing call. The accumulator and error handler are the
same as in `readCountedLoop`; no callback is invoked after a failure. -/
def measuredLoop {α ε δ : Type} (count : Nat)
    (reader : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (cursor : Cursor) (reversed : List α) : Except δ (List α × Cursor) × Nat :=
  match count with
  | 0 => (.ok (reversed.reverse, cursor), 0)
  | count + 1 =>
      match reader cursor with
      | .error error => (.error (onError reversed error), 1)
      | .ok (value, next) =>
          let result := measuredLoop count reader onError next (value :: reversed)
          (result.1, result.2 + 1)

/-- The observation erases to the actual decoder and bounds all executed
prefixes, including a failure at any element. -/
theorem measuredLoop_refines {α ε δ : Type} (count : Nat)
    (reader : Cursor → Except ε (α × Cursor)) (onError : List α → ε → δ)
    (cursor : Cursor) (reversed : List α) :
    (measuredLoop count reader onError cursor reversed).1 =
        readCountedLoop count reader onError cursor reversed ∧
      (measuredLoop count reader onError cursor reversed).2 ≤ count := by
  induction count generalizing cursor reversed with
  | zero => simp [measuredLoop, readCountedLoop]
  | succ count ih =>
      cases h : reader cursor with
      | error error => simp [measuredLoop, readCountedLoop, h]
      | ok pair =>
          obtain ⟨value, next⟩ := pair
          have step := ih next (value :: reversed)
          simp only [measuredLoop, readCountedLoop, h]
          exact ⟨step.1, by omega⟩

/-- Prefix and exact decoders use the same transaction-count selector. This
is an operational count cap only; it is not a byte, allocation, or time cap. -/
def blockCountBudget (c : Cursor) : Nat := c.remaining / 10

theorem block_source_with_selected_budget {c n : Cursor} {v : Block}
    (wire : Zcash.Experimental.NU8.Block.Wire.ViewWireSpec c v n) :
    Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget (blockCountBudget c) c =
      .ok (v, n) :=
  (Zcash.Experimental.NU8.Block.Wire.decodePrefixWithBudget_iff _ _ _ _).2
    ⟨wire, block_transactions_bound wire⟩

/-- A generic source-level vector bound. It applies to each of the actual V7
counted vector readers with its proven element minimum; it does not rely on
success, a count cap, or a separately asserted trace bound. -/
theorem vector_bound {α : Type} {element : Cursor → α → Cursor → Prop}
    {width : Nat} {c n : Cursor} {xs : List α}
    (positive : 0 < width) (minimum : ElementMinimum width element)
    (wire : CountedSpec element c xs n) : xs.length ≤ c.remaining / width := by
  exact (Nat.le_div_iff_mul_le positive).2 (countedSpec_minimum_le_remaining minimum wire)

namespace V7

open Zcash.Transaction.V7

/-- Instantiations for the actual V7 effect-vector element grammars. The
cursor here is the original cursor at the vector's own count prefix. -/
theorem transparent_inputs_bound {c n : Cursor}
    {xs : List Transparent.InputView}
    (wire : CountedSpec Transparent.InputSpec c xs n) :
    xs.length ≤ c.remaining / 40 :=
  vector_bound (by decide) Transparent.inputMinimum wire

theorem transparent_pq_outputs_bound {c n : Cursor}
    {xs : List Transparent.PQView}
    (wire : CountedSpec Transparent.PQSpec c xs n) :
    xs.length ≤ c.remaining / 42 :=
  vector_bound (by decide) Transparent.pqMinimum wire

theorem sapling_spends_bound {c n : Cursor}
    {xs : List Zcash.Pools.Sapling.WireV5.Spend.View}
    (wire : CountedSpec Zcash.Pools.Sapling.WireV5.Spend.ViewWireSpec c xs n) :
    xs.length ≤ c.remaining / 96 :=
  vector_bound (by decide) Zcash.Pools.Sapling.WireV5.Spend.elementMinimum wire

theorem sapling_outputs_bound {c n : Cursor}
    {xs : List Zcash.Pools.Sapling.WireV5.Output.View}
    (wire : CountedSpec Zcash.Pools.Sapling.WireV5.Output.ViewWireSpec c xs n) :
    xs.length ≤ c.remaining / 756 :=
  vector_bound (by decide) Zcash.Pools.Sapling.WireV5.Output.elementMinimum wire

theorem protocol_actions_bound {c n : Cursor}
    {xs : List Zcash.Pools.Orchard.WireV5.Action.View}
    (wire : CountedSpec Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec c xs n) :
    xs.length ≤ c.remaining / 820 :=
  vector_bound (by decide) Zcash.Pools.Orchard.WireV5.Action.elementMinimum wire

private theorem counted_position {α : Type} {element : Cursor → α → Cursor → Prop}
    {width : Nat} {c n : Cursor} {xs : List α}
    (positive : 0 < width) (minimum : ElementMinimum width element)
    (wire : CountedSpec element c xs n) :
    c.position + xs.length ≤ n.position := by
  obtain ⟨count, after, compact, length, steps⟩ := wire
  have first := compact.consumes.advances.position_le
  have last := steps_minimum_bound minimum steps
  have widthBound := Nat.mul_le_mul_left count positive
  simp only [Nat.mul_one] at widthBound
  omega

private theorem transparent_effects_cost {c n : Cursor} {e : Transparent.Effects}
    (wire : Transparent.EffectsSpec c e n) : e.cost ≤ c.remaining := by
  obtain ⟨a, b, d, f, ins, outs, pins, pouts, lock⟩ := wire
  have p := counted_position (by decide) Transparent.inputMinimum ins
  have q := counted_position (by decide) Zcash.Transaction.Transparent.Wire.outputWireMinimum outs
  have r := counted_position (by decide) Transparent.inputMinimum pins
  have s := counted_position (by decide) Transparent.pqMinimum pouts
  have a1 := ins.advances Transparent.inputMinimum
  have a2 := outs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  have a3 := pins.advances Transparent.inputMinimum
  have a4 := pouts.advances Transparent.pqMinimum
  have limit1 := a1.2.2.1
  have limit2 := a2.2.2.1
  have limit3 := a3.2.2.1
  have endBound := a4.2.2.2.2
  have valid := a1.1.1
  dsimp [Transparent.Effects.cost, Cursor.remaining]
  omega

private theorem sapling_effects_cost {c n : Cursor} {e : Shielded.Sapling.Effects}
    (wire : Shielded.Sapling.EffectsSpec c e n) : e.cost ≤ c.remaining := by
  obtain ⟨a, spends, outputs⟩ := wire
  have p := counted_position (by decide) Zcash.Pools.Sapling.WireV5.Spend.elementMinimum spends
  have q := counted_position (by decide) Zcash.Pools.Sapling.WireV5.Output.elementMinimum outputs
  have a1 := spends.advances Zcash.Pools.Sapling.WireV5.Spend.elementMinimum
  have a2 := outputs.advances Zcash.Pools.Sapling.WireV5.Output.elementMinimum
  have limit1 := a1.2.2.1
  have endBound := a2.2.2.2.2
  have valid := a1.1.1
  dsimp [Shielded.Sapling.Effects.cost, Cursor.remaining]
  omega

private theorem protocol_effects_cost {c n : Cursor} {e : Shielded.Protocol.Effects}
    (wire : Shielded.Protocol.EffectsSpec c e n) : e.actions.length ≤ c.remaining := by
  obtain ⟨a, actions, flags⟩ := wire
  have h := countedSpec_minimum_le_remaining
    Zcash.Pools.Orchard.WireV5.Action.elementMinimum actions
  change e.actions.length * 820 ≤ c.remaining at h
  omega

/-- Item limits follow from the selected original effect payload, not from a
caller-provided summary or a successful budgeted digest decode. -/
theorem allowed {c : Cursor} {j : Zcash.Transaction.Digest.V7.Joined} {cap : Nat}
    (h : Zcash.Transaction.Digest.V7.Source c j) (enough : c.remaining ≤ cap) :
    Zcash.Transaction.Digest.V7.Allowed cap j := by
  obtain ⟨n, wire, endpoint⟩ := h.envelope
  have cursorEq := wire.1
  have outer := wire.default_allows
  have transparentBound :
      j.transparent.elim 0 (fun x => x.body.effects.cost) ≤ c.remaining := by
    cases t : j.transparent with
    | none => simp
    | some x =>
      obtain ⟨owner, body⟩ := h.transparent x t
      obtain ⟨_, _, _, _, lower, upper, _, _⟩ := owner.effect_record wire
      have cost := transparent_effects_cost body.1
      simp only [Option.elim_some]
      dsimp [Cursor.remaining] at cost ⊢
      omega
  have saplingBound :
      Shielded.cost Shielded.saplingCost j.shielded.sapling ≤ c.remaining := by
    cases t : j.shielded.sapling with
    | none => simp [Shielded.cost]
    | some x =>
      have selection := h.shielded.sapling
      rw [t] at selection
      obtain ⟨owner, body⟩ := selection
      have wire' : Envelope.ViewWireSpec c j.shielded.envelope n := by
        simpa [h.shieldedEnvelope] using wire
      obtain ⟨_, _, _, _, _, _, _, _, lower, upper, _, _⟩ := owner.records wire'
      have cost := sapling_effects_cost body.1
      simp only [Shielded.cost, Option.elim_some, Shielded.saplingCost]
      dsimp [Cursor.remaining] at cost ⊢
      omega
  have orchardBound :
      Shielded.cost Shielded.protocolCost j.shielded.orchard ≤ c.remaining := by
    cases t : j.shielded.orchard with
    | none => simp [Shielded.cost]
    | some x =>
      have selection := h.shielded.orchard
      rw [t] at selection
      obtain ⟨owner, body⟩ := selection
      have wire' : Envelope.ViewWireSpec c j.shielded.envelope n := by
        simpa [h.shieldedEnvelope] using wire
      obtain ⟨_, _, _, _, _, _, _, _, lower, upper, _, _⟩ := owner.records wire'
      have cost := protocol_effects_cost body.1
      simp only [Shielded.cost, Option.elim_some, Shielded.protocolCost]
      dsimp [Cursor.remaining] at cost ⊢
      omega
  have ironwoodBound :
      Shielded.cost Shielded.protocolCost j.shielded.ironwood ≤ c.remaining := by
    cases t : j.shielded.ironwood with
    | none => simp [Shielded.cost]
    | some x =>
      have selection := h.shielded.ironwood
      rw [t] at selection
      obtain ⟨owner, body⟩ := selection
      have wire' : Envelope.ViewWireSpec c j.shielded.envelope n := by
        simpa [h.shieldedEnvelope] using wire
      obtain ⟨_, _, _, _, _, _, _, _, lower, upper, _, _⟩ := owner.records wire'
      have cost := protocol_effects_cost body.1
      simp only [Shielded.cost, Option.elim_some, Shielded.protocolCost]
      dsimp [Cursor.remaining] at cost ⊢
      omega
  simpa only [Zcash.Transaction.Digest.V7.Allowed, cursorEq] using
    (show c.remaining ≤ cap ∧ (Envelope.Budget.forCursor c).Allows j.envelope ∧
      j.transparent.elim 0 (fun x => x.body.effects.cost) ≤ c.remaining ∧
      Shielded.cost Shielded.saplingCost j.shielded.sapling ≤ c.remaining ∧
      Shielded.cost Shielded.protocolCost j.shielded.orchard ≤ c.remaining ∧
      Shielded.cost Shielded.protocolCost j.shielded.ironwood ≤ c.remaining from
      ⟨enough, outer, transparentBound, saplingBound, orchardBound, ironwoodBound⟩)

/-- Default V7 caps cover all three maps and all opaque payloads from the
original envelope extent. The payload sum bounds one materialization of each
retained effect and authorization body, not repeated downstream copies. -/
theorem envelope_source_budget {c n : Cursor} {v : Envelope.View}
    (wire : Envelope.ViewWireSpec c v n) :
    v.deltas.length ≤ c.remaining ∧
    v.effects.length ≤ c.remaining - v.deltas.length ∧
    v.auths.length ≤ c.remaining - (v.deltas.length + v.effects.length) ∧
    (∀ l ∈ v.effects, l.item.body.length ≤ c.remaining) ∧
    (∀ l ∈ v.auths, l.item.body.length ≤ c.remaining) ∧
    Envelope.payloadBytes v.effects + Envelope.payloadBytes v.auths ≤ c.remaining := by
  have h := wire.default_allows
  simp only [Envelope.Budget.Allows, Envelope.Budget.forCursor, Envelope.Budget.cap,
    Envelope.Budget.Payloads, Nat.le_min] at h
  exact ⟨h.1.1, h.2.1.2, h.2.2.1.2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A source-derived envelope selector, independently bounding entry count,
individual payload size and the sum of payload sizes. -/
def envelopeBudget (c : Cursor) : Envelope.Budget := Envelope.Budget.forCursor c

theorem envelope_source_with_selected_budget {c n : Cursor} {v : Envelope.View}
    (wire : Envelope.ViewWireSpec c v n) :
    Envelope.decodePrefixWithBudget (envelopeBudget c) c = .ok (v, n) :=
  (Envelope.decodePrefixWithBudget_iff _ _ _ _).2 ⟨wire, wire.default_allows⟩

theorem envelope_exact_with_selected_budget {c n : Cursor} {v : Envelope.View}
    (wire : Envelope.ViewWireSpec c v n) (last : n.position = c.limit) :
    Envelope.decodeExactWithBudget (envelopeBudget c) c = .ok (v, n) :=
  (Envelope.decodeExactWithBudget_iff _ _ _ _).2 ⟨wire, wire.default_allows, last⟩

/-- V7 map counts are checked after reading their canonical count word and
before reading even one record. -/
theorem map_infeasible {α : Type} (width cap count : Nat)
    (reader : Cursor → Except Envelope.Error (α × Cursor)) (c after : Cursor)
    (countRead : readCompactSize64 c = .ok (count, after))
    (positive : 0 < width) (tooLong : after.remaining < count * width) :
    Envelope.readMap width cap reader c =
      .error (Envelope.fieldError c .truncated) := by
  simp [Envelope.readMap, countRead, bind, Except.bind, Except.mapError,
    counted_infeasible width cap count reader (fun _ err => err)
      (Envelope.fieldError c) after positive tooLong]

theorem map_over_budget {α : Type} (width cap count : Nat)
    (reader : Cursor → Except Envelope.Error (α × Cursor)) (c after : Cursor)
    (countRead : readCompactSize64 c = .ok (count, after))
    (positive : 0 < width) (fits : count * width ≤ after.remaining) (over : cap < count) :
    Envelope.readMap width cap reader c =
      .error (Envelope.fieldError c .resourceRefused) := by
  simp [Envelope.readMap, countRead, bind, Except.bind, Except.mapError,
    counted_over_budget width cap count reader (fun _ err => err)
      (Envelope.fieldError c) after positive fits over]

/-- Original payload scopes preserve their owner and backing array. -/
theorem payload_owned {c n : Cursor} {v : Envelope.View} {l : Envelope.Located Span}
    (wire : Envelope.ViewWireSpec c v n) (member : l ∈ v.effects ∨ l ∈ v.auths) :
    (Envelope.payloadCursor v l).Valid ∧
    c.position ≤ l.item.body.start ∧ l.item.body.stop ≤ n.position ∧
    (Envelope.payloadCursor v l).bytes = c.bytes ∧
    (Envelope.payloadCursor v l).position = l.item.body.start ∧
    (Envelope.payloadCursor v l).limit = l.item.body.stop :=
  wire.payload_scope member

/-- Payload handoff success is exact, not merely a prefix result. -/
theorem payload_exact {α : Type} {v : Envelope.View} {l : Envelope.Located Span}
    {read : Cursor → Except DecodeError (α × Cursor)} {value : α}
    (decoded : Envelope.runPayload v l read = .ok value) :
    ∃ next, read (Envelope.payloadCursor v l) = .ok (value, next) ∧
      next.bytes = v.cursor.bytes ∧ next.limit = l.item.body.stop ∧
      next.position = l.item.body.stop :=
  Envelope.runPayload_success decoded

end V7
end Zcash.Experimental.NU8.Resources.Wire
