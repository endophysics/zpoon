module
import all Init.Data.String.Defs

public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.Digest.V5.EffectsTransparentProofs
public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Transaction.SignatureDigest.V3 (OrderedJoin orderedJoin_foldr orderedJoin_eq_foldr
  leBytes_appendLE i64Bytes_appendI64)

abbrev Action := Orchard.WireV5.Action.View

private def compact (bytes out : ByteArray) (action : Action) : ByteArray :=
  let out := appendHash (appendHash (appendHash out action.nullifier) action.cmx) action.ephemeralKey
  out.fastAppend (bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52))

private def memo (bytes out : ByteArray) (action : Action) : ByteArray :=
  out.fastAppend (bytes.extract (action.encCiphertext.start + 52) (action.encCiphertext.start + 564))

private def noncompact (bytes out : ByteArray) (action : Action) : ByteArray :=
  let out := appendHash (appendHash out action.cv) action.rk
  let out := out.fastAppend (bytes.extract (action.encCiphertext.start + 564) (action.encCiphertext.start + 580))
  out.fastAppend (bytes.extract action.outCiphertext.start action.outCiphertext.stop)

private theorem compact_iff (bytes : ByteArray) (action : Action) (field : ByteArray) :
    OrchardActionCompactField bytes action field ↔ field = compact bytes ByteArray.empty action := by
  let part := bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52)
  constructor
  · rintro ⟨n, x, e, c, rfl, rfl, rfl, rfl, joined⟩
    simpa [compact, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc] using orderedJoin_eq_foldr joined
  · rintro rfl
    refine ⟨_, _, _, part, rfl, rfl, rfl, ?_⟩
    simpa [compact, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc, part] using
      orderedJoin_foldr [action.nullifier.toWireBytes, action.cmx.toWireBytes, action.ephemeralKey.toWireBytes, part]

private theorem noncompact_iff (bytes : ByteArray) (action : Action) (field : ByteArray) :
    OrchardActionNoncompactField bytes action field ↔ field = noncompact bytes ByteArray.empty action := by
  let part := bytes.extract (action.encCiphertext.start + 564) (action.encCiphertext.start + 580)
  let outgoing := bytes.extract action.outCiphertext.start action.outCiphertext.stop
  constructor
  · rintro ⟨c, r, t, o, rfl, rfl, rfl, rfl, joined⟩
    simpa [noncompact, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc] using orderedJoin_eq_foldr joined
  · rintro rfl
    refine ⟨_, _, part, outgoing, rfl, rfl, rfl, rfl, ?_⟩
    simpa [noncompact, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc, part, outgoing] using
      orderedJoin_foldr [action.cv.toWireBytes, action.rk.toWireBytes, part, outgoing]

private theorem compact_fields (bytes : ByteArray) (actions : List Action) (fields : List ByteArray) :
    OrchardActionCompactFields bytes actions fields ↔ fields = actions.map (compact bytes ByteArray.empty) := by
  constructor
  · intro original
    induction original with
    | nil => rfl
    | cons first _ ih => simp only [List.map_cons, (compact_iff _ _ _).mp first, ih]
  · rintro rfl
    induction actions with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ((compact_iff _ _ _).mpr rfl) ih

private theorem memo_fields (bytes : ByteArray) (actions : List Action) (fields : List ByteArray) :
    OrchardActionMemoFields bytes actions fields ↔ fields = actions.map (memo bytes ByteArray.empty) := by
  constructor
  · intro original
    induction original with
    | nil => rfl
    | cons first _ ih =>
        simp only [OrchardActionMemoField] at first
        simp [List.map_cons, memo, ByteArray.fastAppend_eq, first, ih]
  · rintro rfl
    induction actions with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (by simp [OrchardActionMemoField, memo, ByteArray.fastAppend_eq]) ih

private theorem noncompact_fields (bytes : ByteArray) (actions : List Action) (fields : List ByteArray) :
    OrchardActionNoncompactFields bytes actions fields ↔ fields = actions.map (noncompact bytes ByteArray.empty) := by
  constructor
  · intro original
    induction original with
    | nil => rfl
    | cons first _ ih => simp only [List.map_cons, (noncompact_iff _ _ _).mp first, ih]
  · rintro rfl
    induction actions with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ((noncompact_iff _ _ _).mpr rfl) ih

private theorem message_iff (write : ByteArray → Action → ByteArray) (actions : List Action)
    (appends : ∀ acc act, write acc act = acc ++ write ByteArray.empty act)
    (relative : List ByteArray → Prop)
    (canonical : ∀ fields, relative fields ↔ fields = actions.map (write ByteArray.empty))
    (bytes : ByteArray) :
    (∃ fields, relative fields ∧ OrderedJoin fields bytes) ↔ bytes = actions.foldl write ByteArray.empty := by
  rw [foldl_effect_fields write appends, ByteArray.empty_append]
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, (canonical fields).mp source]
  · rintro rfl
    exact ⟨_, (canonical _).mpr rfl, orderedJoin_foldr _⟩

theorem orchard_compact_message_iff (source : ByteArray) (actions : List Action) (bytes : ByteArray) :
    OrchardActionCompactMessage source actions bytes ↔ bytes = orchardActionCompactMessage source actions :=
  message_iff (compact source) actions (by
    intro out action
    simp [compact, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc])
    (OrchardActionCompactFields source actions) (compact_fields source actions) bytes

theorem orchard_memo_message_iff (source : ByteArray) (actions : List Action) (bytes : ByteArray) :
    OrchardActionMemoMessage source actions bytes ↔ bytes = orchardActionMemoMessage source actions :=
  message_iff (memo source) actions (by
    intro out action
    simp [memo, ByteArray.fastAppend_eq])
    (OrchardActionMemoFields source actions) (memo_fields source actions) bytes

theorem orchard_noncompact_message_iff (source : ByteArray) (actions : List Action) (bytes : ByteArray) :
    OrchardActionNoncompactMessage source actions bytes ↔ bytes = orchardActionNoncompactMessage source actions :=
  message_iff (noncompact source) actions (by
    intro out action
    simp [noncompact, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc])
    (OrchardActionNoncompactFields source actions) (noncompact_fields source actions) bytes

private theorem orchardSource {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    ∃ begin, Orchard.WireV5.ViewWireSpec begin view.orchard next := by
  obtain ⟨_, _, _, _, _, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, beforeOrchard, _, _, _, _, _, _, source⟩ := body
  exact ⟨beforeOrchard, source⟩

private theorem orchardTail {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) (active : view.orchard.actions ≠ []) :
    ∃ tail, view.orchard.tail = some tail ∧ I64InRange tail.balance := by
  obtain ⟨_, _, _, afterActions, _, source⟩ := orchardSource wire
  cases actions : view.orchard.actions with
  | nil => exact (active actions).elim
  | cons action rest =>
    cases tail : view.orchard.tail with
    | none => simp [actions, tail] at source
    | some value =>
      simp only [actions, tail, List.length_cons] at source
      obtain ⟨_, _, _, afterFlags, _, _, _, _, _, _, _, amount, _⟩ := source
      exact ⟨value, rfl, I64Spec_value_range amount⟩

private theorem orchardNode_active (view : Zcash.Transaction.V5.View) (tail : Orchard.WireV5.Tail.View)
    (active : view.orchard.actions ≠ []) (present : view.orchard.tail = some tail) :
    orchardNode view = Node.parent .v5Orchard (domain "ZTxIdOrchardHash")
      [Node.leaf .v5OrchardCompact (domain "ZTxIdOrcActCHash") (orchardActionCompactMessage view.bytes view.orchard.actions),
       Node.leaf .v5OrchardMemos (domain "ZTxIdOrcActMHash") (orchardActionMemoMessage view.bytes view.orchard.actions),
       Node.leaf .v5OrchardNoncompact (domain "ZTxIdOrcActNHash") (orchardActionNoncompactMessage view.bytes view.orchard.actions)]
      (suffix := appendLE ByteArray.empty 1 tail.flags.toNat ++ appendI64 ByteArray.empty tail.balance ++
        tail.anchor.toWireBytes) := by
  cases actions : view.orchard.actions with
  | nil => exact (active actions).elim
  | cons action rest =>
    simp only [orchardNode, actions, present, appendHash, ByteArray.fastAppend_eq]
    rw [appendI64_prefix (appendLE ByteArray.empty 1 tail.flags.toNat)]

/-- The active Orchard tree uses the original flags, signed balance and anchor
in its suffix. An absent bundle is an empty leaf in the same parent domain. -/
theorem orchardNode_spec_iff {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) (node : Node) :
    OrchardNodeSpec view node ↔ node = orchardNode view := by
  by_cases empty : view.orchard.actions = []
  · simp [OrchardNodeSpec, orchardNode, empty]
  · obtain ⟨tail, present, range⟩ := orchardTail wire empty
    have flagBytes := leBytes_appendLE 1 tail.flags.toNat (by
      simpa [LEValueInRange] using tail.flags.toNat_lt_size)
    have balanceBytes := i64Bytes_appendI64 tail.balance range
    unfold OrchardNodeSpec
    simp only [empty, ite_false]
    rw [orchardNode_active view tail empty present]
    constructor
    · rintro ⟨t, c, m, n, cm, mm, nm, f, b, a, tailEq, fSpec, bSpec, rfl,
        cSpec, mSpec, nSpec, rfl, rfl, rfl, rfl⟩
      have sameTail : tail = t := Option.some.inj (present.symm.trans tailEq)
      subst t
      rw [fSpec.2.trans flagBytes.2.symm, bSpec.2.trans balanceBytes.2.symm,
        (orchard_compact_message_iff _ _ _).mp cSpec, (orchard_memo_message_iff _ _ _).mp mSpec,
        (orchard_noncompact_message_iff _ _ _).mp nSpec]
    · rintro rfl
      exact ⟨_, _, _, _, _, _, _, _, _, _, present, flagBytes, balanceBytes, rfl,
        (orchard_compact_message_iff _ _ _).mpr rfl, (orchard_memo_message_iff _ _ _).mpr rfl,
        (orchard_noncompact_message_iff _ _ _).mpr rfl, rfl, rfl, rfl, rfl⟩

theorem orchardNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) : OrchardNodeSpec view (orchardNode view) :=
  (orchardNode_spec_iff wire _).mpr rfl

open Zcash.Types (Hash32)

private abbrev ActionPieces :=
  Hash32 × Hash32 × Hash32 × Hash32 × Hash32 × ByteArray × ByteArray × ByteArray × ByteArray

private def originalPieces (bytes : ByteArray) (action : Action) : ActionPieces :=
  (action.cv, action.nullifier, action.rk, action.cmx, action.ephemeralKey,
    bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52),
    bytes.extract (action.encCiphertext.start + 52) (action.encCiphertext.start + 564),
    bytes.extract (action.encCiphertext.start + 564) (action.encCiphertext.start + 580),
    action.outCiphertext.extract bytes)

private def valuePieces (value : Orchard.WireV5.Action.Value) : ActionPieces :=
  (value.cv, value.nullifier, value.rk, value.cmx, value.ephemeralKey,
    value.encCiphertext.extract 0 52, value.encCiphertext.extract 52 564,
    value.encCiphertext.extract 564 580, value.outCiphertext)

/-- Split a retained original span at its protocol-relative endpoints. -/
theorem extract_ciphertext_piece (bytes : ByteArray) (span : Span)
    (extent : span.stop = span.start + 580) (start stop : Nat) (room : stop ≤ 580) :
    (span.extract bytes).extract start stop =
      bytes.extract (span.start + start) (span.start + stop) := by
  rw [Span.extract, ByteArray.extract_extract, extent, Nat.min_eq_left (Nat.add_le_add_left room _)]

private theorem original_pieces {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    orchardActionEffects view.bytes view.orchard.actions =
      ((Fields.effectPayload view).orchard.actions).map valuePieces := by
  obtain ⟨_, _, _, _, counted, _⟩ := orchardSource wire
  change view.orchard.actions.map (originalPieces view.bytes) =
    (view.orchard.actions.map (Orchard.WireV5.Action.View.materialize view.bytes)).map valuePieces
  rw [List.map_map]
  apply List.map_congr_left
  intro action present
  obtain ⟨_, _, source, _, _, _, _⟩ := counted.member_range Orchard.WireV5.Action.elementMinimum present
  have widths := source.ciphertext_extents
  have shape : action.encCiphertext.stop = action.encCiphertext.start + 580 := by
    rw [widths.1, widths.2.1]
  simp only [Function.comp_apply, Orchard.WireV5.Action.View.materialize, originalPieces, valuePieces]
  simp only [extract_ciphertext_piece _ _ shape 0 52 (by decide), Nat.add_zero,
    extract_ciphertext_piece _ _ shape 52 564 (by decide), extract_ciphertext_piece _ _ shape 564 580 (by decide)]

private def compactPieces (out : ByteArray) : ActionPieces → ByteArray
  | (_, nullifier, _, cmx, ephemeral, ciphertext, _, _, _) =>
    (appendHash (appendHash (appendHash out nullifier) cmx) ephemeral).fastAppend ciphertext

private def memoPieces (out : ByteArray) : ActionPieces → ByteArray
  | (_, _, _, _, _, _, ciphertext, _, _) => out.fastAppend ciphertext

private def noncompactPieces (out : ByteArray) : ActionPieces → ByteArray
  | (cv, _, rk, _, _, _, _, ciphertext, outgoing) =>
    ((appendHash (appendHash out cv) rk).fastAppend ciphertext).fastAppend outgoing

private theorem compact_of_pieces (bytes : ByteArray) (actions : List Action) :
    orchardActionCompactMessage bytes actions =
      (orchardActionEffects bytes actions).foldl compactPieces ByteArray.empty :=
  foldl_effect_projection (originalPieces bytes) compactPieces actions ByteArray.empty

private theorem memo_of_pieces (bytes : ByteArray) (actions : List Action) :
    orchardActionMemoMessage bytes actions =
      (orchardActionEffects bytes actions).foldl memoPieces ByteArray.empty :=
  foldl_effect_projection (originalPieces bytes) memoPieces actions ByteArray.empty

private theorem noncompact_of_pieces (bytes : ByteArray) (actions : List Action) :
    orchardActionNoncompactMessage bytes actions =
      (orchardActionEffects bytes actions).foldl noncompactPieces ByteArray.empty :=
  foldl_effect_projection (originalPieces bytes) noncompactPieces actions ByteArray.empty

/-- Orchard's effect branch depends only on the selected action values and
the flags/balance/anchor. Its proof and signatures are not hash inputs. -/
theorem orchardNode_eq_of_effectPayload {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V5.View}
    (leftWire : Zcash.Transaction.V5.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V5.ViewWireSpec rc right rn)
    (same : Fields.effectPayload left = Fields.effectPayload right) :
    orchardNode left = orchardNode right := by
  have actionSame := congrArg (fun payload : Fields.EffectPayload => payload.orchard.actions) same
  have tailSame := congrArg (fun payload : Fields.EffectPayload => payload.orchard.tail) same
  have pieces : orchardActionEffects left.bytes left.orchard.actions =
      orchardActionEffects right.bytes right.orchard.actions := by
    rw [original_pieces leftWire, original_pieces rightWire, actionSame]
  have emptySame : (left.orchard.actions = []) = (right.orchard.actions = []) := by
    simpa only [Fields.effectPayload, List.map_eq_nil_iff] using congrArg (· = []) actionSame
  by_cases leftEmpty : left.orchard.actions = []
  · have rightEmpty := emptySame ▸ leftEmpty
    simp [orchardNode, leftEmpty, rightEmpty]
  · have rightActive := emptySame ▸ leftEmpty
    obtain ⟨leftTail, lt, _⟩ := orchardTail leftWire leftEmpty
    obtain ⟨rightTail, rt, _⟩ := orchardTail rightWire rightActive
    have tails : (⟨leftTail.flags, leftTail.balance, leftTail.anchor⟩ : Fields.OrchardEffectTail) =
        ⟨rightTail.flags, rightTail.balance, rightTail.anchor⟩ := by
      simpa only [Fields.effectPayload, lt, rt, Option.map_some, Option.some.injEq] using tailSame
    have flags : leftTail.flags = rightTail.flags := congrArg Fields.OrchardEffectTail.flags tails
    have balance : leftTail.balance = rightTail.balance := congrArg Fields.OrchardEffectTail.balance tails
    have anchor : leftTail.anchor = rightTail.anchor := congrArg Fields.OrchardEffectTail.anchor tails
    rw [orchardNode_active left leftTail leftEmpty lt, orchardNode_active right rightTail rightActive rt,
      compact_of_pieces left.bytes, compact_of_pieces right.bytes,
      memo_of_pieces left.bytes, memo_of_pieces right.bytes,
      noncompact_of_pieces left.bytes, noncompact_of_pieces right.bytes, pieces, flags, balance, anchor]

end Zcash.Transaction.Digest.V5
