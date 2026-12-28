module
import all Init.Data.String.Defs

public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.Digest.V6.Exec
public import Zcash.Transaction.Digest.V5.EffectsUniqueProofs
public import Zcash.Transaction.Digest.V5.EffectsProofs
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Transaction.V5.ValueReadbackProofs
public import Zcash.Transaction.V6.Proofs
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V6

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3

private theorem foldl_fields {α : Type} (write : ByteArray → α → ByteArray)
    (appendPrefix : ∀ out item, write out item = out ++ write ByteArray.empty item)
    (items : List α) (out : ByteArray) :
    items.foldl write out =
      out ++ (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
      rw [ih, appendPrefix, ByteArray.append_assoc]

/-- The independent five-word header relation refines the physical V6 word
writer without relying on the V5 selector. -/
theorem headerMessage_spec (view : Zcash.Transaction.V6.View) :
    HeaderMessage view (headerMessage view) := by
  change Zcash.Transaction.Digest.V5.HeaderMessage view.common
    (Zcash.Transaction.Digest.V5.headerMessage view.common)
  exact Zcash.Transaction.Digest.V5.headerMessage_spec view.common

theorem headerNode_spec (view : Zcash.Transaction.V6.View) :
    HeaderNodeSpec view (headerNode view) := by
  refine ⟨headerMessage view, headerMessage_spec view, rfl⟩

private theorem headerMessage_unique {view : Zcash.Transaction.V6.View} {left right : ByteArray}
    (a : HeaderMessage view left) (b : HeaderMessage view right) : left = right := by
  obtain ⟨av, ag, ab, al, ae, hv, hg, hb, hl, he, aj⟩ := a
  obtain ⟨bv, bg, bb, bl, be, kv, kg, kb, kl, ke, bj⟩ := b
  rw [orderedJoin_eq_foldr aj, orderedJoin_eq_foldr bj, hv.2.trans kv.2.symm,
    hg.2.trans kg.2.symm, hb.2.trans kb.2.symm, hl.2.trans kl.2.symm, he.2.trans ke.2.symm]

/-- The V5 transparent field relation can be established from a neutral
physical front.  This is deliberately narrower than a V5 source theorem. -/
theorem transparentNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    TransparentNodeSpec view (transparentNode view) := by
  have exactWire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
    rw [wire.cursor_eq, wire.next_eq]
    exact wire
  refine ⟨exactWire, ?_⟩
  obtain ⟨_, front⟩ := wire.front_source
  change Zcash.Transaction.Digest.V5.TransparentNodeSpec view.common
    (Zcash.Transaction.Digest.V5.transparentNode view.common)
  have outputBounds : ∀ output ∈ view.common.outputs,
      (output.materialize view.common.bytes).WellFormed := by
    intro output present
    exact front.materialize_frontWellFormed.2.2.2.2.1 _
      (List.mem_map.mpr ⟨output, present, rfl⟩)
  by_cases empty : view.common.inputs = [] ∧ view.common.outputs = []
  · rw [Zcash.Transaction.Digest.V5.TransparentNodeSpec, ite_eq_left empty,
      Zcash.Transaction.Digest.V5.transparentNode, ite_eq_left empty]
  · rw [Zcash.Transaction.Digest.V5.TransparentNodeSpec, ite_eq_right empty,
      Zcash.Transaction.Digest.V5.transparentNode, ite_eq_right empty]
    exact ⟨Zcash.Transaction.Digest.V5.prevoutsNode view.common.inputs,
      Zcash.Transaction.Digest.V5.sequenceNode view.common.inputs,
      Zcash.Transaction.Digest.V5.outputsNode view.common.bytes view.common.outputs,
      (Zcash.Transaction.Digest.V5.prevoutsNode_spec_iff view.common.inputs
        (Zcash.Transaction.Digest.V5.prevoutsNode view.common.inputs)).mpr rfl,
      (Zcash.Transaction.Digest.V5.sequenceNode_spec_iff view.common.inputs
        (Zcash.Transaction.Digest.V5.sequenceNode view.common.inputs)).mpr rfl,
      (Zcash.Transaction.Digest.V5.outputsNode_spec_iff view.common.bytes view.common.outputs
        (Zcash.Transaction.Digest.V5.outputsNode view.common.bytes view.common.outputs) outputBounds).mpr rfl,
      rfl⟩

private def noncompactField (spend : Sapling.WireV5.Spend.View) : ByteArray :=
  (ByteArray.empty.fastAppend spend.cv.toWireBytes).fastAppend spend.rk.toWireBytes

private theorem noncompactField_spec (spend : Sapling.WireV5.Spend.View) :
    SaplingSpendNoncompactField spend (noncompactField spend) := by
  refine ⟨spend.cv.toWireBytes, spend.rk.toWireBytes, rfl, rfl, ?_⟩
  simpa [noncompactField, ByteArray.fastAppend_eq] using
    orderedJoin_foldr [spend.cv.toWireBytes, spend.rk.toWireBytes]

private theorem noncompactFields_spec (spends : List Sapling.WireV5.Spend.View) :
    SaplingSpendNoncompactFields spends (spends.map noncompactField) := by
  induction spends with
  | nil => exact .nil
  | cons spend spends ih => exact .cons (noncompactField_spec spend) ih

/-- A V6 noncompact spend is exactly 64 bytes: its cv and rk, once each. -/
theorem saplingSpendNoncompactMessage_spec (spends : List Sapling.WireV5.Spend.View) :
    SaplingSpendNoncompactMessage spends (saplingSpendNoncompactMessage spends) := by
  refine ⟨spends.map noncompactField, noncompactFields_spec spends, ?_⟩
  let write : ByteArray → Sapling.WireV5.Spend.View → ByteArray :=
    fun out spend => (out.fastAppend spend.cv.toWireBytes).fastAppend spend.rk.toWireBytes
  have pref : ∀ out spend, write out spend = out ++ write ByteArray.empty spend := by
    intro out spend
    simp [write, ByteArray.fastAppend_eq, ByteArray.append_assoc]
  have joined := foldl_fields write pref spends ByteArray.empty
  change OrderedJoin (spends.map noncompactField) (spends.foldl write ByteArray.empty)
  rw [joined, ByteArray.empty_append]
  have fieldsEq : spends.map (write ByteArray.empty) = spends.map noncompactField := rfl
  rw [fieldsEq]
  exact orderedJoin_foldr (spends.map noncompactField)

/-- Every V6 Sapling noncompact source item has the prescribed cv/rk width. -/
theorem saplingSpendNoncompactField_size {spend : Sapling.WireV5.Spend.View} {field : ByteArray}
    (specified : SaplingSpendNoncompactField spend field) : field.size = 64 := by
  obtain ⟨cv, rk, cvSource, rkSource, joined⟩ := specified
  rw [orderedJoin_eq_foldr joined, cvSource, rkSource]
  simp [ByteArray.size_append]

private theorem message_unique {Fields : List ByteArray → Prop}
    (unique : ∀ {left right}, Fields left → Fields right → left = right) {left right : ByteArray}
    (a : ∃ fields, Fields fields ∧ OrderedJoin fields left)
    (b : ∃ fields, Fields fields ∧ OrderedJoin fields right) : left = right := by
  obtain ⟨_, af, aj⟩ := a
  obtain ⟨_, bf, bj⟩ := b
  rw [orderedJoin_eq_foldr aj, orderedJoin_eq_foldr bj, unique af bf]

private theorem saplingSpendCompactFields_unique {spends : List Sapling.WireV5.Spend.View}
    {left right : List ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingSpendCompactFields spends left)
    (b : Zcash.Transaction.Digest.V5.SaplingSpendCompactFields spends right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [first.trans other.symm, ih rest]

private theorem saplingSpendCompactMessage_unique {spends : List Sapling.WireV5.Spend.View}
    {left right : ByteArray} (a : Zcash.Transaction.Digest.V5.SaplingSpendCompactMessage spends left)
    (b : Zcash.Transaction.Digest.V5.SaplingSpendCompactMessage spends right) : left = right :=
  message_unique (fun h k => saplingSpendCompactFields_unique h k) a b

private theorem saplingSpendNoncompactField_unique {spend : Sapling.WireV5.Spend.View}
    {left right : ByteArray} (a : SaplingSpendNoncompactField spend left)
    (b : SaplingSpendNoncompactField spend right) : left = right := by
  obtain ⟨_, _, acv, ark, aj⟩ := a
  obtain ⟨_, _, bcv, brk, bj⟩ := b
  rw [orderedJoin_eq_foldr aj, orderedJoin_eq_foldr bj, acv.trans bcv.symm, ark.trans brk.symm]

private theorem saplingSpendNoncompactFields_unique {spends : List Sapling.WireV5.Spend.View}
    {left right : List ByteArray} (a : SaplingSpendNoncompactFields spends left)
    (b : SaplingSpendNoncompactFields spends right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [saplingSpendNoncompactField_unique first other, ih rest]

private theorem saplingSpendNoncompactMessage_unique {spends : List Sapling.WireV5.Spend.View}
    {left right : ByteArray} (a : SaplingSpendNoncompactMessage spends left)
    (b : SaplingSpendNoncompactMessage spends right) : left = right :=
  message_unique (fun h k => saplingSpendNoncompactFields_unique h k) a b

private theorem saplingOutputCompactField_unique {bytes : ByteArray}
    {output : Sapling.WireV5.Output.View} {left right : ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputCompactField bytes output left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputCompactField bytes output right) : left = right := by
  obtain ⟨_, _, _, rfl, rfl, rfl, aj⟩ := a
  obtain ⟨_, _, _, rfl, rfl, rfl, bj⟩ := b
  exact (orderedJoin_eq_foldr aj).trans (orderedJoin_eq_foldr bj).symm

private theorem saplingOutputCompactFields_unique {bytes : ByteArray}
    {outputs : List Sapling.WireV5.Output.View} {left right : List ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputCompactFields bytes outputs left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputCompactFields bytes outputs right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [saplingOutputCompactField_unique first other, ih rest]

private theorem saplingOutputMemoFields_unique {bytes : ByteArray}
    {outputs : List Sapling.WireV5.Output.View} {left right : List ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputMemoFields bytes outputs left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputMemoFields bytes outputs right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [first.trans other.symm, ih rest]

private theorem saplingOutputNoncompactField_unique {bytes : ByteArray}
    {output : Sapling.WireV5.Output.View} {left right : ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputNoncompactField bytes output left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputNoncompactField bytes output right) : left = right := by
  obtain ⟨_, _, _, rfl, rfl, rfl, aj⟩ := a
  obtain ⟨_, _, _, rfl, rfl, rfl, bj⟩ := b
  exact (orderedJoin_eq_foldr aj).trans (orderedJoin_eq_foldr bj).symm

private theorem saplingOutputNoncompactFields_unique {bytes : ByteArray}
    {outputs : List Sapling.WireV5.Output.View} {left right : List ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputNoncompactFields bytes outputs left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputNoncompactFields bytes outputs right) : left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons other rest => rw [saplingOutputNoncompactField_unique first other, ih rest]

private theorem saplingOutputCompactMessage_unique {bytes : ByteArray}
    {outputs : List Sapling.WireV5.Output.View} {left right : ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputCompactMessage bytes outputs left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputCompactMessage bytes outputs right) : left = right :=
  message_unique (fun h k => saplingOutputCompactFields_unique h k) a b

private theorem saplingOutputMemoMessage_unique {bytes : ByteArray}
    {outputs : List Sapling.WireV5.Output.View} {left right : ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputMemoMessage bytes outputs left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputMemoMessage bytes outputs right) : left = right :=
  message_unique (fun h k => saplingOutputMemoFields_unique h k) a b

private theorem saplingOutputNoncompactMessage_unique {bytes : ByteArray}
    {outputs : List Sapling.WireV5.Output.View} {left right : ByteArray}
    (a : Zcash.Transaction.Digest.V5.SaplingOutputNoncompactMessage bytes outputs left)
    (b : Zcash.Transaction.Digest.V5.SaplingOutputNoncompactMessage bytes outputs right) : left = right :=
  message_unique (fun h k => saplingOutputNoncompactFields_unique h k) a b

/-- V6's spend subtree retains the inherited compact child and switches only the
noncompact domain/message. -/
theorem saplingSpendsNode_spec (view : Zcash.Transaction.V6.View) :
    SaplingSpendsNodeSpec view (saplingSpendsNode view) := by
  cases spends : view.sapling.spends with
  | nil => simp [SaplingSpendsNodeSpec, saplingSpendsNode, spends]
  | cons spend rest =>
      have active : view.sapling.spends ≠ [] := by simp [spends]
      unfold SaplingSpendsNodeSpec
      simp only [ite_eq_right active]
      refine ⟨Node.leaf .v5SaplingSpendCompact
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendCHash")
          (saplingSpendCompactMessage view.sapling.spends),
        Node.leaf .v6SaplingSpendNoncompact
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendNH_v6")
          (saplingSpendNoncompactMessage view.sapling.spends),
        saplingSpendCompactMessage view.sapling.spends,
        saplingSpendNoncompactMessage view.sapling.spends,
        Zcash.Transaction.Digest.V5.saplingSpendCompactMessage_spec view.sapling.spends,
        saplingSpendNoncompactMessage_spec view.sapling.spends, rfl, rfl, ?_⟩
      simp [saplingSpendsNode, spends]

theorem saplingOutputsNode_spec (view : Zcash.Transaction.V6.View) :
    SaplingOutputsNodeSpec view (saplingOutputsNode view) := by
  cases outputs : view.sapling.outputs with
  | nil => simp [SaplingOutputsNodeSpec, saplingOutputsNode, outputs]
  | cons output rest =>
      have active : view.sapling.outputs ≠ [] := by simp [outputs]
      unfold SaplingOutputsNodeSpec
      simp only [ite_eq_right active]
      refine ⟨Node.leaf .v5SaplingOutputCompact
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutC__Hash")
          (saplingOutputCompactMessage view.bytes view.sapling.outputs),
        Node.leaf .v5SaplingOutputMemos
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutM__Hash")
          (saplingOutputMemoMessage view.bytes view.sapling.outputs),
        Node.leaf .v5SaplingOutputNoncompact
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutN__Hash")
          (saplingOutputNoncompactMessage view.bytes view.sapling.outputs),
        saplingOutputCompactMessage view.bytes view.sapling.outputs,
        saplingOutputMemoMessage view.bytes view.sapling.outputs,
        saplingOutputNoncompactMessage view.bytes view.sapling.outputs,
        Zcash.Transaction.Digest.V5.saplingOutputCompactMessage_spec view.bytes view.sapling.outputs,
        Zcash.Transaction.Digest.V5.saplingOutputMemoMessage_spec view.bytes view.sapling.outputs,
        Zcash.Transaction.Digest.V5.saplingOutputNoncompactMessage_spec view.bytes view.sapling.outputs,
        rfl, rfl, rfl, ?_⟩
      simp [saplingOutputsNode, outputs]

private theorem sapling_balance_source {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (active : ¬ (view.sapling.spends = [] ∧ view.sapling.outputs = [])) :
    ∃ balance, view.sapling.balance = some balance ∧ I64InRange balance.1 := by
  obtain ⟨middle, front⟩ := wire.front_source
  obtain ⟨_, _, source, _, _⟩ := front.sapling_source
  change ¬ (view.common.sapling.spends = [] ∧ view.common.sapling.outputs = []) at active
  change ∃ balance, view.common.sapling.balance = some balance ∧ I64InRange balance.1
  rcases source with ⟨_, _, _, _, spends, outputs, tails⟩
  cases spendsEq : view.common.sapling.spends <;> cases outputsEq : view.common.sapling.outputs <;>
    simp [spendsEq, outputsEq] at tails
  · exact (active ⟨spendsEq, outputsEq⟩).elim
  all_goals
    rcases tails with ⟨balance, balanceSpan, afterBalance, balanceEq, balanceSpec, _, _, _⟩
    exact ⟨(balance, balanceSpan), balanceEq, I64Spec_value_range balanceSpec⟩

theorem saplingNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    SaplingNodeSpec view (saplingNode view) := by
  by_cases empty : view.sapling.spends = [] ∧ view.sapling.outputs = []
  · simp [SaplingNodeSpec, saplingNode, empty]
  · obtain ⟨balance, balanceEq, bounded⟩ := sapling_balance_source wire empty
    cases balance with
    | mk value span =>
      unfold SaplingNodeSpec
      simp only [ite_eq_right empty]
      refine ⟨saplingSpendsNode view, saplingOutputsNode view, (value, span),
        appendI64 ByteArray.empty value, saplingSpendsNode_spec view, saplingOutputsNode_spec view,
        balanceEq, i64Bytes_appendI64 value bounded, ?_⟩
      simp [saplingNode, balanceEq, empty]

private theorem action_tail {cursor next : Cursor} {pool : Orchard.WireV5.View}
    (source : Orchard.WireV5.ViewWireSpec cursor pool next) (active : pool.actions ≠ []) :
    ∃ tail, pool.tail = some tail ∧ I64InRange tail.balance := by
  rcases source with ⟨_, _, afterActions, actions, tails⟩
  cases actionValues : pool.actions with
  | nil => exact (active actionValues).elim
  | cons action rest =>
      cases tailValue : pool.tail with
      | none => simp [actionValues, tailValue] at tails
      | some tail =>
          simp only [actionValues, tailValue, List.length_cons] at tails
          obtain ⟨_, _, _, afterFlags, _, _, _, _, _, _, _, amount, _⟩ := tails
          exact ⟨tail, rfl, I64Spec_value_range amount⟩

private theorem action_pool_suffix (tail : Orchard.WireV5.Tail.View) (_range : I64InRange tail.balance) :
    appendLE ByteArray.empty 1 tail.flags.toNat ++ appendI64 ByteArray.empty tail.balance =
      appendI64 (appendLE ByteArray.empty 1 tail.flags.toNat) tail.balance := by
  exact (appendI64_prefix (appendLE ByteArray.empty 1 tail.flags.toNat) tail.balance).symm

private theorem action_pool_fields (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View) :
    ActionCompactMessage bytes actions (actionCompactMessage bytes actions) ∧
      ActionMemoMessage bytes actions (actionMemoMessage bytes actions) ∧
        ActionNoncompactMessage bytes actions (actionNoncompactMessage bytes actions) :=
  ⟨(Zcash.Transaction.Digest.V5.orchard_compact_message_iff bytes actions _).mpr rfl,
    (Zcash.Transaction.Digest.V5.orchard_memo_message_iff bytes actions _).mpr rfl,
    (Zcash.Transaction.Digest.V5.orchard_noncompact_message_iff bytes actions _).mpr rfl⟩

theorem orchardNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    OrchardNodeSpec view (orchardNode view) := by
  obtain ⟨middle, front⟩ := wire.front_source
  obtain ⟨_, source, _, _⟩ := front.orchard_source
  cases actions : view.orchard.actions with
  | nil => simp [OrchardNodeSpec, orchardNode, actionPoolNode, actions]
  | cons action rest =>
      have active : view.orchard.actions ≠ [] := by simp [actions]
      obtain ⟨tail, present, range⟩ := action_tail source active
      have flagBytes := leBytes_appendLE 1 tail.flags.toNat (by
        simpa [LEValueInRange] using tail.flags.toNat_lt_size)
      have balanceBytes := i64Bytes_appendI64 tail.balance range
      obtain ⟨compactSource, memoSource, noncompactSource⟩ :=
        action_pool_fields view.bytes view.orchard.actions
      unfold OrchardNodeSpec
      simp only [ite_eq_right active]
      refine ⟨tail,
        Node.leaf .v5OrchardCompact (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash")
          (actionCompactMessage view.bytes view.orchard.actions),
        Node.leaf .v5OrchardMemos (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActMHash")
          (actionMemoMessage view.bytes view.orchard.actions),
        Node.leaf .v5OrchardNoncompact (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActNHash")
          (actionNoncompactMessage view.bytes view.orchard.actions),
        actionCompactMessage view.bytes view.orchard.actions,
        actionMemoMessage view.bytes view.orchard.actions,
        actionNoncompactMessage view.bytes view.orchard.actions,
        appendLE ByteArray.empty 1 tail.flags.toNat, appendI64 ByteArray.empty tail.balance,
        present, flagBytes, balanceBytes, compactSource, memoSource, noncompactSource,
        rfl, rfl, rfl, ?_⟩
      have commonActions : view.common.orchard.actions = action :: rest := actions
      have commonTail : view.common.orchard.tail = some tail := present
      simp [orchardNode, actionPoolNode, Zcash.Transaction.V6.View.orchard,
        commonActions, commonTail, action_pool_suffix tail range]

theorem ironwoodNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    IronwoodNodeSpec view (ironwoodNode view) := by
  obtain ⟨_, source⟩ := wire.ironwood_source
  cases actions : view.ironwood.actions with
  | nil => simp [IronwoodNodeSpec, ironwoodNode, actionPoolNode, actions]
  | cons action rest =>
      have active : view.ironwood.actions ≠ [] := by simp [actions]
      obtain ⟨tail, present, range⟩ := action_tail source active
      have flagBytes := leBytes_appendLE 1 tail.flags.toNat (by
        simpa [LEValueInRange] using tail.flags.toNat_lt_size)
      have balanceBytes := i64Bytes_appendI64 tail.balance range
      obtain ⟨compactSource, memoSource, noncompactSource⟩ :=
        action_pool_fields view.bytes view.ironwood.actions
      unfold IronwoodNodeSpec
      simp only [ite_eq_right active]
      refine ⟨tail,
        Node.leaf .v6IronwoodCompact (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6")
          (actionCompactMessage view.bytes view.ironwood.actions),
        Node.leaf .v6IronwoodMemos (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActMH_v6")
          (actionMemoMessage view.bytes view.ironwood.actions),
        Node.leaf .v6IronwoodNoncompact (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActNH_v6")
          (actionNoncompactMessage view.bytes view.ironwood.actions),
        actionCompactMessage view.bytes view.ironwood.actions,
        actionMemoMessage view.bytes view.ironwood.actions,
        actionNoncompactMessage view.bytes view.ironwood.actions,
        appendLE ByteArray.empty 1 tail.flags.toNat, appendI64 ByteArray.empty tail.balance,
        present, flagBytes, balanceBytes, compactSource, memoSource, noncompactSource,
        rfl, rfl, rfl, ?_⟩
      simp [ironwoodNode, actionPoolNode, actions, present, action_pool_suffix tail range]

/-- Independent header witnesses identify the physical five-word node. -/
theorem HeaderNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : HeaderNodeSpec view node) : node = headerNode view := by
  obtain ⟨message, messageSource, nodeEq⟩ := specified
  have messageEq : message = headerMessage view :=
    headerMessage_unique messageSource (headerMessage_spec view)
  rw [messageEq] at nodeEq
  exact nodeEq

theorem TransparentNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : TransparentNodeSpec view node) : node = transparentNode view := by
  obtain ⟨wire, transparentSource⟩ := specified
  obtain ⟨_, front⟩ := wire.front_source
  have outputBounds : ∀ output ∈ view.common.outputs,
      (output.materialize view.common.bytes).WellFormed := by
    intro output present
    exact front.materialize_frontWellFormed.2.2.2.2.1 _
      (List.mem_map.mpr ⟨output, present, rfl⟩)
  by_cases empty : view.common.inputs = [] ∧ view.common.outputs = []
  · simpa [transparentNode, Zcash.Transaction.Digest.V5.TransparentNodeSpec,
      Zcash.Transaction.Digest.V5.transparentNode, empty] using transparentSource
  · rw [Zcash.Transaction.Digest.V5.TransparentNodeSpec, ite_eq_right empty] at transparentSource
    obtain ⟨prevouts, sequence, outputs, prevoutsSource, sequenceSource, outputsSource, nodeEq⟩ :=
      transparentSource
    rw [(Zcash.Transaction.Digest.V5.prevoutsNode_spec_iff view.common.inputs prevouts).mp prevoutsSource,
      (Zcash.Transaction.Digest.V5.sequenceNode_spec_iff view.common.inputs sequence).mp sequenceSource,
      (Zcash.Transaction.Digest.V5.outputsNode_spec_iff view.common.bytes view.common.outputs outputs
        outputBounds).mp outputsSource] at nodeEq
    simpa [transparentNode, Zcash.Transaction.Digest.V5.transparentNode, empty] using nodeEq

private theorem SaplingSpendsNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : SaplingSpendsNodeSpec view node) : node = saplingSpendsNode view := by
  by_cases empty : view.sapling.spends = []
  · simpa [SaplingSpendsNodeSpec, saplingSpendsNode, empty] using specified
  · rw [SaplingSpendsNodeSpec, ite_eq_right empty] at specified
    obtain ⟨compact, noncompact, compactMessage, noncompactMessage, compactSource, noncompactSource,
      compactEq, noncompactEq, nodeEq⟩ := specified
    have compactMessageEq : compactMessage =
        Zcash.Transaction.Digest.V5.saplingSpendCompactMessage view.sapling.spends :=
      saplingSpendCompactMessage_unique compactSource
        (Zcash.Transaction.Digest.V5.saplingSpendCompactMessage_spec view.sapling.spends)
    have noncompactMessageEq : noncompactMessage = saplingSpendNoncompactMessage view.sapling.spends :=
      saplingSpendNoncompactMessage_unique noncompactSource
        (saplingSpendNoncompactMessage_spec view.sapling.spends)
    rw [compactEq, noncompactEq, compactMessageEq, noncompactMessageEq] at nodeEq
    simpa only [saplingSpendsNode, ite_eq_right empty, saplingSpendCompactMessage,
      saplingSpendNoncompactMessage] using nodeEq

private theorem SaplingOutputsNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : SaplingOutputsNodeSpec view node) : node = saplingOutputsNode view := by
  by_cases empty : view.sapling.outputs = []
  · simpa [SaplingOutputsNodeSpec, saplingOutputsNode, empty] using specified
  · rw [SaplingOutputsNodeSpec, ite_eq_right empty] at specified
    obtain ⟨compact, memos, noncompact, compactMessage, memoMessage, noncompactMessage, compactSource,
      memoSource, noncompactSource, compactEq, memoEq, noncompactEq, nodeEq⟩ := specified
    have compactMessageEq : compactMessage =
        Zcash.Transaction.Digest.V5.saplingOutputCompactMessage view.bytes view.sapling.outputs :=
      saplingOutputCompactMessage_unique compactSource
        (Zcash.Transaction.Digest.V5.saplingOutputCompactMessage_spec view.bytes view.sapling.outputs)
    have memoMessageEq : memoMessage =
        Zcash.Transaction.Digest.V5.saplingOutputMemoMessage view.bytes view.sapling.outputs :=
      saplingOutputMemoMessage_unique memoSource
        (Zcash.Transaction.Digest.V5.saplingOutputMemoMessage_spec view.bytes view.sapling.outputs)
    have noncompactMessageEq : noncompactMessage =
        Zcash.Transaction.Digest.V5.saplingOutputNoncompactMessage view.bytes view.sapling.outputs :=
      saplingOutputNoncompactMessage_unique noncompactSource
        (Zcash.Transaction.Digest.V5.saplingOutputNoncompactMessage_spec view.bytes view.sapling.outputs)
    rw [compactEq, memoEq, noncompactEq, compactMessageEq, memoMessageEq,
      noncompactMessageEq] at nodeEq
    simpa only [saplingOutputsNode, ite_eq_right empty, saplingOutputCompactMessage,
      saplingOutputMemoMessage, saplingOutputNoncompactMessage] using nodeEq

theorem SaplingNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : SaplingNodeSpec view node) : node = saplingNode view := by
  by_cases empty : view.sapling.spends = [] ∧ view.sapling.outputs = []
  · simpa [SaplingNodeSpec, saplingNode, empty] using specified
  · rw [SaplingNodeSpec, ite_eq_right empty] at specified
    obtain ⟨spends, outputs, balance, balanceBytes, spendsSpec, outputsSpec, present, balanceSource,
      nodeEq⟩ := specified
    have balanceBytesEq : balanceBytes = appendI64 ByteArray.empty balance.1 :=
      balanceSource.2.trans (i64Bytes_appendI64 balance.1 balanceSource.1).2.symm
    rw [spendsSpec.canonical, outputsSpec.canonical, balanceBytesEq] at nodeEq
    have emptyV6 : ¬ (view.sapling.spends = [] ∧ view.sapling.outputs = []) := by
      simpa [Zcash.Transaction.V6.View.sapling] using empty
    have presentV6 : view.sapling.balance = some balance := by
      simpa [Zcash.Transaction.V6.View.sapling] using present
    rw [saplingNode, ite_eq_right emptyV6, presentV6]
    exact nodeEq

theorem OrchardNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : OrchardNodeSpec view node) : node = orchardNode view := by
  by_cases empty : view.orchard.actions = []
  · simpa [OrchardNodeSpec, orchardNode, actionPoolNode, empty] using specified
  · rw [OrchardNodeSpec, ite_eq_right empty] at specified
    obtain ⟨tail, compact, memos, noncompact, compactMessage, memoMessage, noncompactMessage,
      flags, balance, present, flagSource, balanceSource, compactSource, memoSource, noncompactSource,
      compactEq, memoEq, noncompactEq, nodeEq⟩ := specified
    have flagBytes := leBytes_appendLE 1 tail.flags.toNat (by
      simpa [LEValueInRange] using tail.flags.toNat_lt_size)
    have balanceBytes := i64Bytes_appendI64 tail.balance balanceSource.1
    have compactMessageEq : compactMessage =
        actionCompactMessage view.bytes view.orchard.actions := by
      simpa [actionCompactMessage] using
        (Zcash.Transaction.Digest.V5.orchard_compact_message_iff view.bytes view.orchard.actions
          compactMessage).mp compactSource
    have memoMessageEq : memoMessage =
        actionMemoMessage view.bytes view.orchard.actions := by
      simpa [actionMemoMessage] using
        (Zcash.Transaction.Digest.V5.orchard_memo_message_iff view.bytes view.orchard.actions
          memoMessage).mp memoSource
    have noncompactMessageEq : noncompactMessage =
        actionNoncompactMessage view.bytes view.orchard.actions := by
      simpa [actionNoncompactMessage] using
        (Zcash.Transaction.Digest.V5.orchard_noncompact_message_iff view.bytes view.orchard.actions
          noncompactMessage).mp noncompactSource
    have flagsEq : flags = appendLE ByteArray.empty 1 tail.flags.toNat :=
      flagSource.2.trans flagBytes.2.symm
    have balanceEq : balance = appendI64 ByteArray.empty tail.balance :=
      balanceSource.2.trans balanceBytes.2.symm
    rw [compactEq, memoEq, noncompactEq, compactMessageEq, memoMessageEq,
      noncompactMessageEq, flagsEq, balanceEq] at nodeEq
    cases actions : view.orchard.actions with
    | nil => exact (empty actions).elim
    | cons action rest =>
      rw [orchardNode, actionPoolNode]
      simp only [actions, present]
      rw [← action_pool_suffix tail balanceSource.1]
      rw [actions] at nodeEq
      change node = Node.parent .v6Orchard (Zcash.Transaction.Digest.V5.domain "ZTxIdOrchardH_v6")
        [ Node.leaf .v5OrchardCompact (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash")
            (Zcash.Transaction.Digest.V5.orchardActionCompactMessage view.bytes (action :: rest))
        , Node.leaf .v5OrchardMemos (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActMHash")
            (Zcash.Transaction.Digest.V5.orchardActionMemoMessage view.bytes (action :: rest))
        , Node.leaf .v5OrchardNoncompact (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActNHash")
            (Zcash.Transaction.Digest.V5.orchardActionNoncompactMessage view.bytes (action :: rest)) ]
          (suffix := appendLE ByteArray.empty 1 tail.flags.toNat ++ appendI64 ByteArray.empty tail.balance)
      exact nodeEq

theorem IronwoodNodeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : IronwoodNodeSpec view node) : node = ironwoodNode view := by
  by_cases empty : view.ironwood.actions = []
  · simpa [IronwoodNodeSpec, ironwoodNode, actionPoolNode, empty] using specified
  · rw [IronwoodNodeSpec, ite_eq_right empty] at specified
    obtain ⟨tail, compact, memos, noncompact, compactMessage, memoMessage, noncompactMessage,
      flags, balance, present, flagSource, balanceSource, compactSource, memoSource, noncompactSource,
      compactEq, memoEq, noncompactEq, nodeEq⟩ := specified
    have flagBytes := leBytes_appendLE 1 tail.flags.toNat (by
      simpa [LEValueInRange] using tail.flags.toNat_lt_size)
    have balanceBytes := i64Bytes_appendI64 tail.balance balanceSource.1
    have compactMessageEq : compactMessage =
        actionCompactMessage view.bytes view.ironwood.actions := by
      simpa [actionCompactMessage] using
        (Zcash.Transaction.Digest.V5.orchard_compact_message_iff view.bytes view.ironwood.actions
          compactMessage).mp compactSource
    have memoMessageEq : memoMessage =
        actionMemoMessage view.bytes view.ironwood.actions := by
      simpa [actionMemoMessage] using
        (Zcash.Transaction.Digest.V5.orchard_memo_message_iff view.bytes view.ironwood.actions
          memoMessage).mp memoSource
    have noncompactMessageEq : noncompactMessage =
        actionNoncompactMessage view.bytes view.ironwood.actions := by
      simpa [actionNoncompactMessage] using
        (Zcash.Transaction.Digest.V5.orchard_noncompact_message_iff view.bytes view.ironwood.actions
          noncompactMessage).mp noncompactSource
    have flagsEq : flags = appendLE ByteArray.empty 1 tail.flags.toNat :=
      flagSource.2.trans flagBytes.2.symm
    have balanceEq : balance = appendI64 ByteArray.empty tail.balance :=
      balanceSource.2.trans balanceBytes.2.symm
    rw [compactEq, memoEq, noncompactEq, compactMessageEq, memoMessageEq,
      noncompactMessageEq, flagsEq, balanceEq] at nodeEq
    cases actions : view.ironwood.actions with
    | nil => exact (empty actions).elim
    | cons action rest =>
      rw [ironwoodNode, actionPoolNode]
      simp only [actions, present]
      rw [← action_pool_suffix tail balanceSource.1]
      rw [actions] at nodeEq
      change node = Node.parent .v6Ironwood (Zcash.Transaction.Digest.V5.domain "ZTxIdIronwd_H_v6")
        [ Node.leaf .v6IronwoodCompact (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6")
            (Zcash.Transaction.Digest.V5.orchardActionCompactMessage view.bytes (action :: rest))
        , Node.leaf .v6IronwoodMemos (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActMH_v6")
            (Zcash.Transaction.Digest.V5.orchardActionMemoMessage view.bytes (action :: rest))
        , Node.leaf .v6IronwoodNoncompact (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActNH_v6")
            (Zcash.Transaction.Digest.V5.orchardActionNoncompactMessage view.bytes (action :: rest)) ]
          (suffix := appendLE ByteArray.empty 1 tail.flags.toNat ++ appendI64 ByteArray.empty tail.balance)
      exact nodeEq

/-- The five actual nodes satisfy the independently authored V6 source tree. -/
theorem components_spec {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    ComponentsSpec view (headerNode view) (transparentNode view) (saplingNode view)
      (orchardNode view) (ironwoodNode view) := by
  refine ⟨?_, headerNode_spec view, transparentNode_spec wire, saplingNode_spec wire,
    orchardNode_spec wire, ironwoodNode_spec wire⟩
  rw [wire.cursor_eq, wire.next_eq]
  exact wire

/-- An independently specified V6 component tuple has the five canonical
executable nodes, in the exact root-child order. -/
theorem ComponentsSpec.canonical {view : Zcash.Transaction.V6.View}
    {header transparent sapling orchard ironwood : Node}
    (specified : ComponentsSpec view header transparent sapling orchard ironwood) :
    header = headerNode view ∧ transparent = transparentNode view ∧
      sapling = saplingNode view ∧ orchard = orchardNode view ∧
        ironwood = ironwoodNode view := by
  obtain ⟨_, headerSpec, transparentSpec, saplingSpec, orchardSpec, ironwoodSpec⟩ := specified
  exact ⟨headerSpec.canonical, transparentSpec.canonical, saplingSpec.canonical,
    orchardSpec.canonical, ironwoodSpec.canonical⟩

/-- All five source branches are read back from the same original V6 interval. -/
theorem source_readback {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    HeaderMessage view (headerMessage view) ∧
      TransparentNodeSpec view (transparentNode view) ∧ SaplingNodeSpec view (saplingNode view) ∧
        OrchardNodeSpec view (orchardNode view) ∧ IronwoodNodeSpec view (ironwoodNode view) :=
  ⟨headerMessage_spec view, transparentNode_spec wire, saplingNode_spec wire,
    orchardNode_spec wire, ironwoodNode_spec wire⟩

/-- The header preimage has five four-byte original words. -/
theorem headerMessage_size (view : Zcash.Transaction.V6.View) : (headerMessage view).size = 20 := by
  simp [headerMessage, appendUInt32, appendLE_size]

/-- An active V6 action-pool parent has three digest children, a raw flag byte,
and one signed balance word. -/
theorem action_parent_preimage_size (hash : Interpretation) (first second third : Node)
    (flags : UInt8) (balance : Int) :
    (Zcash.Transaction.Digest.V5.message ByteArray.empty
      [Node.eval hash first, Node.eval hash second, Node.eval hash third]
      (appendLE ByteArray.empty 1 flags.toNat ++ appendI64 ByteArray.empty balance)).size = 105 := by
  simp [Zcash.Transaction.Digest.V5.message, ByteArray.size_append,
    (Node.eval hash first).property, (Node.eval hash second).property, (Node.eval hash third).property,
    appendLE_size, appendI64_size]

/-- The TxID parent always consumes five raw 32-byte child results in source
order, including Ironwood even when that pool is absent. -/
theorem txid_root_preimage_size (hash : Interpretation) (view : Zcash.Transaction.V6.View) :
    (Zcash.Transaction.Digest.V5.message ByteArray.empty
      [Node.eval hash (headerNode view), Node.eval hash (transparentNode view),
        Node.eval hash (saplingNode view), Node.eval hash (orchardNode view),
        Node.eval hash (ironwoodNode view)] ByteArray.empty).size = 160 := by
  simp [Zcash.Transaction.Digest.V5.message, ByteArray.size_append,
    (Node.eval hash (headerNode view)).property, (Node.eval hash (transparentNode view)).property,
    (Node.eval hash (saplingNode view)).property, (Node.eval hash (orchardNode view)).property,
    (Node.eval hash (ironwoodNode view)).property]

end Zcash.Transaction.Digest.V6
