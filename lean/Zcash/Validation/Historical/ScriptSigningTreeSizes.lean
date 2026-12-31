module

import all Zcash.Transaction.Digest.V5.EffectsExec
public import Zcash.Transaction.Digest.V5.EffectsProofs
public import Zcash.Transaction.Digest.V5.StagedSpec
public import Zcash.Transaction.SignatureDigest.V6.Exec
public import Zcash.Validation.Historical.ScriptSigningSizes

@[expose] public section

namespace Zcash.Validation.Historical.ScriptSigningTreeSizes

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5 Staged
open Zcash.Transaction.SignatureDigest
open ScriptSigningSizes

/-- A coarse host storage bound, not a native frame or primitive piece limit.
The largest per-row source expression copies at most two bounded slices. -/
abbrev storage : Nat := 10000000000000

private abbrev Fits (node : Node) : Prop := required node ≤ storage

@[simp] private theorem compile_length (nodes : List Node) :
    (compileChildren nodes).length = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons h t ih => simp [compileChildren, ih]

@[simp] private theorem children_fit (nodes : List Node) :
    Work.childrenRequired (compileChildren nodes) ≤ storage ↔ ∀ node ∈ nodes, Fits node := by
  induction nodes with
  | nil => simp [compileChildren, Work.childrenRequired]
  | cons h t ih => simp [compileChildren, Work.childrenRequired, Nat.max_le, ih, required]

@[simp] private theorem leaf_fit {stage person message} :
    Fits (.leaf stage person message) ↔ message.size ≤ storage := by
  simp [Fits, required, Node.leaf, compile, Work.required, compileChildren, Work.childrenRequired]

@[simp] private theorem parent_fit {stage person children suffix leading} :
    Fits (.parent stage person children suffix leading) ↔
      leading.size + 32 * children.length + suffix.size ≤ storage ∧ ∀ node ∈ children, Fits node := by
  simp only [Fits, required, Node.parent, compile, Work.required, Nat.max_le,
    compile_length, children_fit]

private theorem fold_fits {α : Type} (step : ByteArray → α → ByteArray) (rows : List α)
    (count : rows.length ≤ 2000000)
    (each : ∀ out row, row ∈ rows → (step out row).size ≤ out.size + 4000100) :
    (rows.foldl step ByteArray.empty).size ≤ storage := by
  have := fold_bytes step 4000100 rows each ByteArray.empty
  simp only [ByteArray.size_empty] at this
  unfold storage
  omega

private theorem prevouts_fit (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (count : inputs.length ≤ 2000000) : Fits (prevoutsNode inputs) := by
  simp only [prevoutsNode, leaf_fit, prevoutsMessage]
  apply fold_fits _ _ count
  intro out row _
  simp [appendOutPoint, appendHash, appendUInt32, appendLE_size, ByteArray.fastAppend_eq,
    ByteArray.size_append, Zcash.Types.Hash32.toWireBytes_size]

private theorem sequences_fit (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (count : inputs.length ≤ 2000000) : Fits (sequenceNode inputs) := by
  simp only [sequenceNode, leaf_fit, sequenceMessage]
  apply fold_fits _ _ count
  intro out row _
  simp [appendUInt32, appendLE_size]

private theorem outputs_fit (raw : ByteArray) (bytes : raw.size ≤ 2000000)
    (outputs : List Zcash.Transaction.Transparent.Wire.OutputView) (count : outputs.length ≤ 2000000) :
    Fits (outputsNode raw outputs) := by
  simp only [outputsNode, leaf_fit, outputsMessage]
  apply fold_fits _ _ count
  intro out row _
  have width := compact_width (row.scriptPubKey.extract raw).size
  have script := Nat.le_trans (extract_bound raw row.scriptPubKey.start row.scriptPubKey.stop) bytes
  change (row.scriptPubKey.extract raw).size ≤ _ at script
  simp only [appendOutput, appendVarBytes_size, appendI64_size]
  omega

private theorem amounts_fit (outputs : List V5.SpentOutput) (count : outputs.length ≤ 2000000) :
    (V5.amountsMessage outputs).size ≤ storage := by
  unfold V5.amountsMessage
  apply fold_fits _ _ count
  intro out row _
  simp [appendI64_size]

/-- ZIP 244 hashes one uninterrupted concatenation of all resolved script
rows, including a separate CompactSize count at each row. Neither the VM's
selected program size nor the current raw block bounds that concatenation. -/
theorem scripts_storage (outputs : List V5.SpentOutput) (count : outputs.length ≤ 2000000)
    (prior : ∀ o ∈ outputs, o.scriptPubKey.size ≤ 10000) :
    (V5.scriptPubKeysMessage outputs).size ≤ 10009 * 2000000 := by
  rw [V5.scriptPubKeysMessage, varBytesVector_size]
  suffices ∀ seed, outputs.foldl (fun n o => n + varBytesWidth o.scriptPubKey.size) seed ≤
      seed + 10009 * outputs.length by
    have bound := this 0
    change varBytesVectorWidth outputs (fun o => o.scriptPubKey) ≤ _ at bound
    omega
  clear count
  induction outputs with
  | nil => simp
  | cons o os ih =>
    intro seed
    have width := compact_width o.scriptPubKey.size
    have script := prior o List.mem_cons_self
    have tail := ih (fun row mem => prior row (List.mem_cons_of_mem _ mem)) (seed + varBytesWidth o.scriptPubKey.size)
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
    simp only [varBytesWidth] at tail ⊢
    omega

private theorem selected_input_fit (v : Zcash.Transaction.V5.View) (ctx : V5.Context)
    (prior : ∀ o ∈ ctx.previousOutputs, o.scriptPubKey.size ≤ 10000) (index : Nat)
    {node} (selected : V5.selectedInputNode v ctx index = .ok node) : Fits node := by
  unfold V5.selectedInputNode at selected
  cases msg : V5.selectedInputMessage v ctx index with
  | none => simp [msg] at selected
  | some bytes =>
    simp only [msg, Except.ok.injEq] at selected
    subst node
    unfold V5.selectedInputMessage at msg
    cases inputAt : v.inputs[index]? with
    | none => simp [inputAt] at msg
    | some input =>
      cases outputAt : ctx.previousOutputs[index]? with
      | none => simp [inputAt, outputAt] at msg
      | some output =>
        simp only [inputAt, outputAt, Option.some.injEq] at msg
        subst bytes
        have size := prior output (List.mem_of_getElem? outputAt)
        have framing := compact_width output.scriptPubKey.size
        have empty : (ByteArray.emptyWithCapacity (48 + varBytesWidth output.scriptPubKey.size)).size = 0 := rfl
        simp only [leaf_fit, appendUInt32, appendLE_size, appendVarBytes_size, appendI64_size,
          V5.appendOutPoint, Zcash.Types.Hash32.appendWireBytes, empty, storage]
        omega

private theorem transparent_effect_fit (v : Zcash.Transaction.V5.View)
    (raw : v.bytes.size ≤ 2000000) (inputs : v.inputs.length ≤ 2000000) (outputs : v.outputs.length ≤ 2000000) :
    Fits (transparentNode v) := by
  unfold transparentNode
  split
  · simp
  · simp [prevouts_fit _ inputs, sequences_fit _ inputs, outputs_fit _ raw _ outputs, storage]

private theorem signature_outputs_fit (v : Zcash.Transaction.V5.View) (index : Nat) (tag : Int)
    (raw : v.bytes.size ≤ 2000000) (outputs : v.outputs.length ≤ 2000000) :
    Fits (V5.outputsSignatureNode v index tag) := by
  unfold V5.outputsSignatureNode
  split
  · simp [V5.emptyNode]
  · split
    · split
      · simp [V5.emptyNode]
      · exact outputs_fit v.bytes raw _ (by simp)
    · exact outputs_fit v.bytes raw _ outputs

private theorem transparent_signature_fit (v : Zcash.Transaction.V5.View) (ctx : V5.Context)
    (raw : v.bytes.size ≤ 2000000) (inputs : v.inputs.length ≤ 2000000) (outputs : v.outputs.length ≤ 2000000)
    (count : ctx.previousOutputs.length ≤ 2000000)
    (prior : ∀ o ∈ ctx.previousOutputs, o.scriptPubKey.size ≤ 10000)
    {node} (built : V5.transparentSignatureNode v ctx = .ok node) : Fits node := by
  unfold V5.transparentSignatureNode at built
  split at built
  · cases built
    exact transparent_effect_fit v raw inputs outputs
  · unfold V5.ordinaryTransparentSignatureNode at built
    split at built
    · cases built
      have scripts := scripts_storage ctx.previousOutputs count prior
      simp [V5.emptyNode, V5.hashTypePrefix, prevouts_fit _ inputs, sequences_fit _ inputs,
        outputs_fit _ raw _ outputs, amounts_fit _ count]
      unfold storage
      omega
    · rename_i index tag target
      simp only [bind, Except.bind, pure, Except.pure] at built
      cases selected : V5.selectedInputNode v ctx index with
      | error e => simp [selected] at built
      | ok chosen =>
        simp only [selected, Except.ok.injEq] at built
        subst node
        have prev : Fits (V5.prevoutsSignatureNode v tag) := by
          unfold V5.prevoutsSignatureNode
          split <;> simp [V5.emptyNode, prevouts_fit _ inputs]
        have seq : Fits (V5.sequencesSignatureNode v tag) := by
          unfold V5.sequencesSignatureNode
          split <;> simp [V5.emptyNode, sequences_fit _ inputs]
        have amounts : Fits (V5.amountsSignatureNode ctx tag) := by
          simp only [V5.amountsSignatureNode, leaf_fit]
          split <;> simp [amounts_fit _ count]
        have scripts : Fits (V5.scriptsSignatureNode ctx tag) := by
          simp only [V5.scriptsSignatureNode, leaf_fit]
          split
          · simp
          · have := scripts_storage ctx.previousOutputs count prior
            unfold storage
            omega
        simp [V5.hashTypePrefix, prev, seq, amounts, scripts, storage,
          signature_outputs_fit v index tag raw outputs, selected_input_fit v ctx prior index selected]

private theorem sapling_spend_compact_fit (spends : List Zcash.Pools.Sapling.WireV5.Spend.View)
    (count : spends.length ≤ 2000000) : (saplingSpendCompactMessage spends).size ≤ storage := by
  unfold saplingSpendCompactMessage
  apply fold_fits _ _ count
  intro out spend _
  simp [appendHash, ByteArray.fastAppend_eq]

private theorem sapling_spend_noncompact_fit (spends : List Zcash.Pools.Sapling.WireV5.Spend.View)
    (anchor : Zcash.Types.Hash32) (count : spends.length ≤ 2000000) :
    (saplingSpendNoncompactMessage anchor spends).size ≤ storage := by
  unfold saplingSpendNoncompactMessage
  apply fold_fits _ _ count
  intro out spend _
  simp [appendHash, ByteArray.fastAppend_eq]

private theorem sapling_output_fit (raw : ByteArray) (bytes : raw.size ≤ 2000000)
    (outputs : List Zcash.Pools.Sapling.WireV5.Output.View) (count : outputs.length ≤ 2000000) :
    (saplingOutputCompactMessage raw outputs).size ≤ storage ∧
      (saplingOutputMemoMessage raw outputs).size ≤ storage ∧
      (saplingOutputNoncompactMessage raw outputs).size ≤ storage := by
  unfold saplingOutputCompactMessage saplingOutputMemoMessage saplingOutputNoncompactMessage
  refine ⟨fold_fits _ _ count ?_, fold_fits _ _ count ?_, fold_fits _ _ count ?_⟩ <;>
    intro out row _ <;> simp only [appendHash, ByteArray.fastAppend_eq, ByteArray.size_append,
      Zcash.Types.Hash32.toWireBytes_size, ByteArray.size_extract] <;> omega

private theorem action_fit (raw : ByteArray) (bytes : raw.size ≤ 2000000)
    (actions : List Zcash.Pools.Orchard.WireV5.Action.View) (count : actions.length ≤ 2000000) :
    (orchardActionCompactMessage raw actions).size ≤ storage ∧
      (orchardActionMemoMessage raw actions).size ≤ storage ∧
      (orchardActionNoncompactMessage raw actions).size ≤ storage := by
  unfold orchardActionCompactMessage orchardActionMemoMessage orchardActionNoncompactMessage
  refine ⟨fold_fits _ _ count ?_, fold_fits _ _ count ?_, fold_fits _ _ count ?_⟩ <;>
    intro out row _ <;> simp only [appendHash, ByteArray.fastAppend_eq, ByteArray.size_append,
      Zcash.Types.Hash32.toWireBytes_size, ByteArray.size_extract] <;> omega

private theorem sapling_fit (v : Zcash.Transaction.V5.View) (bytes : v.bytes.size ≤ 2000000)
    (spends : v.sapling.spends.length ≤ 2000000) (outputs : v.sapling.outputs.length ≤ 2000000) :
    Fits (saplingNode v) := by
  have sp : Fits (saplingSpendsNode v) := by
    unfold saplingSpendsNode
    split
    · simp
    · simp [sapling_spend_compact_fit _ spends, sapling_spend_noncompact_fit _ _ spends, storage]
    · simp
  have so : Fits (saplingOutputsNode v) := by
    unfold saplingOutputsNode
    split
    · simp
    · obtain ⟨c,m,n⟩ := sapling_output_fit v.bytes bytes _ outputs
      simp [c,m,n,storage]
  unfold saplingNode
  split
  · simp
  · split <;> simp [sp, so, appendI64_size, storage]

private theorem orchard_fit (v : Zcash.Transaction.V5.View) (bytes : v.bytes.size ≤ 2000000)
    (actions : v.orchard.actions.length ≤ 2000000) : Fits (orchardNode v) := by
  unfold orchardNode
  split
  · simp
  · obtain ⟨c,m,n⟩ := action_fit v.bytes bytes _ actions
    simp [c,m,n,appendLE_size,appendI64_size,appendHash,ByteArray.fastAppend_eq,storage]
  · simp

theorem v5_counts {v : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000) :
    v.inputs.length ≤ 2000000 ∧ v.outputs.length ≤ 2000000 ∧ v.sapling.spends.length ≤ 2000000 ∧
      v.sapling.outputs.length ≤ 2000000 ∧ v.orchard.actions.length ≤ 2000000 := by
  obtain ⟨i,o,s,so,a,_⟩ := wire.defaultBudgetAdequate
  have remaining : v.cursor.remaining ≤ 2000000 := by
    have bound := wire.advances.1.2
    change v.cursor.bytes.size ≤ _ at bytes
    unfold Cursor.remaining
    omega
  simp only [Zcash.Transaction.V5.Budget.forCursor] at i o s so a
  exact ⟨Nat.le_trans i (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans o (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans s (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans so (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans a (Nat.le_trans (Nat.div_le_self _ _) remaining)⟩

/-- Whole storage of the canonical ZIP-244 tree: the original source bounds
its wire fields, the resolved input vector supplies its script sizes, and the
compiler supplies 32 bytes per child, including the final root. -/
theorem v5_required {v : Zcash.Transaction.V5.View} {ctx : V5.Context} {node}
    (wire : Zcash.Transaction.V5.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000)
    (count : ctx.previousOutputs.length ≤ 2000000)
    (prior : ∀ o ∈ ctx.previousOutputs, o.scriptPubKey.size ≤ 10000)
    (built : V5.tree v ctx = .ok node) : required node < 2 ^ 64 := by
  obtain ⟨i,o,s,so,a⟩ := v5_counts wire bytes
  unfold V5.tree at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  cases checked : V5.checkContext v ctx with
  | error e => simp [checked] at built
  | ok checkedResult =>
    cases transparent : V5.transparentSignatureNode v ctx with
    | error e => simp [checked, transparent] at built
    | ok tr =>
      simp only [checked, transparent, Except.ok.injEq] at built
      subst node
      have trFit := transparent_signature_fit v ctx bytes i o count prior transparent
      have saFit := sapling_fit v bytes s so
      have orFit := orchard_fit v bytes a
      have sized : Fits (V5.signatureRoot v tr) := by
        simp [V5.signatureRoot, headerNode, headerMessage_size, trFit, saFit, orFit, storage]
      exact Nat.lt_of_le_of_lt sized (by decide)

theorem v6_counts {v : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000) :
    v.inputs.length ≤ 2000000 ∧ v.outputs.length ≤ 2000000 ∧ v.sapling.spends.length ≤ 2000000 ∧
      v.sapling.outputs.length ≤ 2000000 ∧ v.orchard.actions.length ≤ 2000000 ∧
        v.ironwood.actions.length ≤ 2000000 := by
  obtain ⟨⟨i,o,s,so,a,_⟩, iron, _⟩ := wire.defaultBudgetAdequate
  have remaining : v.cursor.remaining ≤ 2000000 := by
    have bound := wire.advances.1.2
    change v.cursor.bytes.size ≤ _ at bytes
    unfold Cursor.remaining
    omega
  simp only [Zcash.Transaction.V6.Budget.forCursor, Zcash.Transaction.V6.Budget.common] at i o s so a iron
  exact ⟨Nat.le_trans i (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans o (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans s (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans so (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans a (Nat.le_trans (Nat.div_le_self _ _) remaining),
    Nat.le_trans iron (Nat.le_trans (Nat.div_le_self _ _) remaining)⟩

private theorem v6_transparent_eq (view : Zcash.Transaction.V6.View) (ctx : V6.Context) :
    (V6.transparentSignatureNode view ctx).toOption = (V5.transparentSignatureNode view.common ctx).toOption := by
  have common : (V6.isCoinbase view || view.inputs.isEmpty) =
      (V5.isCoinbase view.common || view.common.inputs.isEmpty) := rfl
  simp only [V6.transparentSignatureNode, V5.transparentSignatureNode, common]
  split
  · rfl
  · cases h : ctx.target with
    | shielded => simp only [V6.ordinaryTransparentSignatureNode, V5.ordinaryTransparentSignatureNode, h]; rfl
    | transparent index tag =>
      simp only [V6.ordinaryTransparentSignatureNode, V5.ordinaryTransparentSignatureNode, h,
        bind, Except.bind, pure, Except.pure, V6.selectedInputNode, V5.selectedInputNode,
        V6.selectedInputMessage]
      cases V5.selectedInputMessage view.common ctx index <;> rfl

private theorem v6_sapling_fit (v : Zcash.Transaction.V6.View) (bytes : v.bytes.size ≤ 2000000)
    (spends : v.sapling.spends.length ≤ 2000000) (outputs : v.sapling.outputs.length ≤ 2000000) :
    Fits (Zcash.Transaction.Digest.V6.saplingNode v) := by
  have sp : Fits (Zcash.Transaction.Digest.V6.saplingSpendsNode v) := by
    have noncompact : (Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage v.sapling.spends).size ≤
        storage := by
      unfold Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage
      apply fold_fits _ _ spends
      intro out spend _
      simp [ByteArray.fastAppend_eq]
    unfold Zcash.Transaction.Digest.V6.saplingSpendsNode
    split
    · simp
    · simp [Zcash.Transaction.Digest.V6.Node.parent, Zcash.Transaction.Digest.V6.saplingSpendCompactMessage,
        sapling_spend_compact_fit _ spends, noncompact, storage]
  have so : Fits (Zcash.Transaction.Digest.V6.saplingOutputsNode v) := by
    unfold Zcash.Transaction.Digest.V6.saplingOutputsNode
    split
    · simp
    · obtain ⟨c,m,n⟩ := sapling_output_fit v.bytes bytes _ outputs
      simp [Zcash.Transaction.Digest.V6.Node.parent, Zcash.Transaction.Digest.V6.saplingOutputCompactMessage,
        Zcash.Transaction.Digest.V6.saplingOutputMemoMessage,
        Zcash.Transaction.Digest.V6.saplingOutputNoncompactMessage, c,m,n,storage]
  unfold Zcash.Transaction.Digest.V6.saplingNode
  split
  · simp
  · split <;> simp [Zcash.Transaction.Digest.V6.Node.parent, sp, so, appendI64_size, storage]

private theorem v6_actions_fit {parent compact memo noncompact parentP compactP memoP noncompactP}
    (raw : ByteArray) (bytes : raw.size ≤ 2000000)
    (pool : Zcash.Pools.Orchard.WireV5.View) (count : pool.actions.length ≤ 2000000) :
    Fits (Zcash.Transaction.Digest.V6.actionPoolNode parent compact memo noncompact
      parentP compactP memoP noncompactP raw pool) := by
  unfold Zcash.Transaction.Digest.V6.actionPoolNode
  split
  · simp
  · obtain ⟨c,m,n⟩ := action_fit raw bytes _ count
    simp [Zcash.Transaction.Digest.V6.Node.parent,
      Zcash.Transaction.Digest.V6.actionCompactMessage, Zcash.Transaction.Digest.V6.actionMemoMessage,
      Zcash.Transaction.Digest.V6.actionNoncompactMessage, c,m,n,appendLE_size,appendI64_size,storage]
  · simp

theorem v6_required {v : Zcash.Transaction.V6.View} {ctx : V6.Context} {node}
    (wire : Zcash.Transaction.V6.ViewWireSpec v.cursor v v.next) (bytes : v.bytes.size ≤ 2000000)
    (count : ctx.previousOutputs.length ≤ 2000000)
    (prior : ∀ o ∈ ctx.previousOutputs, o.scriptPubKey.size ≤ 10000)
    (built : V6.tree v ctx = .ok node) : required node < 2 ^ 64 := by
  obtain ⟨i,o,s,so,a,iron⟩ := v6_counts wire bytes
  unfold V6.tree at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  cases checked : V6.checkContext v ctx with
  | error e => simp [checked] at built
  | ok checkedResult =>
    cases transparent : V6.transparentSignatureNode v ctx with
    | error e => simp [checked, transparent] at built
    | ok tr =>
      simp only [checked, transparent, Except.ok.injEq] at built
      subst node
      have common : V5.transparentSignatureNode v.common ctx = .ok tr := by
        have eq := v6_transparent_eq v ctx
        rw [transparent] at eq
        cases same : V5.transparentSignatureNode v.common ctx <;> simp_all [Except.toOption]
      have trFit := transparent_signature_fit v.common ctx bytes i o count prior common
      have saFit := v6_sapling_fit v bytes s so
      have orFit : Fits (Zcash.Transaction.Digest.V6.orchardNode v) :=
        v6_actions_fit v.bytes bytes v.orchard a
      have irFit : Fits (Zcash.Transaction.Digest.V6.ironwoodNode v) :=
        v6_actions_fit v.bytes bytes v.ironwood iron
      have headBytes : Zcash.Transaction.Digest.V6.headerMessage v = headerMessage v.common := rfl
      have sized : Fits (V6.signatureRoot v tr) := by
        simp [V6.signatureRoot, Zcash.Transaction.Digest.V6.headerNode, headBytes, headerMessage_size,
          trFit, saFit, orFit, irFit, storage]
      exact Nat.lt_of_le_of_lt sized (by decide)

end Zcash.Validation.Historical.ScriptSigningTreeSizes
