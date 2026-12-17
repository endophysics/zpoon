module

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

private theorem appendLE_prepend (prefixBytes out : ByteArray) (width value : Nat) :
    appendLE (prefixBytes ++ out) width value = prefixBytes ++ appendLE out width value := by
  rw [appendLE_prefix (prefixBytes ++ out), appendLE_prefix out, ByteArray.append_assoc]

private theorem appendI64_prepend (prefixBytes out : ByteArray) (value : Int) :
    appendI64 (prefixBytes ++ out) value = prefixBytes ++ appendI64 out value := by
  rw [appendI64_prefix (prefixBytes ++ out), appendI64_prefix out, ByteArray.append_assoc]

private theorem appendVarBytes_prepend (prefixBytes out bytes : ByteArray) :
    appendVarBytes (prefixBytes ++ out) bytes = prefixBytes ++ appendVarBytes out bytes := by
  rw [appendVarBytes_prefix (prefixBytes ++ out), appendVarBytes_prefix out,
    ByteArray.append_assoc]

private theorem appendElements_fastAppend_prepend (prefixBytes out : ByteArray) (values : List ByteArray) :
    appendElements (fun destination signature => destination.fastAppend signature) (prefixBytes ++ out) values =
      prefixBytes ++ appendElements (fun destination signature => destination.fastAppend signature) out values := by
  have appends : AppendElementSpec (fun destination signature => destination.fastAppend signature) id := by
    intro destination signature
    exact ByteArray.fastAppend_eq ..
  rw [appendElements_prefix _ _ appends (prefixBytes ++ out),
    appendElements_prefix _ _ appends out, ByteArray.append_assoc]

private theorem replayHash32 {start cursor next : Cursor} {out : ByteArray} {hash : Hash32}
    (replay : AppendReplay start cursor out) (source : Hash32WireSpec cursor hash next) :
    AppendReplay start next (hash.appendWireBytes out) := by
  have original := Hash32WireSpec.source_extract_eq_appendLE source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendLE_prefix out 32 hash.toNat) original

private theorem replayOpaque {start cursor next : Cursor} {out : ByteArray} {span : Span} {width : Nat}
    (replay : AppendReplay start cursor out) (source : BytesSpec width cursor span next) :
    AppendReplay start next (out.fastAppend (span.extract start.bytes)) := by
  apply replay.fixed source.1 (ByteArray.fastAppend_eq ..)
  rw [replay.sameBytes] at ⊢
  exact (replay.sameBytes ▸ bytesSpec_extract source).symm

private theorem replayI64 {start cursor next : Cursor} {out : ByteArray} {value : Int}
    (replay : AppendReplay start cursor out) (source : I64Spec cursor value next) :
    AppendReplay start next (appendI64 out value) := by
  exact replay.fixed source.1 (appendI64_prefix out value) (appendI64_extract_of_spec source)

private theorem replayFlags {start cursor next : Cursor} {out : ByteArray} {flags : UInt8}
    (replay : AppendReplay start cursor out) (source : Tail.FlagsWireSpec cursor flags next) :
    AppendReplay start next (appendLE out 1 flags.toNat) := by
  obtain ⟨raw, field, flagsEq⟩ := source
  subst flags
  have range : raw < 256 ^ 1 := LESpec_value_range field
  have rawEq : (UInt8.ofNat raw).toNat = raw := by
    simp [Nat.mod_eq_of_lt (by simpa using range)]
  rw [rawEq]
  exact replay.fixed field.1 (appendLE_prefix out 1 raw) (appendLE_extract_of_spec field)

private theorem replayCompactSize {start cursor next : Cursor} {out : ByteArray} {value : Nat}
    (replay : AppendReplay start cursor out) (source : CompactSize64Spec cursor value next) :
    AppendReplay start next (appendCompactSize64 out value) := by
  exact replay.fixed source.consumes (appendCompactSize64_prefix out value)
    (appendCompactSize64_extract_of_spec source)

private theorem replayActionSigs {start cursor next : Cursor} {out : ByteArray} {count : Nat}
    {signatures : List Span}
    (replay : AppendReplay start cursor out)
    (source : Steps (fun cursor signature next => BytesSpec Tail.actionSigBytes cursor signature next)
      count cursor signatures next) :
    AppendReplay start next
      (appendElements (fun destination signature => destination.fastAppend signature) out
        (signatures.map (fun signature => signature.extract start.bytes))) := by
  induction source generalizing out with
  | nil => simpa [appendElements] using replay
  | cons signature rest induction =>
      have first := replayOpaque replay signature
      simpa [appendElements] using induction first

private theorem materializedActionSigsSized {cursor next : Cursor} {count : Nat} {signatures : List Span}
    {bytes : ByteArray} (sameBytes : cursor.bytes = bytes)
    (source : Steps (fun cursor signature next => BytesSpec Tail.actionSigBytes cursor signature next)
      count cursor signatures next) :
    ListAll (fun signature => signature.size = Tail.actionSigBytes)
      (signatures.map (fun signature => signature.extract bytes)) := by
  induction source generalizing bytes with
  | nil => trivial
  | @cons localCount localCursor after localNext signature signatures entry rest induction =>
      change (signature.extract bytes).size = Tail.actionSigBytes ∧
        ListAll (fun signature => signature.size = Tail.actionSigBytes)
          (signatures.map (fun signature => signature.extract bytes))
      constructor
      · have valid : signature.ValidFor bytes := by
          rw [← sameBytes]
          exact bytesSpec_span_valid entry
        rw [Span.extract_size valid, bytesSpec_length entry]
      · exact induction (entry.1.bytes_eq.trans sameBytes)

private theorem materializedActionsWellFormed {cursor next : Cursor} {count : Nat}
    {actions : List Action.View} {bytes : ByteArray} (sameBytes : cursor.bytes = bytes)
    (source : Steps Action.ViewWireSpec count cursor actions next) :
    ListAll Action.Value.WellFormed (actions.map (Action.View.materialize bytes)) := by
  induction source generalizing bytes with
  | nil => trivial
  | @cons localCount localCursor after localNext action actions entry rest induction =>
      change Action.Value.WellFormed (Action.View.materialize bytes action) ∧
        ListAll Action.Value.WellFormed (actions.map (Action.View.materialize bytes))
      constructor
      · simpa [sameBytes] using entry.materialize_wellFormed
      · exact induction (entry.consumes.bytes_eq.trans sameBytes)

private theorem actionSigs_advances {cursor next : Cursor} {count : Nat} {signatures : List Span}
    (valid : cursor.Valid)
    (source : Steps (fun cursor signature next => BytesSpec Tail.actionSigBytes cursor signature next)
      count cursor signatures next) :
    cursor.AdvancesAtLeast next 0 := by
  have preserved := steps_preserve_view Tail.actionSigMinimum source
  refine ⟨valid, preserved.1, preserved.2.1, ?_, ?_⟩
  · simpa using preserved.2.2
  · exact steps_endpoint_within Tail.actionSigMinimum source valid

private theorem actionSigs_position {cursor next : Cursor} {count : Nat} {signatures : List Span}
    (source : Steps (fun cursor signature next => BytesSpec Tail.actionSigBytes cursor signature next)
      count cursor signatures next) :
    next.position = cursor.position + 64 * count := by
  induction source with
  | nil => simp
  | @cons count cursor after next signature signatures entry rest induction =>
      have first := entry.1.position_eq
      change after.position = cursor.position + 64 at first
      omega

private theorem actions_position {cursor next : Cursor} {count : Nat} {actions : List Action.View}
    (source : Steps Action.ViewWireSpec count cursor actions next) :
    next.position = cursor.position + 820 * count := by
  induction source with
  | nil => simp
  | @cons count cursor after next action actions entry rest induction =>
      have first := entry.consumes.position_eq
      change after.position = cursor.position + 820 at first
      omega

namespace Tail

/-- The present Orchard tail has its independently derived physical width. -/
theorem ViewWireSpec.position_eq_width {actionCount : Nat} {cursor : Cursor} {view : View}
    {next : Cursor} (source : ViewWireSpec actionCount cursor view next) :
    next.position = cursor.position + 64 * actionCount + 105 +
      compactSizeWidth view.proof.length + view.proof.length := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, _, _, balance, _, _, anchor, _, _, proofLength, _, _, proof, sigs, binding⟩
  rcases flags with ⟨_, flags, _⟩
  rcases anchor with ⟨_, anchor, _⟩
  have flagsPosition := flags.1.position_eq
  have balancePosition := balance.1.position_eq
  have anchorPosition := anchor.1.position_eq
  have proofLengthPosition := proofLength.position_eq_width
  have proofPosition := proof.1.position_eq
  have sigsPosition := actionSigs_position sigs
  have bindingPosition := binding.1.position_eq
  change afterFlags.position = cursor.position + 1 at flagsPosition
  change afterBalance.position = afterFlags.position + 8 at balancePosition
  change afterAnchor.position = afterBalance.position + 32 at anchorPosition
  change afterActionSigs.position = afterProof.position + 64 * actionCount at sigsPosition
  change next.position = afterActionSigs.position + 64 at bindingPosition
  omega

/-- Appending a present Orchard tail preserves its supplied byte prefix. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  rcases value with ⟨flags, balance, anchor, proof, actionSigs, bindingSig⟩
  calc
    append out { flags, balance, anchor, proof, actionSigs, bindingSig } =
        append (out ++ ByteArray.empty) { flags, balance, anchor, proof, actionSigs, bindingSig } := by simp
    _ = out ++ append ByteArray.empty { flags, balance, anchor, proof, actionSigs, bindingSig } := by
      change
        (appendElements (fun destination signature => destination.fastAppend signature)
          (appendVarBytes
            (anchor.appendWireBytes (appendI64 (appendLE (out ++ ByteArray.empty) 1 flags.toNat) balance))
            proof) actionSigs).fastAppend bindingSig =
          out ++
            (appendElements (fun destination signature => destination.fastAppend signature)
              (appendVarBytes
                (anchor.appendWireBytes
                  (appendI64 (appendLE ByteArray.empty 1 flags.toNat) balance)) proof)
              actionSigs).fastAppend bindingSig
      simp only [Hash32.appendWireBytes]
      rw [appendLE_prepend out ByteArray.empty 1 flags.toNat,
        appendI64_prepend out (appendLE ByteArray.empty 1 flags.toNat) balance,
        appendLE_prepend out (appendI64 (appendLE ByteArray.empty 1 flags.toNat) balance) 32 anchor.toNat,
        appendVarBytes_prepend out
          (appendLE (appendI64 (appendLE ByteArray.empty 1 flags.toNat) balance) 32 anchor.toNat) proof,
        appendElements_fastAppend_prepend out
          (appendVarBytes
            (appendLE (appendI64 (appendLE ByteArray.empty 1 flags.toNat) balance) 32 anchor.toNat) proof)
          actionSigs]
      simp only [ByteArray.fastAppend_eq, ByteArray.append_assoc]

/-- Re-encoding a present zero-copy Orchard tail recovers its exact source interval. -/
theorem ViewWireSpec.append_reconstruct {actionCount : Nat} {cursor : Cursor} {view : View}
    {next : Cursor} (source : ViewWireSpec actionCount cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, _, _, balance, _, _, anchor, _, _, proofLength, _, _, proof, sigs, binding⟩
  have flagsReplay := replayFlags (AppendReplay.initial cursor) flags
  have balanceReplay := replayI64 flagsReplay balance
  have anchorReplay := replayHash32 balanceReplay anchor
  have countReplay := replayCompactSize anchorReplay proofLength
  have proofReplay := replayOpaque countReplay proof
  have sigsReplay := replayActionSigs proofReplay sigs
  have bindingReplay := replayOpaque sigsReplay binding
  have proofBytes : afterProofLength.bytes = cursor.bytes := by
    exact proof.1.bytes_eq.symm.trans proofReplay.sameBytes
  have proofValid : view.proof.ValidFor cursor.bytes := by
    rw [← proofBytes]
    exact bytesSpec_span_valid proof
  have proofSize : (view.proof.extract cursor.bytes).size = view.proof.length := by
    rw [Span.extract_size proofValid, bytesSpec_length proof]
  change
    (appendElements (fun destination signature => destination.fastAppend signature)
      (appendVarBytes
        (view.anchor.appendWireBytes (appendI64 (appendLE ByteArray.empty 1 view.flags.toNat) view.balance))
        (view.proof.extract cursor.bytes))
      (view.actionSigs.map (fun signature => signature.extract cursor.bytes))).fastAppend
        (view.bindingSig.extract cursor.bytes) =
      cursor.bytes.extract cursor.position next.position
  rw [appendVarBytes, proofSize]
  exact bindingReplay.original

/-- Materializing a present Orchard tail produces a writer-valid tail value. -/
theorem ViewWireSpec.materialize_wellFormed {actionCount : Nat} {cursor : Cursor} {view : View}
    {next : Cursor} (source : ViewWireSpec actionCount cursor view next) :
    (View.materialize cursor.bytes view).WellFormed actionCount := by
  rcases source with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
    afterActionSigs, flags, _, _, balance, _, _, anchor, _, _, proofLength, _, _, proof, sigs, binding⟩
  rcases flags with ⟨_, flagsField, _⟩
  rcases anchor with ⟨_, anchorField, _⟩
  have afterFlagsBytes : afterFlags.bytes = cursor.bytes := flagsField.1.bytes_eq
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes := balance.1.bytes_eq.trans afterFlagsBytes
  have afterAnchorBytes : afterAnchor.bytes = cursor.bytes := anchorField.1.bytes_eq.trans afterBalanceBytes
  have afterProofLengthBytes : afterProofLength.bytes = cursor.bytes :=
    proofLength.consumes.bytes_eq.trans afterAnchorBytes
  have afterProofBytes : afterProof.bytes = cursor.bytes := proof.1.bytes_eq.trans afterProofLengthBytes
  have afterActionSigsBytes : afterActionSigs.bytes = cursor.bytes :=
    (steps_preserve_view actionSigMinimum sigs).1.trans afterProofBytes
  unfold Value.WellFormed View.materialize
  refine ⟨I64Spec_value_range balance, ?_, by simpa using sigs.length_eq, ?_, ?_⟩
  · have valid : view.proof.ValidFor cursor.bytes := by
      rw [← afterProofLengthBytes]
      exact bytesSpec_span_valid proof
    rw [Span.extract_size valid, bytesSpec_length proof]
    exact CompactSize64Spec_value_range proofLength
  · exact materializedActionSigsSized afterProofBytes sigs
  · have valid : view.bindingSig.ValidFor cursor.bytes := by
      rw [← afterActionSigsBytes]
      exact bytesSpec_span_valid binding
    rw [Span.extract_size valid, bytesSpec_length binding]

/-- A present Orchard tail transports unchanged across an agreeing source replacement. -/
theorem ViewWireSpec.replace_source {actionCount : Nat} {cursor next replacement : Cursor}
    {view : View} (source : ViewWireSpec actionCount cursor view next)
    (frame : cursor.Replacement next replacement) :
    ViewWireSpec actionCount replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterFlags, afterBalance, afterAnchor, afterProofLength,
    afterProof, afterActionSigs, flags, flagsStart, flagsStop, balance, balanceStart, balanceStop,
    anchor, anchorStart, anchorStop, proofLength, lengthStart, lengthStop, proof, sigs, binding⟩
  rcases flags with ⟨rawFlags, flagsField, flagsEq⟩
  rcases anchor with ⟨rawAnchor, anchorField, anchorEq⟩
  have flagsPosition := flagsField.1.position_eq
  have balancePosition := balance.1.position_eq
  have anchorPosition := anchorField.1.position_eq
  have proofLengthPosition := proofLength.position_eq_width
  have proofPosition := proof.1.position_eq
  have proofValid := proof.1.nextValid
  have sigsAdvance := actionSigs_advances proofValid sigs
  have sigsOrder := sigsAdvance.position_le
  have bindingPosition := binding.1.position_eq
  have bindingOrder := binding.1.advances.position_le
  have flagsLast : afterFlags.position ≤ next.position := by omega
  have balanceLast : afterBalance.position ≤ next.position := by omega
  have anchorLast : afterAnchor.position ≤ next.position := by omega
  have proofLengthLast : afterProofLength.position ≤ next.position := by omega
  have proofLast : afterProof.position ≤ next.position := by omega
  have sigsLast : afterActionSigs.position ≤ next.position := by omega
  obtain ⟨flagsFrame, tail⟩ := frame.split flagsField.1.advances flagsLast
  obtain ⟨balanceFrame, tail⟩ := tail.split balance.1.advances balanceLast
  obtain ⟨anchorFrame, tail⟩ := tail.split anchorField.1.advances anchorLast
  obtain ⟨proofLengthFrame, tail⟩ := tail.split proofLength.consumes.advances proofLengthLast
  obtain ⟨proofFrame, tail⟩ := tail.split proof.1.advances proofLast
  obtain ⟨sigsFrame, bindingFrame⟩ := tail.split sigsAdvance sigsLast
  exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _, _, _, _, _, _,
    ⟨rawFlags, flagsField.replace_source flagsFrame, flagsEq⟩,
    flagsStart.trans frame.start_eq.symm, flagsStop,
    balance.replace_source balanceFrame, balanceStart, balanceStop,
    ⟨rawAnchor, anchorField.replace_source anchorFrame, anchorEq⟩,
    anchorStart, anchorStop,
    proofLength.replace_source proofLengthFrame, lengthStart, lengthStop,
    proof.replace_source proofFrame,
    sigs.replace_source actionSigMinimum (fun entry localFrame => entry.replace_source localFrame) sigsFrame,
    binding.replace_source bindingFrame⟩

end Tail

/-- The complete Orchard region has the ZIP 225 count-plus-present-tail width. -/
theorem ViewWireSpec.position_eq_width {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    next.position = cursor.position + compactSizeWidth view.actions.length +
      match view.actions, view.tail with
      | [], none => 0
      | _ :: _, some tail =>
          884 * view.actions.length + 105 + compactSizeWidth tail.proof.length + tail.proof.length
      | _, _ => 0 := by
  rcases source with ⟨_, _, afterActions, actions, tail⟩
  rcases view with ⟨span, actionViews, tailView⟩
  rcases actions with ⟨count, afterCount, countField, countLength, actionSteps⟩
  have countPosition := countField.position_eq_width
  have stepsPosition := actions_position actionSteps
  have afterActionsPosition :
      afterActions.position = cursor.position + compactSizeWidth actionViews.length +
        820 * actionViews.length := by
    calc
      afterActions.position = afterCount.position + 820 * count := stepsPosition
      _ = (cursor.position + compactSizeWidth count) + 820 * count := by rw [countPosition]
      _ = cursor.position + compactSizeWidth actionViews.length + 820 * actionViews.length := by
        rw [← countLength]
  cases actionViews with
  | nil =>
      cases tailView with
      | none =>
          change afterActions = next at tail
          subst next
          simpa using afterActionsPosition
      | some present => simp at tail
  | cons first rest =>
      cases tailView with
      | none => simp at tail
      | some present =>
          change next.position = cursor.position + compactSizeWidth (first :: rest).length +
            (884 * (first :: rest).length + 105 + compactSizeWidth present.proof.length +
              present.proof.length)
          change Tail.ViewWireSpec (first :: rest).length afterActions present next at tail
          have tailPosition := Tail.ViewWireSpec.position_eq_width tail
          omega

/-- Appending a complete Orchard region preserves the supplied output prefix. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  rcases value with ⟨actions, tail⟩
  cases tail with
  | none =>
      change appendCounted out Action.append actions = out ++ appendCounted ByteArray.empty Action.append actions
      exact appendCounted_prefix Action.append (fun value => Action.append ByteArray.empty value)
        Action.append_prefix out actions
  | some tail =>
      change Tail.append (appendCounted out Action.append actions) tail =
        out ++ Tail.append (appendCounted ByteArray.empty Action.append actions) tail
      calc
        Tail.append (appendCounted out Action.append actions) tail =
            appendCounted out Action.append actions ++ Tail.append ByteArray.empty tail :=
          Tail.append_prefix _ _
        _ = (out ++ appendCounted ByteArray.empty Action.append actions) ++
            Tail.append ByteArray.empty tail := by
          rw [appendCounted_prefix Action.append (fun value => Action.append ByteArray.empty value)
            Action.append_prefix out actions]
        _ = out ++ (appendCounted ByteArray.empty Action.append actions ++
            Tail.append ByteArray.empty tail) := ByteArray.append_assoc
        _ = out ++ Tail.append (appendCounted ByteArray.empty Action.append actions) tail :=
          congrArg (fun bytes => out ++ bytes)
            (Tail.append_prefix (appendCounted ByteArray.empty Action.append actions) tail).symm

/-- Re-encoding a complete zero-copy Orchard region recovers its exact source interval. -/
theorem ViewWireSpec.append_reconstruct {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  rcases source with ⟨_, _, afterActions, actions, tail⟩
  rcases view with ⟨span, actionViews, tailView⟩
  let actionsOut := appendCounted ByteArray.empty Action.append
    (actionViews.map (Action.View.materialize cursor.bytes))
  have actionsReplay : AppendReplay cursor afterActions actionsOut := by
    simpa [actionsOut] using (AppendReplay.initial cursor).counted actions Action.elementMinimum
      Action.View.materialize Action.append Action.append_prefix
      (fun entry => entry.append_reconstruct.symm)
  cases actionViews with
  | nil =>
      cases tailView with
      | none =>
          change afterActions = next at tail
          subst next
          change actionsOut = cursor.bytes.extract cursor.position afterActions.position
          exact actionsReplay.original
      | some present => simp at tail
  | cons first rest =>
      cases tailView with
      | none => simp at tail
      | some present =>
          change Tail.ViewWireSpec (first :: rest).length afterActions present next at tail
          have total : AppendReplay cursor next
              (Tail.append actionsOut (Tail.View.materialize cursor.bytes present)) :=
            actionsReplay.advance (Tail.ViewWireSpec.advances tail) (by
              change Tail.append actionsOut
                (Tail.View.materialize cursor.bytes present) =
                  actionsOut ++ afterActions.bytes.extract afterActions.position next.position
              rw [Tail.append_prefix, ← actionsReplay.sameBytes, tail.append_reconstruct])
          change Tail.append actionsOut (Tail.View.materialize cursor.bytes present) =
            cursor.bytes.extract cursor.position next.position
          exact total.original

/-- Materializing a complete source-valid Orchard region produces a writer-valid value. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  rcases source with ⟨_, _, afterActions, actions, tail⟩
  rcases view with ⟨span, actionViews, tailView⟩
  rcases actions with ⟨count, afterCount, countField, countLength, actionSteps⟩
  have afterCountBytes : afterCount.bytes = cursor.bytes := countField.consumes.bytes_eq
  have actionsWellFormed := materializedActionsWellFormed afterCountBytes actionSteps
  have actionsBound : actionViews.length ≤ maxCompactSize64 := by
    rw [countLength]
    exact CompactSize64Spec_value_range countField
  unfold Value.WellFormed View.materialize
  refine ⟨by simpa using actionsBound, actionsWellFormed, ?_⟩
  cases actionViews with
  | nil =>
      cases tailView with
      | none => trivial
      | some present => simp at tail
  | cons first rest =>
      cases tailView with
      | none => simp at tail
      | some present =>
          change Tail.ViewWireSpec (first :: rest).length afterActions present next at tail
          have afterActionsBytes : afterActions.bytes = cursor.bytes :=
            (steps_preserve_view Action.elementMinimum actionSteps).1.trans afterCountBytes
          have tailWellFormed := tail.materialize_wellFormed
          rw [afterActionsBytes] at tailWellFormed
          simpa only [List.map_cons, List.length_cons, List.length_map, Option.map_some] using tailWellFormed

/-- A complete Orchard source relation transports through an agreeing replacement range. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterActions, actions, tail⟩
  have actionsAdvance := actions.advances Action.elementMinimum
  rcases view with ⟨span, actionViews, tailView⟩
  cases actionViews with
  | nil =>
      cases tailView with
      | none =>
          change afterActions = next at tail
          subst next
          exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _,
            actions.replace_source Action.elementMinimum
              (fun entry localFrame => entry.replace_source localFrame) frame, rfl⟩
      | some present => simp at tail
  | cons first rest =>
      cases tailView with
      | none => simp at tail
      | some present =>
          change Tail.ViewWireSpec (first :: rest).length afterActions present next at tail
          have tailAdvance := Tail.ViewWireSpec.advances tail
          obtain ⟨actionsFrame, tailFrame⟩ := frame.split actionsAdvance tailAdvance.position_le
          exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _,
            actions.replace_source Action.elementMinimum
              (fun entry localFrame => entry.replace_source localFrame) actionsFrame,
            tail.replace_source tailFrame⟩

end Zcash.Pools.Orchard.WireV5
