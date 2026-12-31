module

public import Zcash.Experimental.NU8.Monetary.Opening

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement
open Zcash.Chain.Historical.Monetary (ShieldedPool)
open Zcash.Experimental.NU8.Authorization.Shielded (ActionSemanticAlgorithms Call ActionPlan)
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open ShieldedState (Bundle)

def protocolPool : Zcash.Transaction.V7.Shielded.Pool → ShieldedPool
  | .orchard => .orchard
  | .ironwood => .ironwood

private theorem ordered_at {α β} {rel : α → β → Prop} {xs ys} (ordered : OrderedActions rel xs ys)
    {i : Nat} {x : α} (atX : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ rel x y := by
  induction ordered generalizing i with
  | nil => simp at atX
  | cons first _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj atX
      exact ⟨_,rfl,first⟩
    | succ i => exact ih atX

private theorem anchor_word {v} {b : ActionPlan} {flags a row} (source : PlanSource v b)
    (fields : RowSource b flags a row) :
    ShieldedState.anchorValue b.source.owner.authCursor.bytes b.source.body.auth.anchor = encodeBase row.anchor := by
  obtain ⟨afterAnchor, _, _, anchor, _, _, _⟩ := source.wire.2.2.1
  let c := b.source.owner.authCursor
  let raw := littleEndianValue c.bytes c.position 32
  have wire : Zcash.Encoding.Words.Hash32WireSpec c (BitVec.ofNat 256 raw) afterAnchor := ⟨raw,⟨anchor.1,rfl⟩,rfl⟩
  have encoded := Zcash.Encoding.Words.Hash32WireSpec.source_extract_eq_toWireBytes wire
  have bytes := fields.anchor
  rw [Span.extract, anchor.2.1, anchor.2.2] at bytes
  have same := congrArg Hash32.ofWireBytes (encoded.symm.trans bytes.symm)
  simp only [Hash32.ofWireBytes_toWireBytes, Option.some.injEq] at same
  simpa only [ShieldedState.anchorValue, anchor.2.1, c, raw] using same

private theorem bundle_readback {m p plan es u}
    (use : AcceptedUse m p plan es u) (body : u.resolved.frame.body = .modern u.view u.roots) :
    ∃ b, (ShieldedState.events u.resolved).bundle (statePool (protocolPool u.action.pool)) = some b ∧
      b.balance = u.action.source.owner.balance ∧
      b.anchor = some (ShieldedState.anchorValue u.action.source.owner.authCursor.bytes
        u.action.source.body.auth.anchor, u.action.source.body.auth.anchor) ∧
      ShieldedState.ActionReadback u.action.source.body.effects.actions b := by
  have read := (ShieldedState.events_readback u.resolved).2.2.2.2
  rw [body] at read
  have region := use.source.region
  cases pool : u.action.pool with
  | orchard =>
    have read := read.2.1
    rw [pool] at region
    change u.view.shielded.orchard = some u.action.source at region
    rw [region] at read
    cases hit : (ShieldedState.events u.resolved).orchard with
    | none => simp [ShieldedState.ModernActionReadback,hit] at read
    | some b => exact ⟨b,by simpa [pool,protocolPool,statePool,ShieldedState.Events.bundle] using hit,
        by simpa [ShieldedState.ModernActionReadback,hit] using read⟩
  | ironwood =>
    have read := read.2.2
    rw [pool] at region
    change u.view.shielded.ironwood = some u.action.source at region
    rw [region] at read
    cases hit : (ShieldedState.events u.resolved).ironwood with
    | none => simp [ShieldedState.ModernActionReadback,hit] at read
    | some b => exact ⟨b,by simpa [pool,protocolPool,statePool,ShieldedState.Events.bundle] using hit,
        by simpa [ShieldedState.ModernActionReadback,hit] using read⟩

/-- The selected original aggregate's ordered return is normalized without
changing the physical flags, commitment order or nullifier order. -/
private theorem action_v7_opened {m p plan es u primitives ws}
    (use : AcceptedUse m p plan es u) (body : u.resolved.frame.body = .modern u.view u.roots)
    (ordered : OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) use.input.actions ws)
    (net : Fees.delta u.view.envelope u.action.pool.typeId = totalNet ws) :
    ∃ b wire, (ShieldedState.events u.resolved).bundle (statePool (protocolPool u.action.pool)) = some b ∧
      actionWire u.resolved (u.action.pool == .ironwood) = some wire ∧ ActionOpened primitives b wire ws := by
  obtain ⟨b, bAt, value, anchor, spend, output⟩ := bundle_readback use body
  have count := congrArg List.length use.source.layout.1
  simp only [List.length_map] at count
  have matrix : u.action.actions.length = use.input.actions.length := use.rows.matrix.source.length_eq
  have size := count.symm.trans (matrix.trans ordered.length_eq)
  let wire : ActionWire := ⟨u.action.source.body.effects.actions,
    Zcash.Transaction.V7.Shielded.Protocol.enableSpends use.rows.flags,
    Zcash.Transaction.V7.Shielded.Protocol.enableOutputs use.rows.flags, restriction u.action.pool use.rows.flags⟩
  have physical : actionWire u.resolved (u.action.pool == .ironwood) = some wire := by
    have region := use.source.region
    cases pool : u.action.pool
    · rw [pool] at region
      change u.view.shielded.orchard = some u.action.source at region
      simp [actionWire, body, pool, ActionWire.modern, region, use.rows.flagsAt, wire]
    · rw [pool] at region
      change u.view.shielded.ironwood = some u.action.source at region
      simp [actionWire, body, pool, ActionWire.modern, region, use.rows.flagsAt, wire]
  refine ⟨b, wire, bAt, physical, spend.1.trans size, output.1.trans size, ⟨_, ordered, ?_⟩,
    value.trans (use.source.balance.trans net)⟩
  intro j f selected
  obtain ⟨effect, atEffect, rfl⟩ := fieldStream_at spend selected
  obtain ⟨action, input, _, _, effectEq, _, _, atInput, fields, _, _⟩ := use.actionAt atEffect
  obtain ⟨w, atW, rel⟩ := ordered_at ordered atInput
  refine ⟨_, effect, input, w, output.2 j effect atEffect, atEffect, atInput, atW, rel, ?_, ?_, ?_, ?_, ?_,
    fields.spend, fields.output, fields.cross⟩
  · simp [anchor, anchor_word use.source fields, decodeBase_encodeBase]
  · exact effectEq ▸ fields.nullifier
  · exact effectEq ▸ fields.cmx
  · exact effectEq ▸ fields.cv
  · exact effectEq ▸ fields.rk

/-- Exact reached aggregate input and paired binding opening, independent
of native vs locally checked extraction. -/
theorem action_v7_ordered {m p plan es u primitives ws sem Transcript}
    (use : AcceptedUse m p plan es u) (body : u.resolved.frame.body = .modern u.view u.roots)
    (group : m.group = Zcash.Primitives.Pallas.group) (t : Transcript)
    (ordered : OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) use.input.actions ws)
    (binding : m.shielded.meaning (u.job p) ⟨.binding,
      .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
      sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
        u.action.binding.message u.action.binding.signature)
    (conditions : BindingConditions m.group primitives sem u.action (bindingKey m.group u.action use.input.actions) ws t) :
    ∃ b wire, (ShieldedState.events u.resolved).bundle (statePool (protocolPool u.action.pool)) = some b ∧
      actionWire u.resolved (u.action.pool == .ironwood) = some wire ∧ ActionOpened primitives b wire ws := by
  exact action_v7_opened use body ordered
    (use.hiddenBalance (group.symm ▸ ordered) (group.symm ▸ Zcash.Primitives.Pallas.laws) binding conditions)

/-- Native proof extraction is conditional on the actual aggregate judgment,
not on a second supplied matrix or an independently accepted transcript. -/
theorem action_v7_native {m p plan es u primitives Transcript sem}
    (use : AcceptedUse m p plan es u) (body : u.resolved.frame.body = .modern u.view u.roots)
    (group : m.group = Zcash.Primitives.Pallas.group)
    (returns : Transcript → Option (List AuxiliaryInputs)) (t : Transcript)
    (extract : m.shielded.meaning (u.job p) ⟨.aggregateProof, .proof (encodedRows use.input.actions) use.input.proof⟩ →
      ∃ ws, returns t = some ws ∧
        OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) use.input.actions ws)
    (binding : m.shielded.meaning (u.job p) ⟨.binding,
      .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
      sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
        u.action.binding.message u.action.binding.signature)
    (conditions : ∀ ws, returns t = some ws → BindingConditions m.group primitives sem u.action
      (bindingKey m.group u.action use.input.actions) ws t) :
    ∃ ws b wire, returns t = some ws ∧
      (ShieldedState.events u.resolved).bundle (statePool (protocolPool u.action.pool)) = some b ∧
      actionWire u.resolved (u.action.pool == .ironwood) = some wire ∧ ActionOpened primitives b wire ws := by
  obtain ⟨ws, returned, ordered⟩ := extract use.nativeAggregate
  have net := use.hiddenBalance (group.symm ▸ ordered) (group.symm ▸ Zcash.Primitives.Pallas.laws)
    binding (conditions ws returned)
  obtain ⟨b, wire, found, physical, opened⟩ := action_v7_opened use body ordered net
  exact ⟨ws,b,wire,returned,found,physical,opened⟩

open Zcash.Validation.Historical
open Acceptance.MixedShielded (OldPool OldRow)

def legacyPool (ironwood : Bool) : ShieldedPool :=
  if ironwood then .ironwood else .orchard

def legacyJobPool (ironwood : Bool) : OldPool :=
  if ironwood then .ironwood else .orchard

private theorem checked_coordinates {raw : Hash32} {point : Point}
    (checked : Authorization.Shielded.actionPointCoordinates raw
      (encodeBase point.coordinates.1) (encodeBase point.coordinates.2) = true) : Point.Decodes raw point := by
  let result := checkedPoint _ _ _ checked
  have x := congrArg decodeBase result.property.2.1
  have y := congrArg decodeBase result.property.2.2
  simp only [decodeBase_encodeBase, Option.some.injEq] at x y
  have equal : result.val = point := by
    generalize result.val = other at x y ⊢
    cases other with
    | identity =>
      exact ((Point.extract_eq_zero_iff point).mp x.symm).symm
    | affine xa ya ac ax ay =>
      cases point with
      | identity => exact ((Point.extract_eq_zero_iff _).mp x)
      | affine xb yb bc bx by' =>
        cases x; cases y; rfl
  exact equal ▸ result.property.1

private theorem flags_equal {a b : Bool}
    (same : encodeBase (flagField a) = BitVec.ofNat 256 (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> simp_all [encode_flag]

private theorem legacy_fields {ironwood tail effect input}
    (checked : Acceptance.MixedShielded.oldActionRow ironwood tail effect
      (PublicInputs.instanceValues input |>.map encodeBase) = true) :
    decodeBase tail.anchor = some input.anchor ∧ decodeBase effect.nullifier = some input.nullifier ∧
      decodeBase effect.cmx = some input.cmx ∧ Point.Decodes effect.cv input.cv ∧ Point.Decodes effect.rk input.rk ∧
      input.enableSpends = V6Projection.Body.enableSpends tail.flags ∧
      input.enableOutputs = V6Projection.Body.enableOutputs tail.flags ∧
      input.disableCrossAddress = some (if ironwood then !V6Projection.Body.enableCrossAddress tail.flags else true) := by
  cases cross : input.disableCrossAddress with
  | none => simp [PublicInputs.instanceValues, cross, Acceptance.MixedShielded.oldActionRow] at checked
  | some flag =>
    simp [PublicInputs.instanceValues, cross, Acceptance.MixedShielded.oldActionRow] at checked
    obtain ⟨anchor,nf,cm,spend,output,restricted⟩ := checked.1.1.1
    refine ⟨?_, ?_, ?_, checked_coordinates checked.1.1.2, checked_coordinates checked.2,
      flags_equal spend, flags_equal output, ?_⟩
    · rw [← anchor, decodeBase_encodeBase]
    · rw [← nf, decodeBase_encodeBase]
    · rw [← cm, decodeBase_encodeBase]
    · apply congrArg some
      apply flags_equal
      cases ironwood <;> simpa using restricted

private theorem legacy_event {r : Coins.Resolved} {v : ActionAuthorization.TxView}
    {ironwood : Bool} {component : Zcash.Pools.Orchard.WireV5.View} {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (body : r.frame.body = .old (legacyBody v))
    (region : v.region (if ironwood then .ironwood else .orchard) = some component)
    (tailAt : component.tail = some tail) :
    ∃ b, (ShieldedState.events r).bundle (statePool (legacyPool ironwood)) = some b ∧
      b.balance = tail.balance ∧ b.anchor = some (tail.anchor,tail.anchorSpan) ∧
      ShieldedState.ActionReadback component.actions b := by
  have source := (ShieldedState.events_readback r).2.2.2.2
  rw [body] at source
  have old : ShieldedState.OldActionReadback component
      ((ShieldedState.events r).bundle (statePool (legacyPool ironwood))) := by
    cases v <;> cases ironwood <;>
      simp only [ActionAuthorization.TxView.region, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at region
    · subst component; exact source.2.1
    · contradiction
    · subst component; exact source.2.1
    · subst component; exact source.2.2
  cases found : (ShieldedState.events r).bundle (statePool (legacyPool ironwood)) with
  | none => simp [ShieldedState.OldActionReadback, tailAt, found] at old
  | some b => exact ⟨b, rfl, by simpa [ShieldedState.OldActionReadback, tailAt, found] using old⟩

def ActionLegacyOpens (m : Acceptance.Meaning) (work : Acceptance.Work) (answers : Acceptance.Answers)
    (i : Nat) (v : ActionAuthorization.TxView) (ironwood : Bool) (component : Zcash.Pools.Orchard.WireV5.View)
    (primitives : Primitives) (ws : List AuxiliaryInputs) : Prop :=
  ∀ (row : OldRow) (k : Nat) e tail matrix,
    (Acceptance.MixedShielded.jobs work.plan)[Acceptance.RedPallas.jobIndex work.plan i k]? =
      some (.old row (legacyJobPool ironwood)) →
    answers.shielded[Acceptance.RedPallas.jobIndex work.plan i k]? = some e →
    component.tail = some tail →
    Acceptance.MixedShielded.oldActionRows ironwood tail component.actions matrix = true →
    (.old row (legacyJobPool ironwood) : Acceptance.MixedShielded.Job).BindingFold m.group e →
    (e.receipts.map Authorization.Shielded.Receipt.call)[0]? =
      some ⟨.aggregateProof, .proof matrix (tail.proof.extract v.bytes)⟩ →
    m.shielded.meaning (.old row (legacyJobPool ironwood)) ⟨.aggregateProof, .proof matrix (tail.proof.extract v.bytes)⟩ →
    m.shielded.meaning (.old row (legacyJobPool ironwood)) ⟨.binding, .signature e.derived row.message
      (tail.bindingSig.extract v.bytes)⟩ →
    ∃ (inputs : List PublicInputs),
      encodedRows inputs = matrix ∧
      OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) inputs ws ∧
      inputs.length < 2 ^ 16 ∧ SignedBalance tail.balance ∧
      ∃ (zero : ZeroOpening Zcash.Primitives.Pallas.group
        (Zcash.Primitives.Pallas.group.bindingKey (inputs.map PublicInputs.cv) tail.balance)),
        ¬ DistinctValueOpenings Zcash.Primitives.Pallas.group
          (Zcash.Primitives.Pallas.group.bindingKey (inputs.map PublicInputs.cv) tail.balance)
          (residualOpening ws tail.balance) zero.opening

/-- At the V5/V6 source job, catch the exact checked matrix and its two
authenticated compact resources (aggregate assignment and binding opening).
The two legacy pools are distinguished even when their checked rows agree. -/
theorem action_old_opened {m q after build c work answers auth trees mmr primitives} {i : Nat}
    {v : ActionAuthorization.TxView} {resolved : Coins.Resolved} {body : Fees.LegacyBody}
    (step : Acceptance.Transition m q after build c work answers auth trees mmr)
    (wire : c.prepared.block.view.transactions[i]? = some (.old v.supported))
    (atRow : c.prepared.proposal.rows[i]? = some resolved) (old : resolved.frame.body = .old body)
    (ironwood : Bool) {component : Zcash.Pools.Orchard.WireV5.View}
    (region : v.region (if ironwood then .ironwood else .orchard) = some component)
    (present : component.tail.isSome = true) {ws : List AuxiliaryInputs}
    (opens : ActionLegacyOpens m work answers i v ironwood component primitives ws) :
    ∃ b wire, (ShieldedState.events resolved).bundle (statePool (legacyPool ironwood)) = some b ∧
      actionWire resolved ironwood = some wire ∧ ActionOpened primitives b wire ws := by
  obtain ⟨previous,message,_,_,scheduled⟩ := step.shielded.old i v resolved body wire atRow old
  have member : legacyJobPool ironwood ∈ Acceptance.MixedShielded.pools v := by
    cases ironwood
    · exact Acceptance.MixedShielded.orchard_pool_present v region present
    · exact Acceptance.MixedShielded.ironwood_pool_present v region present
  obtain ⟨k, slot⟩ := List.mem_iff_getElem?.mp member
  let row : OldRow := ⟨i,resolved,v,previous,message,Acceptance.MixedShielded.pools v⟩
  have jobAt : (Acceptance.MixedShielded.jobs work.plan)[Acceptance.RedPallas.jobIndex work.plan i k]? =
      some (.old row (legacyJobPool ironwood)) :=
    Acceptance.RedPallas.job_at scheduled (by simp [Acceptance.RedPallas.rowJobs,row,List.getElem?_map,slot])
  obtain ⟨e, evidenceAt, associated, _⟩ := step.shielded.ordered.at jobAt
  have callsMeaning := Acceptance.SaplingInputs.verifiedAt step.shielded.verified jobAt evidenceAt
  have checked : Acceptance.MixedShielded.checkOldAction row ironwood e.derived e.receipts = true := by
    cases ironwood <;> exact associated
  obtain ⟨someComponent, tail, matrix, other, tailAt, _, read, count, calls⟩ :=
    Acceptance.MixedShielded.checkOldAction_source checked
  change v.region _ = some someComponent at other
  cases Option.some.inj (other.symm.trans region)
  have meaning {call : Call} (mem : call ∈ e.receipts.map Authorization.Shielded.Receipt.call) :
      m.shielded.meaning (.old row (legacyJobPool ironwood)) call := by
    obtain ⟨receipt, hr, rfl⟩ := List.mem_map.mp mem
    exact callsMeaning receipt hr
  have aggregate := meaning (show (⟨.aggregateProof, .proof matrix (tail.proof.extract v.bytes)⟩ : Call) ∈
      e.receipts.map Authorization.Shielded.Receipt.call from by
    rw [calls]; exact List.mem_cons_self)
  have binding := meaning (show (⟨.binding, .signature e.derived row.message
      (tail.bindingSig.extract v.bytes)⟩ : Call) ∈ e.receipts.map Authorization.Shielded.Receipt.call from by
    rw [calls, List.mem_cons, List.mem_append]
    exact .inr (.inr List.mem_cons_self))
  have aggregateAt : (e.receipts.map Authorization.Shielded.Receipt.call)[0]? =
      some ⟨.aggregateProof, .proof matrix (tail.proof.extract v.bytes)⟩ := by rw [calls]; rfl
  obtain ⟨inputs, encoded, ordered, bounded, signed, zero, secure⟩ := opens row k e tail matrix jobAt evidenceAt
    tailAt read (step.shielded.folds _ _ _ jobAt evidenceAt) aggregateAt aggregate binding
  have algebra := BundleOpenings.of_actionRelations ordered
  have within : (inputs.map PublicInputs.cv).length < 2 ^ 16 := by simpa using bounded
  have net := conditionalBalance (Transcript := Unit)
    (obtained := fun _ _ _ first second => first = residualOpening ws tail.balance ∧ second = zero.opening)
    (transcript := ()) (message := Coins.digestPoint row.message) Zcash.Primitives.Pallas.laws algebra
    tail.balance within signed zero ⟨rfl,rfl⟩ (by rintro _ _ ⟨rfl,rfl⟩; exact secure)
  have same := legacy_frame_of_transition step wire atRow old
  have resolvedBody := old.trans (congrArg Coins.Body.old same)
  obtain ⟨b, found, value, anchor, spend, output⟩ := legacy_event resolvedBody region tailAt
  let shape : ActionWire := ⟨component.actions, V6Projection.Body.enableSpends tail.flags,
    V6Projection.Body.enableOutputs tail.flags,
    if ironwood then !V6Projection.Body.enableCrossAddress tail.flags else true⟩
  have shapeAt : actionWire resolved ironwood = some shape := by
    cases v <;> cases ironwood <;>
      simp only [ActionAuthorization.TxView.region, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at region
    · subst component; simp [actionWire, resolvedBody, legacyBody, V5Projection.fields, ActionWire.old, tailAt, shape]
    · contradiction
    · subst component
      simp only [Zcash.Transaction.V6.View.orchard] at tailAt
      simp [actionWire, resolvedBody, legacyBody, V6Projection.fields, V6Projection.Body.orchard,
        Zcash.Transaction.V6.View.orchard, Zcash.Transaction.V6.View.replaceSource,
        Zcash.Transaction.V5.View.replaceSource, ActionWire.old, tailAt, shape]
    · subst component
      simp [actionWire, resolvedBody, legacyBody, V6Projection.fields, V6Projection.Body.ironwood,
        Zcash.Transaction.V6.View.replaceSource, ActionWire.old, tailAt, shape]
  rw [← encoded, encodedRows, List.length_map] at count
  have len := count.trans ordered.length_eq
  refine ⟨b, shape, found, shapeAt, spend.1.trans len, output.1.trans len, ⟨inputs, ordered, ?_⟩, value.trans net⟩
  intro j f selected
  obtain ⟨effect, atEffect, rfl⟩ := fieldStream_at spend selected
  have inside := (List.getElem?_eq_some_iff.mp atEffect).1
  rw [count] at inside
  let input := inputs[j]
  have atInput : inputs[j]? = some input := List.getElem?_eq_getElem inside
  obtain ⟨w, atW, rel⟩ := ordered_at ordered atInput
  have atMatrix : matrix[j]? = some (input.instanceValues.map encodeBase) := by
    simp [← encoded, encodedRows, List.getElem?_map, atInput]
  obtain ⟨a,nf,cm,cv,rk,sp,op,cross⟩ := legacy_fields (Acceptance.MixedShielded.oldActionRows_at read atEffect atMatrix)
  exact ⟨_,effect,input,w,output.2 j effect atEffect,atEffect,atInput,atW,rel,
    by simpa [anchor, Function.comp_def] using a,nf,cm,cv,rk,sp,op,cross⟩

/-- Disabled flags constrain the old and new amounts of the very witness
selected at this original Action, not whether a structural row is present. -/
theorem action_v7_disabled {m p plan es u primitives ws} (use : AcceptedUse m p plan es u)
    (ordered : OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) use.input.actions ws)
    {i : Nat} {effect : Zcash.Pools.Orchard.WireV5.Action.View}
    (hit : u.action.source.body.effects.actions[i]? = some effect) :
    ∃ aux, ws[i]? = some aux ∧
      (Zcash.Transaction.V7.Shielded.Protocol.enableSpends use.rows.flags = false → aux.oldValue = 0) ∧
      (Zcash.Transaction.V7.Shielded.Protocol.enableOutputs use.rows.flags = false → aux.newValue = 0) := by
  obtain ⟨_, input, _, _, _, _, _, atInput, fields, _, _⟩ := use.actionAt hit
  obtain ⟨aux, atAux, relation⟩ := ordered_at ordered atInput
  exact ⟨aux, atAux, fun h => relation.oldValue_of_disabled (fields.spend.trans h),
    fun h => relation.newValue_of_disabled (fields.output.trans h)⟩

theorem action_old_disabled {ironwood tail actions matrix inputs primitives ws}
    (checked : Acceptance.MixedShielded.oldActionRows ironwood tail actions matrix = true)
    (encoded : encodedRows inputs = matrix)
    (ordered : OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) inputs ws)
    {i : Nat} {effect : Zcash.Pools.Orchard.WireV5.Action.View} (hit : actions[i]? = some effect) :
    ∃ aux, ws[i]? = some aux ∧
      (V6Projection.Body.enableSpends tail.flags = false → aux.oldValue = 0) ∧
      (V6Projection.Body.enableOutputs tail.flags = false → aux.newValue = 0) := by
  have count := Acceptance.MixedShielded.oldActionRows_length checked
  rw [← encoded, encodedRows, List.length_map] at count
  have within := (List.getElem?_eq_some_iff.mp hit).1
  rw [count] at within
  let input := inputs[i]
  have atInput : inputs[i]? = some input := List.getElem?_eq_getElem within
  have atMatrix : matrix[i]? = some (input.instanceValues.map encodeBase) := by
    simp [← encoded, encodedRows, List.getElem?_map, atInput]
  obtain ⟨aux, atAux, relation⟩ := ordered_at ordered atInput
  have row := Acceptance.MixedShielded.oldActionRows_at checked hit atMatrix
  have bits : encodeBase (flagField input.enableSpends) =
      BitVec.ofNat 256 (if V6Projection.Body.enableSpends tail.flags then 1 else 0) ∧
      encodeBase (flagField input.enableOutputs) =
      BitVec.ofNat 256 (if V6Projection.Body.enableOutputs tail.flags then 1 else 0) := by
    cases cross : input.disableCrossAddress
    · simp [PublicInputs.instanceValues,cross,Acceptance.MixedShielded.oldActionRow] at row
    · simp [PublicInputs.instanceValues,cross,Acceptance.MixedShielded.oldActionRow] at row
      exact ⟨row.1.1.1.2.2.2.1, row.1.1.1.2.2.2.2.1⟩
  have disabled {b : Bool} (flag : encodeBase (flagField b) = 0) : b = false := by
    cases b
    · rfl
    · simp [encode_flag] at flag
  refine ⟨aux, atAux, fun h => relation.oldValue_of_disabled (disabled ?_),
    fun h => relation.newValue_of_disabled (disabled ?_)⟩
  · simpa [h] using bits.1
  · simpa [h] using bits.2

end Zcash.Experimental.NU8.Monetary
