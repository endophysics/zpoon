module

public import Zcash.Experimental.NU8.Authorization.Shielded.Types
public import Zcash.Pools.Orchard.Statement.Balance

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (CircuitRevision)
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Transaction.V7.Shielded

/-- The executable representation operations are supplied by the selected
primitive adapter. Their correspondence to decoded points, fields and the
commitment fold is stated independently in `ActionSource`. -/
structure ActionAdapter where
  row : ActionPlan → Nat → Action → List Hash32
  bindingKey : ActionPlan → Hash32

/-- One aggregate call, followed by every local Action signature and the
binding signature. The proof and signatures are read from their original
authorization buffer; signature metadata is not passed to the primitive. -/
def ActionPlan.callsWith (p : ActionPlan) (rows : List (List Hash32)) (key : Hash32) : List Call :=
  { role := .aggregateProof
    args := .proof rows
      (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes) } ::
  (p.actions.zipIdx.map (fun (a, i) =>
    { role := .actionSignature i
      args := .signature a.effect.rk a.auth.message a.auth.signature }) ++
   [{ role := .binding
      args := .signature key p.binding.message p.binding.signature }])

def ActionPlan.calls (p : ActionPlan) (adapter : ActionAdapter) : List Call :=
  p.callsWith (p.actions.zipIdx.map (fun (a, i) => adapter.row p i a)) (adapter.bindingKey p)

/-- A working decoder constructs the entire input vector before any call is
returned. It can report malformed or operational failures in its own error
type; no signature or proof validity is needed for this construction. -/
def ActionPlan.construct {ε : Type} (p : ActionPlan) (group : GroupOps)
    (decode : ActionPlan → Action → Except ε PublicInputs) : Except ε (List Call) :=
  match p.actions.mapM (decode p) with
  | .error e => .error e
  | .ok inputs => .ok (p.callsWith (inputs.map (fun i => i.instanceValues.map encodeBase))
      (group.bindingKey (inputs.map (·.cv)) p.source.owner.balance).representation)

theorem ActionPlan.construct_iff {ε : Type} (p : ActionPlan) (group : GroupOps)
    (decode : ActionPlan → Action → Except ε PublicInputs) (calls : List Call) :
    p.construct group decode = .ok calls ↔
      ∃ inputs, p.actions.mapM (decode p) = .ok inputs ∧
        p.callsWith (inputs.map (fun i => i.instanceValues.map encodeBase))
          (group.bindingKey (inputs.map (·.cv)) p.source.owner.balance).representation = calls := by
  cases h : p.actions.mapM (decode p) with
  | error err => simp [ActionPlan.construct, h]
  | ok inputs => simp [ActionPlan.construct, h]

/-- The aggregate and binding are present even when a flag disables spends
or the public balancing value is zero. -/
theorem ActionPlan.calls_length (p : ActionPlan) (adapter : ActionAdapter) :
    (p.calls adapter).length = p.actions.length + 2 := by
  simp [ActionPlan.calls, ActionPlan.callsWith, Nat.add_comm, Nat.add_left_comm]

/-- Native predicates describe the operation and its actual arguments, not
knowledge of a signing key. RedPallas SpendAuth uses the authorization base;
Binding uses the value-commitment randomness base, even on identical bytes. -/
structure ActionAlgorithms where
  proof : Pool → CircuitRevision → List (List Hash32) → ByteArray → Prop
  spendSignature : Pool → Hash32 → Digest → ByteArray → Prop
  bindingSignature : Pool → Hash32 → Digest → ByteArray → Prop

def ActionAlgorithms.callMeaning (alg : ActionAlgorithms) (pool : Pool) (call : Call) : Prop :=
  match call.role, call.args with
  | .aggregateProof, .proof rows bytes => alg.proof pool .postNu63 rows bytes
  | .actionSignature _, .signature key message bytes => alg.spendSignature pool key message bytes
  | .binding, .signature key message bytes => alg.bindingSignature pool key message bytes
  | _, _ => False

def ActionReceiptMeaning (alg : ActionAlgorithms) (pool : Pool) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, r.accepted = true → alg.callMeaning pool r.call

/-- Only mathematical interpretation of the checked fields, canonical point
decoding, and the native commitment fold. No schedule or verdict premise. -/
structure ActionRepresentation (group : GroupOps) (adapter : ActionAdapter) (p : ActionPlan)
    (inputs : Action → PublicInputs) (anchor : BaseField) (flags : UInt8) : Prop where
  anchorAt : p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes =
    (encodeBase anchor).toWireBytes
  sourceInputs : ∀ a ∈ p.actions,
    (inputs a).anchor = anchor ∧
    Point.Decodes a.effect.cv (inputs a).cv ∧
    decodeBase a.effect.nullifier = some (inputs a).nullifier ∧
    Point.Decodes a.effect.rk (inputs a).rk ∧ (inputs a).rk ≠ .identity ∧
    decodeBase a.effect.cmx = some (inputs a).cmx ∧
    (∃ epk, Point.Decodes a.effect.ephemeralKey epk ∧ epk ≠ .identity) ∧
    (inputs a).enableSpends = Protocol.enableSpends flags ∧
    (inputs a).enableOutputs = Protocol.enableOutputs flags ∧
    (inputs a).disableCrossAddress = some (match p.pool with
      | .orchard => true
      | .ironwood => !Protocol.enableCrossAddress flags)
  row : ∀ pair ∈ p.actions.zipIdx,
    adapter.row p pair.2 pair.1 = (inputs pair.1).instanceValues.map encodeBase
  bindingKey : adapter.bindingKey p =
    (group.bindingKey (p.actions.map (fun a => (inputs a).cv)) p.source.owner.balance).representation

structure ActionSource (group : GroupOps) (adapter : ActionAdapter) (p : ActionPlan)
    (inputs : Action → PublicInputs) (anchor : BaseField) (flags : UInt8) : Prop
    extends ActionRepresentation group adapter p inputs anchor flags where
  owner : p.source.owner.Original p.source.owner.envelope p.pool.typeId
  effects : p.actions.map (·.effect) = p.source.body.effects.actions
  sites : p.actions.map (·.auth.site) = actionSites p.source
  bindingSite : p.binding.site = protocolBinding p.source
  actionCount : p.actions.length = p.source.body.auth.actionSigs.length
  count : 0 < p.actions.length ∧ p.actions.length < 2^16
  flagsAt : p.source.body.effects.flags = some flags
  flagsShape : Protocol.FlagsShape p.pool flags
  proofSize : p.source.body.auth.proof.length = Protocol.proofSize p.actions.length

/-- If the granular decoder returns the represented source inputs, the
independently specified adapter schedule is exactly the constructed schedule. -/
theorem ActionSource.construct_calls {ε : Type} {group adapter p inputs anchor flags}
    (source : ActionSource group adapter p inputs anchor flags)
    (decode : ActionPlan → Action → Except ε PublicInputs)
    (decoded : p.actions.mapM (decode p) = .ok (p.actions.map inputs)) :
    p.construct group decode = .ok (p.calls adapter) := by
  apply (ActionPlan.construct_iff p group decode _).mpr
  refine ⟨p.actions.map inputs, decoded, ?_⟩
  have rows : p.actions.zipIdx.map (fun pair => adapter.row p pair.2 pair.1) =
      p.actions.map (fun a => (inputs a).instanceValues.map encodeBase) := by
    calc
      _ = p.actions.zipIdx.map (fun pair => (inputs pair.1).instanceValues.map encodeBase) := by
        apply List.map_congr_left
        intro pair member
        exact source.row pair member
      _ = _ := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map (fun a => (inputs a).instanceValues.map encodeBase))
            (List.zipIdx_map_fst 0 p.actions)
  simp only [ActionPlan.calls]
  congr 1
  · simpa only [List.map_map, Function.comp_def] using rows.symm
  · simpa only [List.map_map, Function.comp_def] using source.bindingKey.symm

/-- Each row has exactly the post-NU6.3 ten-element circuit interpretation. -/
theorem ActionSource.row_length {group adapter p inputs anchor flags}
    (source : ActionSource group adapter p inputs anchor flags)
    {a : Action} {i : Nat} (selected : p.actions[i]? = some a) :
    (adapter.row p i a).length = 10 := by
  have member : a ∈ p.actions := List.mem_of_getElem? selected
  have indexed : (a, i) ∈ p.actions.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr selected
  have restriction := (source.sourceInputs a member).2.2.2.2.2.2.2.2.2
  rw [source.row (a, i) indexed, List.length_map]
  apply PublicInputs.instanceValues_length (revision := .postNu63)
  cases pool : p.pool <;> simp_all [PublicInputs.CircuitDomain]

/-- Verified raw operations are separate; an aggregate proof is never split
into purported individual proof results. -/
structure ActionRawVerified (alg : ActionAlgorithms) (adapter : ActionAdapter) (p : ActionPlan) : Prop where
  aggregate : alg.proof p.pool .postNu63
    (p.actions.zipIdx.map (fun (a, i) => adapter.row p i a))
    (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes)
  actions : ∀ pair ∈ p.actions.zipIdx,
    alg.spendSignature p.pool pair.1.effect.rk pair.1.auth.message pair.1.auth.signature
  binding : alg.bindingSignature p.pool (adapter.bindingKey p) p.binding.message p.binding.signature

private theorem meaning_of_call {alg : ActionAlgorithms} {pool : Pool} {receipts : List Receipt} {call : Call}
    (meaning : ActionReceiptMeaning alg pool receipts)
    (accepted : ∀ r ∈ receipts, r.accepted = true)
    (member : call ∈ receipts.map (·.call)) : alg.callMeaning pool call := by
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp member
  rw [← eq]
  exact meaning r hr (accepted r hr)

/-- This uses the actual checked, ordered receipt list, not a whole-bundle
verification premise. No verdict is inferred from a missing or surplus call. -/
theorem actionRawVerified_of_receipts {alg adapter p receipts}
    (exactCalls : receipts.map (·.call) = p.calls adapter)
    (accepted : ∀ r ∈ receipts, r.accepted = true)
    (meaning : ActionReceiptMeaning alg p.pool receipts) : ActionRawVerified alg adapter p := by
  constructor
  · have h := meaning_of_call meaning accepted (call :=
      { role := .aggregateProof
        args := .proof (p.actions.zipIdx.map (fun (a, i) => adapter.row p i a))
          (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes) })
      (by rw [exactCalls]; simp [ActionPlan.calls, ActionPlan.callsWith])
    exact h
  · intro pair member
    cases pair with
    | mk a i =>
      have h := meaning_of_call meaning accepted (call :=
        { role := .actionSignature i
          args := .signature a.effect.rk a.auth.message a.auth.signature })
        (by
          rw [exactCalls]
          unfold ActionPlan.calls ActionPlan.callsWith
          apply List.mem_cons_of_mem
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨(a, i), member, rfl⟩)
      exact h
  · have h := meaning_of_call meaning accepted (call :=
      { role := .binding
        args := .signature (adapter.bindingKey p) p.binding.message p.binding.signature })
      (by rw [exactCalls]; simp [ActionPlan.calls, ActionPlan.callsWith])
    exact h

/-- Independent semantic meanings for the selected post-NU6.3 verifier and
signature operations. These are not extraction or soundness assumptions. -/
structure ActionSemanticAlgorithms where
  proof : Pool → CircuitRevision → List PublicInputs → ByteArray → Prop
  spendSignature : Pool → Point → Digest → ByteArray → Prop
  bindingSignature : Pool → Point → Digest → ByteArray → Prop

structure ActionVerifierMeaning (raw : ActionAlgorithms) (sem : ActionSemanticAlgorithms)
    (adapter : ActionAdapter) (p : ActionPlan) (inputs : Action → PublicInputs) : Prop where
  aggregate : raw.proof p.pool .postNu63
      (p.actions.zipIdx.map (fun (a, i) => adapter.row p i a))
      (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes) →
    sem.proof p.pool .postNu63 (p.actions.map inputs)
      (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes)
  action : ∀ a ∈ p.actions, raw.spendSignature p.pool a.effect.rk a.auth.message a.auth.signature →
    sem.spendSignature p.pool (inputs a).rk a.auth.message a.auth.signature
  binding : ∀ key, adapter.bindingKey p = key.representation →
    raw.bindingSignature p.pool (adapter.bindingKey p) p.binding.message p.binding.signature →
    sem.bindingSignature p.pool key p.binding.message p.binding.signature

structure ActionVerified (group : GroupOps) (adapter : ActionAdapter)
    (sem : ActionSemanticAlgorithms) (p : ActionPlan) (inputs : Action → PublicInputs)
    (anchor : BaseField) (flags : UInt8) : Prop where
  source : ActionSource group adapter p inputs anchor flags
  aggregate : sem.proof p.pool .postNu63 (p.actions.map inputs)
    (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes)
  actions : ∀ pair ∈ p.actions.zipIdx,
    sem.spendSignature p.pool (inputs pair.1).rk pair.1.auth.message pair.1.auth.signature
  binding : sem.bindingSignature p.pool (group.bindingKey (p.actions.map (fun a => (inputs a).cv))
    p.source.owner.balance) p.binding.message p.binding.signature

theorem actionVerified_of_receipts {group adapter raw sem p inputs anchor flags receipts}
    (source : ActionSource group adapter p inputs anchor flags)
    (exactCalls : receipts.map (·.call) = p.calls adapter)
    (accepted : ∀ r ∈ receipts, r.accepted = true)
    (receiptMeaning : ActionReceiptMeaning raw p.pool receipts)
    (verifierMeaning : ActionVerifierMeaning raw sem adapter p inputs) :
    ActionVerified group adapter sem p inputs anchor flags := by
  have verified := actionRawVerified_of_receipts exactCalls accepted receiptMeaning
  refine ⟨source, verifierMeaning.aggregate verified.aggregate, ?_, ?_⟩
  · intro pair member
    apply verifierMeaning.action pair.1
    · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
    · exact verified.actions pair member
  · exact verifierMeaning.binding _ source.bindingKey verified.binding

/-- Select the original local ordinal, preserving its own key, message and
raw signature even when other Actions have equal fields. -/
theorem ActionVerified.actionAt {group adapter sem p inputs anchor flags}
    (verified : ActionVerified group adapter sem p inputs anchor flags)
    {i : Nat} {a : Action} (selected : p.actions[i]? = some a) :
    sem.spendSignature p.pool (inputs a).rk a.auth.message a.auth.signature := by
  have member : (a, i) ∈ p.actions.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr selected
  exact verified.actions (a, i) member

/-- Extraction and commitment security are properties of the actual proof and
the binding signature's own message, not consequences of signature validity.
The returned-pair relation prevents assuming global commitment injectivity. -/
structure ActionExtraction (group : GroupOps) (primitives : Primitives)
    (sem : ActionSemanticAlgorithms) (p : ActionPlan) (inputs : Action → PublicInputs)
    (transcript : Type) (t : transcript) where
  protocolBases : primitives.ProtocolBases group
  actionReturned : List AuxiliaryInputs → Prop
  bindingReturned : ZeroOpening group
    (group.bindingKey (p.actions.map (fun a => (inputs a).cv)) p.source.owner.balance) → Prop
  paired : transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop
  actionProof : sem.proof p.pool .postNu63 (p.actions.map inputs)
      (p.source.body.auth.proof.extract p.source.owner.authCursor.bytes) →
    ∃ witnesses, actionReturned witnesses ∧ OrderedActions
      (ActionRelation group primitives .postNu63) (p.actions.map inputs) witnesses
  bindingSignature : sem.bindingSignature p.pool
      (group.bindingKey (p.actions.map (fun a => (inputs a).cv)) p.source.owner.balance)
      p.binding.message p.binding.signature →
    ∃ zero, bindingReturned zero
  associate : ∀ witnesses zero, actionReturned witnesses → bindingReturned zero →
    paired t (group.bindingKey (p.actions.map (fun a => (inputs a).cv)) p.source.owner.balance)
      (Hash32.ofWireBytes32 p.binding.message.val p.binding.message.property)
      (residualOpening witnesses p.source.owner.balance) zero.opening
  commitmentSecurity : TranscriptNoEquivocation group paired t
    (group.bindingKey (p.actions.map (fun a => (inputs a).cv)) p.source.owner.balance)
    (Hash32.ofWireBytes32 p.binding.message.val p.binding.message.property)

/-- Conditional hidden-value balance for this same owner's delta (zero when
its physical entry is absent). This makes no history or installation claim. -/
theorem ActionVerified.hiddenBalance {group adapter sem p inputs anchor flags}
    {primitives : Primitives} {transcript : Type} {t : transcript}
    (verified : ActionVerified group adapter sem p inputs anchor flags)
    (laws : GroupLaws group)
    (signed : SignedBalance p.source.owner.balance)
    (extraction : ActionExtraction group primitives sem p inputs transcript t) :
    ∃ witnesses, OrderedActions (ActionRelation group primitives .postNu63)
      (p.actions.map inputs) witnesses ∧ p.source.owner.balance = totalNet witnesses := by
  obtain ⟨witnesses, actionReturned, ordered⟩ := extraction.actionProof verified.aggregate
  obtain ⟨zero, bindingReturned⟩ := extraction.bindingSignature verified.binding
  have openings : BundleOpenings group (p.actions.map (fun a => (inputs a).cv)) witnesses := by
    simpa [List.map_map, Function.comp_def] using BundleOpenings.of_actionRelations ordered
  have count : (p.actions.map (fun a => (inputs a).cv)).length < 2^16 := by
    simpa using verified.source.count.2
  exact ⟨witnesses, ordered, conditionalBalance laws openings p.source.owner.balance count signed zero
    (extraction.associate witnesses zero actionReturned bindingReturned) extraction.commitmentSecurity⟩

end Zcash.Experimental.NU8.Authorization.Shielded
