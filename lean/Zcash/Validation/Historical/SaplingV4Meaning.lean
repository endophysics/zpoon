module

public import Zcash.Validation.Historical.SaplingV4CheckProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Types Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open SaplingAuthorization (Algorithms Fields Plan Rows spendKey outputKey)

/-- ZIP 216 identifies two extra pre-NU5 representations of zero-u points.
The canonical equivalent is used solely to interpret the point, never in the
challenge. No role requires the nonce to be non-small-order. -/
def Nonce (policy : SignaturePolicy) (red : RedJubjubPrimitives) (raw : Hash32) (r : Point) : Prop :=
  ∃ repr : Hash32, red.decodePoint repr = some r ∧ r.Decodes repr ∧
    (repr = raw ∨ policy = .legacy ∧
      ((raw.value = 2^255 + 1 ∧ repr.value = 1) ∨
        (raw.value = 2^255 + jubjubQ - 1 ∧ repr.value = jubjubQ - 1)))

/-- The selected original signature is exactly R || S. The signature
challenge commits its original R bytes, and the equation is cofactored.
Neither the nonce nor the binding key receives a new admission guard. -/
def SignatureValid (policy : SignaturePolicy) (g : GroupOps) (red : RedJubjubPrimitives)
    (generator key : Point) (message : Digest) (signature : ByteArray) : Prop :=
  signature.size = 64 ∧
    ∃ (r : Point) (rBytes : Hash32) (s : Nat),
      Hash32.ofWireBytes (signature.extract 0 32) = some rBytes ∧
      Nonce policy red rBytes r ∧ r.WellFormed ∧
      s = Zcash.Encoding.Fields.littleEndianValue signature 32 32 ∧ s < jubjubR ∧
      g.scale 8 (g.add (g.add (g.neg (g.scale (Int.ofNat s) generator)) r)
        (g.scale (Int.ofNat (red.challenge rBytes key.representation message).val) key)) = g.identity

def SpendValid (policy : SignaturePolicy) (g : GroupOps) (red : RedJubjubPrimitives)
    (key : Point) (message : Digest) (signature : ByteArray) : Prop :=
  SignatureValid policy g red g.spendBase key message signature

def BindingValid (policy : SignaturePolicy) (g : GroupOps) (red : RedJubjubPrimitives)
    (key : Point) (message : Digest) (signature : ByteArray) : Prop :=
  SignatureValid policy g red g.randomnessBase key message signature

/-- The strict SDK's positive signature meaning is valid on both sides of
NU5. This is intentionally not an equivalence of rejection languages. -/
theorem SignatureValid.of_canonical (policy : SignaturePolicy) {g red generator key message signature}
    (accepted : RedJubjub.Valid g red generator key message signature) :
    SignatureValid policy g red generator key message signature := by
  obtain ⟨len, r, bytes, s, original, decoded, repr, valid, scalar, range, equation⟩ := accepted
  exact ⟨len, r, bytes, s, original, ⟨bytes, decoded, repr, Or.inl rfl⟩, valid, scalar, range, equation⟩

theorem signature_canonical_iff {g red generator key message signature} :
    SignatureValid .canonical g red generator key message signature ↔
      RedJubjub.Valid g red generator key message signature := by
  refine ⟨?_, SignatureValid.of_canonical .canonical⟩
  rintro ⟨len, r, bytes, s, original, ⟨repr, decoded, encoded, hr | legacy⟩, valid, scalar, range, equation⟩
  · rw [hr] at decoded encoded
    exact ⟨len, r, bytes, s, original, decoded, encoded, valid, scalar, range, equation⟩
  · exact SignaturePolicy.noConfusion legacy.1

/-- Relations for the actual SDK queue and final batch validation. The
adapter assumption is separate from application of batch soundness. -/
structure Native where
  queued : Job → SaplingV4Batch → Prop
  validated : Job → SaplingV4Batch → Prop

def AdapterMeaning (native : Native) (source : Occurrence) (receipt : Receipt) : Prop :=
  ∀ observed, receipt.job = source.job → receipt.saplingV4Authorization = some observed → receipt.ok = true →
    native.queued source.job observed ∧ native.validated source.job observed

structure BatchSound (native : Native) (alg : Algorithms) (job : Job) (b : SaplingV4Batch) : Prop where
  spend : native.queued job b → native.validated job b →
    ∀ (index : Nat) (row : SaplingV4SpendCall) (i : SpendInputs) (m : Digest), b.spends[index]? = some row →
      row.inputs = i.instanceValues.map Fin.val → i.rk.WellFormed → row.rk = i.rk.representation → b.sighash = m.val →
      alg.spendProof b.spendKeySha256 i.instanceValues row.proof ∧ alg.spendAuthorization i.rk m row.signature
  output : native.queued job b → native.validated job b →
    ∀ (index : Nat) (row : SaplingOutputCall) (i : OutputInputs), b.outputs[index]? = some row →
      row.inputs = i.instanceValues.map Fin.val → alg.outputProof b.outputKeySha256 i.instanceValues row.proof
  binding : native.queued job b → native.validated job b →
    ∀ (key : Point) (m : Digest), key.WellFormed → b.bindingKey = key.representation → b.sighash = m.val →
      alg.bindingAuthorization key m b.bindingSignature

/-- The two Groth16 setup meanings and the two role-specific signature
meanings are not assertions about witnesses returned by an extractor. -/
structure VerifierMeaning (g : GroupOps) (alg : Algorithms) (p : Primitives) (red : RedJubjubPrimitives)
    (policy : SignaturePolicy) : Prop where
  spend : ∀ (i : SpendInputs) proof, i.Domain → i.Admitted g →
    alg.spendProof spendKey i.instanceValues proof → ∃ w, SpendMeaning g p i w
  output : ∀ (i : OutputInputs) proof, i.Domain → i.Admitted g →
    alg.outputProof outputKey i.instanceValues proof → ∃ w, OutputMeaning g p i w
  authorization : ∀ (key : Point) m sig, key.WellFormed → alg.spendAuthorization key m sig →
    SpendValid policy g red key m sig
  binding : ∀ (key : Point) m sig, key.WellFormed → alg.bindingAuthorization key m sig →
    BindingValid policy g red key m sig

theorem VerifierMeaning.ofCanonical {g alg p red} (strict : SaplingAuthorization.VerifierMeaning g alg p red)
    (policy : SignaturePolicy) : VerifierMeaning g alg p red policy :=
  ⟨strict.spend, strict.output,
    fun key m sig valid signed => SignatureValid.of_canonical policy (strict.authorization key m sig valid signed),
    fun key m sig valid signed => SignatureValid.of_canonical policy (strict.binding key m sig valid signed)⟩

structure Statements (g : GroupOps) (p : Primitives) (red : RedJubjubPrimitives)
    (source : Occurrence) (plan : Plan) : Prop where
  spend : ∀ (index : Nat) (i : SpendInputs), plan.spends[index]? = some i →
    ∃ row : WireV4.Spend.View, source.transaction.spends[index]? = some row ∧ SpendSource g row i ∧
      i.Admitted g ∧ (∃ w, SpendMeaning g p i w) ∧
        SpendValid source.policy g red i.rk plan.message (row.spendAuthSigSpan.extract source.transaction.bytes)
  output : ∀ (index : Nat) (i : OutputInputs), plan.outputs[index]? = some i →
    ∃ row : WireV4.Output.View, source.transaction.saplingOutputs[index]? = some row ∧ OutputSource g row i ∧
      i.Admitted g ∧ ∃ w, OutputMeaning g p i w
  binding : BindingValid source.policy g red plan.bindingKey plan.message source.bindingSignature

private theorem at_row {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys)
    {index : Nat} {y : β} (found : ys[index]? = some y) : ∃ x, xs[index]? = some x ∧ R x y := by
  induction rows generalizing index with
  | nil => simp at found
  | @cons x y' xs ys head tail ih =>
    cases index with
    | zero =>
      have same : y' = y := by simpa using found
      subst y'
      exact ⟨x, rfl, head⟩
    | succ index =>
      obtain ⟨x, h, rel⟩ := ih (by simpa using found)
      exact ⟨x, by simpa using h, rel⟩

private theorem call_inventory {R : α → β → Prop} {xs : List α} {ys : List β} (rows : Rows R xs ys)
    (call : β → α → γ) (inputs : γ → δ) (hint : β → δ)
    (exactInputs : ∀ x y, inputs (call y x) = hint y) :
    (ys.zipWith call xs).length = xs.length ∧ (ys.zipWith call xs).map inputs = ys.map hint := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2, exactInputs]

/-- Every grammar row contributes exactly one call in order. This excludes
truncation independently of whatever counts a provider advertises. -/
theorem SourcePlan.inventory {g hash source plan} (derived : SourcePlan g hash source plan) :
    (batch plan source).spends.length = source.transaction.spends.length ∧
    (batch plan source).outputs.length = source.transaction.saplingOutputs.length ∧
    (batch plan source).spends.map (·.inputs) = plan.spends.map (fun i => i.instanceValues.map Fin.val) ∧
    (batch plan source).outputs.map (·.inputs) = plan.outputs.map (fun i => i.instanceValues.map Fin.val) := by
  have spends := call_inventory derived.spends (spendCall source.transaction.bytes)
    SaplingV4SpendCall.inputs (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl)
  have outputs := call_inventory derived.outputs (outputCall source.transaction.bytes)
    SaplingOutputCall.inputs (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl)
  exact ⟨spends.1, outputs.1, spends.2, outputs.2⟩

/-- The Groth16 input-coefficient vector carries the implicit one in addition
to the explicitly consumed affine words, anchor and packed nullifier. -/
theorem spend_primary_inputs (raw : ByteArray) (i : SpendInputs) (row : WireV4.Spend.View) :
    i.primaryInputs.map Fin.val = 1 :: (spendCall raw i row).inputs :=
  rfl

theorem output_primary_inputs (raw : ByteArray) (i : OutputInputs) (row : WireV4.Output.View) :
    i.primaryInputs.map Fin.val = 1 :: (outputCall raw i row).inputs :=
  rfl

theorem SourcePlan.spendAt {g hash source plan} (derived : SourcePlan g hash source plan)
    {index : Nat} {i : SpendInputs} (found : plan.spends[index]? = some i) :
    ∃ row : WireV4.Spend.View, source.transaction.spends[index]? = some row ∧ SpendSource g row i ∧
      (batch plan source).spends[index]? = some (spendCall source.transaction.bytes i row) := by
  obtain ⟨row, atRow, related⟩ := at_row derived.spends found
  exact ⟨row, atRow, related, by simp [batch, List.getElem?_zipWith, found, atRow]⟩

theorem SourcePlan.outputAt {g hash source plan} (derived : SourcePlan g hash source plan)
    {index : Nat} {i : OutputInputs} (found : plan.outputs[index]? = some i) :
    ∃ row : WireV4.Output.View, source.transaction.saplingOutputs[index]? = some row ∧ OutputSource g row i ∧
      (batch plan source).outputs[index]? = some (outputCall source.transaction.bytes i row) := by
  obtain ⟨row, atRow, related⟩ := at_row derived.outputs found
  exact ⟨row, atRow, related, by simp [batch, List.getElem?_zipWith, found, atRow]⟩

private theorem sum_wellFormed {g : GroupOps} (laws : GroupLaws g)
    {R : α → β → Prop} (cv : β → Point) (valid : ∀ a b, R a b → (cv b).WellFormed)
    {xs : List α} {ys : List β} (rows : Rows R xs ys) : (g.sum (ys.map cv)).WellFormed := by
  induction rows with
  | nil => exact laws.identityWellFormed
  | cons h _ rest => exact laws.addClosed _ _ (valid _ _ h) rest

theorem SourcePlan.binding_wellFormed {g hash source plan}
    (derived : SourcePlan g hash source plan) (laws : GroupLaws g) : plan.bindingKey.WellFormed := by
  rw [derived.binding]
  have spends := sum_wellFormed laws SpendInputs.cv (fun _ _ h => h.cv.valid) derived.spends
  have outputs := sum_wellFormed laws OutputInputs.cv (fun _ _ h => h.cv.valid) derived.outputs
  exact laws.addClosed _ _ (laws.addClosed _ _ spends (laws.negClosed _ outputs))
    (laws.negClosed _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1))

/-- A successful exact observation links the same job, digest, setup and
rows to the two actual native operations, conditional only on the adapter
interpretation (not on individual proof/signature meaning). -/
theorem checked_operations {hash prepared projection r raw native} {source : Occurrence}
    (original : source.Original prepared projection raw)
    (selected : select prepared projection r.job = some source)
    (checked : checkOne hash prepared projection r = .ok ()) (adapter : AdapterMeaning native source r) :
    ∃ plan, SourcePlan Coordinates.group hash source plan ∧
      r.saplingV4Authorization = some (batch plan source) ∧ native.queued source.job (batch plan source) ∧
      native.validated source.job (batch plan source) := by
  obtain ⟨plan, derived, observed, _⟩ := checkOne_plan original selected checked
  obtain ⟨_, _, successful, _⟩ := checkOne_observed checked observed
  exact ⟨plan, derived, observed, adapter _ (select_iff.mp selected).1.symm observed successful⟩

/-- Proofs and signatures follow from separate assumptions about actual
consumption, randomized batch soundness, and their concrete meanings. The
original row's statement, proof bytes and signature role stay indexed. -/
theorem statements_of_batch {g hash source plan native alg p red}
    (derived : SourcePlan g hash source plan)
    (queued : native.queued source.job (batch plan source))
    (validated : native.validated source.job (batch plan source))
    (sound : BatchSound native alg source.job (batch plan source))
    (laws : GroupLaws g) (meaning : VerifierMeaning g alg p red source.policy) :
    Statements g p red source plan := by
  constructor
  · intro index i found
    obtain ⟨row, atRow, related, consumed⟩ := derived.spendAt found
    obtain ⟨proved, signed⟩ := sound.spend queued validated index _ i plan.message consumed rfl related.rk.valid rfl rfl
    have admitted : i.Admitted g := ⟨related.cv.external, related.rk.external⟩
    exact ⟨row, atRow, related, admitted,
      meaning.spend i (row.proofSpan.extract source.transaction.bytes) ⟨related.cv.valid, related.rk.valid⟩ admitted proved,
      meaning.authorization _ _ _ related.rk.valid signed⟩
  · intro index i found
    obtain ⟨row, atRow, related, consumed⟩ := derived.outputAt found
    have proved := sound.output queued validated index _ i consumed rfl
    have admitted : i.Admitted g := ⟨related.cv.external, related.ephemeral.external⟩
    exact ⟨row, atRow, related, admitted, meaning.output i (row.proofSpan.extract source.transaction.bytes)
      ⟨related.cv.valid, related.ephemeral.valid⟩ admitted proved⟩
  · have key := derived.binding_wellFormed laws
    exact meaning.binding _ _ _ key (sound.binding queued validated plan.bindingKey plan.message key rfl rfl)

end Zcash.Validation.Historical.SaplingV4
