module

public import Zcash.Validation.Historical.SaplingGroth16.LocalV4
public import Zcash.Primitives.Groth16.Verifier
import all Zcash.Validation.Historical.SaplingGroth16.Route
import all Zcash.Validation.Historical.SaplingGroth16.Inventory
import all Zcash.Validation.Historical.SaplingGroth16.LocalV4
import all Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Primitives

/-- The order and multiplicity of the original proof spans are retained: a
bad Output proof never stands for an earlier bad Spend proof. -/
def BadProofAt (keys : Keys) (raw : ByteArray) (kind : SaplingCircuitKind)
    (inputs : List kind.Inputs) (spans : List Span) (index : Nat) : Prop :=
  ∃ (before : List kind.Inputs) (prefixSpans : List Span), ∃ bad proof rest restSpans,
    inputs = before ++ bad :: rest ∧ spans = prefixSpans ++ proof :: restSpans ∧
    index = before.length ∧ ProofRows (fun k i bytes => Groth16.SaplingProofEquation (keys.get k) i bytes)
      raw kind before prefixSpans ∧ ¬ Groth16.SaplingProofEquation (keys.get kind) bad (proof.extract raw)

/-- Mathematical failure forces the original verifier's own proof-rejection
branch. Key loading is not folded into the negative source premise. -/
theorem BadProofAt.refuseRows {keys raw kind inputs spans index} (bad : BadProofAt keys raw kind inputs spans index)
    (start : Nat) : ∃ reason, checkRows keys.verify raw kind start inputs spans =
      .error (.proof kind (start + index) reason) := by
  obtain ⟨before, prefixSpans, input, proof, rest, restSpans, rfl, rfl, rfl, earlier, invalid⟩ := bad
  have run (prior : List kind.Inputs) (wire : List Span) (start : Nat)
      (valid : ProofRows (fun k i bytes => Groth16.SaplingProofEquation (keys.get k) i bytes) raw kind prior wire) :
      ∃ reason, checkRows keys.verify raw kind start (prior ++ input :: rest) (wire ++ proof :: restSpans) =
        .error (.proof kind (start + prior.length) reason) := by
    induction valid generalizing start with
    | nil =>
      unfold checkRows
      cases checked : Groth16.checkSaplingProof (keys.get kind) input (proof.extract raw) with
      | ok unit => cases unit; exact (invalid (Groth16.checkSaplingProof_iff.mp checked)).elim
      | error reason =>
        have refused : keys.verify kind input (proof.extract raw) = .error reason := by
          unfold Keys.verify
          split
          · rename_i other h; cases Except.error.inj (h.symm.trans checked); rfl
          · rename_i h; rw [checked] at h; cases h
        exact ⟨reason, by simp [refused, bind, Except.bind, Except.mapError]⟩
    | @cons i p prior spans equation _ ih =>
      obtain ⟨reason, failed⟩ := ih (start + 1)
      have checked := Groth16.checkSaplingProof_iff.mpr equation
      have yes : keys.verify kind i (p.extract raw) = .ok ⟨checked⟩ := by
        unfold Keys.verify
        split
        · rename_i h; rw [checked] at h; cases h
        · rfl
      refine ⟨reason, ?_⟩
      simp only [List.cons_append, checkRows, yes, Except.mapError, bind, Except.bind, failed, List.length_cons]
      rw [show start + 1 + prior.length = start + (prior.length + 1) by omega]
  exact run before prefixSpans start earlier

/-- A modern original Sapling Output proof is reached only after the actual
signature inventory and every earlier Spend proof on the same plan. -/
theorem modern_output_refusal {keys site} {signed : Zcash.Validation.Historical.RedJubjub.Checked site}
    {spends index} (signatures : Zcash.Validation.Historical.RedJubjub.checkOriginal site = .ok signed)
    (spendProofs : checkRows keys.verify site.transaction.bytes .spend 0 signed.plan.spends
      site.component.spendProofs = .ok spends)
    (bad : BadProofAt keys site.transaction.bytes .output signed.plan.outputs site.component.outputProofs index) :
    ∃ reason, checkOriginal keys site = .error (.proof .output index reason) := by
  obtain ⟨reason, failed⟩ := bad.refuseRows 0
  exact ⟨reason, by simp [SaplingGroth16.checkOriginal, checkInventory, signatures, spendProofs, failed, bind,
    Except.bind, Except.mapError]⟩

theorem modern_spend_refusal {keys site} {signed : Zcash.Validation.Historical.RedJubjub.Checked site} {index}
    (signatures : Zcash.Validation.Historical.RedJubjub.checkOriginal site = .ok signed)
    (bad : BadProofAt keys site.transaction.bytes .spend signed.plan.spends site.component.spendProofs index) :
    ∃ reason, checkOriginal keys site = .error (.proof .spend index reason) := by
  obtain ⟨reason, failed⟩ := bad.refuseRows 0
  exact ⟨reason, by simp [SaplingGroth16.checkOriginal, checkInventory, signatures, failed, bind,
    Except.bind, Except.mapError]⟩

/-- An output-only modern bundle still reaches the original binding
signature. All prefix Spend signatures concern the same exact message. -/
theorem modern_binding_refusal {keys site fields spent}
    (built : RedJubjub.build site = .ok fields)
    (earlier : RedJubjub.checkSpends site.transaction.bytes fields.val.message 0
      fields.val.spends site.component.spendAuthSigs = .ok spent)
    (invalid : ¬ RedJubjub.Binding site fields.val) :
    checkOriginal keys site = .error (.signature (.invalid site.job none)) := by
  have refused : Primitives.RedJubjub.verifyPoint RedJubjub.group.randomnessBase fields.val.bindingKey
      fields.val.message.val site.bindingSignature = false :=
    Bool.eq_false_iff.mpr (fun ok => invalid ((Primitives.RedJubjub.tx_iff _ _ _ _).mp ok))
  simp [SaplingGroth16.checkOriginal, checkInventory, RedJubjub.checkOriginal, built, earlier, refused, bind,
    Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]

/-- V4 retains the selected point policy at the ZIP 216 boundary and its ZIP 243
message. A failed binding signature prevents reaching any proof rows. -/
theorem legacy_binding_refusal {keys site fields digest}
    (built : buildV4Fields site = .ok fields)
    (message : SaplingV4.message Blake2b256.hash site = .ok digest)
    (earlier : SaplingAuthorization.Rows (V4SpendSignature site digest) site.transaction.spends fields.val.spends)
    (invalid : ¬ SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto
      fields.val.bindingKey digest site.bindingSignature) :
    checkOriginalV4 keys site = .error (.signature (.invalid site.job none)) := by
  have refused : SaplingV4.verifyPoint site.policy RedJubjub.group.randomnessBase fields.val.bindingKey digest
      site.bindingSignature = false :=
    Bool.eq_false_iff.mpr (fun ok => invalid ((SaplingV4.verifyPoint_iff _ _ _ _ _).mp ok))
  have checkEarlier {rows inputs}
      (source : SaplingAuthorization.Rows (V4SpendSignature site digest) rows inputs) (i : Nat) :
      ∃ result, checkSpendSignatures site digest i rows inputs = .ok result := by
    induction source generalizing i with
    | nil => exact ⟨_, rfl⟩
    | cons h _ ih =>
      obtain ⟨result, tail⟩ := ih (i + 1)
      have good := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr h
      exact ⟨⟨.cons h result.down⟩, by simp only [checkSpendSignatures, good, dite_true, tail,
        bind, Except.bind, pure, Except.pure]⟩
  obtain ⟨_, passed⟩ := checkEarlier earlier 0
  simp only [checkOriginalV4, built, bind, Except.bind, Except.mapError]
  split
  · rename_i h; rw [message] at h; cases h
  · rename_i actual found
    cases Except.ok.inj (found.symm.trans message)
    simp [passed, refused, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]

/-- The selected primitive's exact negative encoding or mathematical
equation. No key, allocation or inventory error belongs to this relation. -/
inductive ProofRefusal (key : Groth16.SelectedKey kind) (input : kind.Inputs) (raw : ByteArray) :
    Groth16.CheckError → Prop where
  | encoding {e} : Groth16.decodeProof raw = .error e → ProofRefusal key input raw (.proof e)
  | equation {proof} : proof.Valid → proof.encode = raw →
      ¬ Groth16.Groth16Equation key.key (Groth16.saplingExplicitInputs kind input) proof →
      ProofRefusal key input raw .equation

theorem ProofRefusal.check {key : Groth16.SelectedKey kind} {input raw e}
    (failure : ProofRefusal key input raw e) : Groth16.checkSaplingProof key input raw = .error e := by
  cases failure with
  | encoding decoded => simp [Groth16.checkSaplingProof, decoded]
  | equation valid encoded invalid =>
    have decoded := Groth16.decodeProof_iff.mpr ⟨valid, encoded⟩
    have failed : Groth16.verify key.key (Groth16.saplingExplicitInputs kind input) _ = false :=
      Bool.eq_false_iff.mpr (fun ok => invalid ((Groth16.verify_iff key.valid valid).mp ok))
    simp [Groth16.checkSaplingProof, decoded, failed]

theorem ProofRefusal.of_error {key : Groth16.SelectedKey kind} {input raw e}
    (failure : Groth16.checkSaplingProof key input raw = .error e) : ProofRefusal key input raw e := by
  cases decoded : Groth16.decodeProof raw with
  | error decode =>
    simp [Groth16.checkSaplingProof, decoded] at failure
    cases failure
    exact .encoding decoded
  | ok proof =>
    have ⟨valid, encoded⟩ := Groth16.decodeProof_iff.mp decoded
    cases outcome : Groth16.verify key.key (Groth16.saplingExplicitInputs kind input) proof with
    | false =>
      simp [Groth16.checkSaplingProof, decoded, outcome] at failure
      cases failure
      exact .equation valid encoded fun equation => by
        have passed := (Groth16.verify_iff key.valid valid).mpr equation
        rw [outcome] at passed
        contradiction
    | true => simp [Groth16.checkSaplingProof, decoded, outcome] at failure

/-- At the original proof ordinal, all prior exact span/input pairs checked
successfully and the selected one has this precise consensus cause. -/
def ProofRefusalAt (keys : Keys) (raw : ByteArray) (kind : SaplingCircuitKind)
    (inputs : List kind.Inputs) (spans : List Span) (index : Nat) (e : Groth16.CheckError) : Prop :=
  ∃ (before : List kind.Inputs) (prefixSpans : List Span), ∃ bad proof rest restSpans,
    inputs = before ++ bad :: rest ∧ spans = prefixSpans ++ proof :: restSpans ∧
    index = before.length ∧ ProofRows (fun k i bytes => Groth16.SaplingProofEquation (keys.get k) i bytes)
      raw kind before prefixSpans ∧ ProofRefusal (keys.get kind) bad (proof.extract raw) e

theorem ProofRefusalAt.consensus {keys raw kind inputs spans index e}
    (source : ProofRefusalAt keys raw kind inputs spans index e) :
    (∃ decode, e = .proof decode) ∨ e = .equation := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rejected⟩ := source
  cases rejected with
  | encoding => exact .inl ⟨_, rfl⟩
  | equation => exact .inr rfl

theorem ProofRefusalAt.run {keys raw kind inputs spans index e}
    (source : ProofRefusalAt keys raw kind inputs spans index e) (start : Nat) :
    checkRows keys.verify raw kind start inputs spans = .error (.proof kind (start + index) e) := by
  obtain ⟨before, prefixSpans, input, proof, rest, restSpans, rfl, rfl, rfl, earlier, invalid⟩ := source
  have refuse : keys.verify kind input (proof.extract raw) = .error e := by
    have checked := invalid.check
    unfold Keys.verify
    split
    · rename_i other h; cases Except.error.inj (h.symm.trans checked); rfl
    · rename_i h; rw [checked] at h; cases h
  have run (prior : List kind.Inputs) (wire : List Span) (start : Nat)
      (valid : ProofRows (fun k i bytes => Groth16.SaplingProofEquation (keys.get k) i bytes) raw kind prior wire) :
      checkRows keys.verify raw kind start (prior ++ input :: rest) (wire ++ proof :: restSpans) =
        .error (.proof kind (start + prior.length) e) := by
    induction valid generalizing start with
    | nil => simp [checkRows, refuse, bind, Except.bind, Except.mapError]
    | @cons i p prior spans equation _ ih =>
      have checked := Groth16.checkSaplingProof_iff.mpr equation
      have yes : keys.verify kind i (p.extract raw) = .ok ⟨checked⟩ := by
        unfold Keys.verify
        split
        · rename_i h; rw [checked] at h; cases h
        · rfl
      simp only [List.cons_append, checkRows, yes, Except.mapError, bind, Except.bind, ih, List.length_cons]
      rw [show start + 1 + prior.length = start + (prior.length + 1) by omega]
  exact run before prefixSpans start earlier

/-- A reported proof rejection recovers precisely the already accepted
prefix and the original failed proof (never a later independently bad row). -/
theorem ProofRefusalAt.of_error {keys raw kind inputs spans index e} (start : Nat)
    (failed : checkRows keys.verify raw kind start inputs spans = .error (.proof kind (start + index) e)) :
    ProofRefusalAt keys raw kind inputs spans index e := by
  have reached (inputs : List kind.Inputs) (spans : List Span) (start target : Nat)
      (failed : checkRows keys.verify raw kind start inputs spans = .error (.proof kind target e)) :
      ∃ i, target = start + i ∧ ProofRefusalAt keys raw kind inputs spans i e := by
    induction inputs generalizing spans start with
    | nil => cases spans <;> cases failed
    | cons input rest ih =>
      cases spans with
      | nil => cases failed
      | cons span tail =>
        cases head : keys.verify kind input (span.extract raw) with
        | error reason =>
          simp only [checkRows, head, bind, Except.bind, Except.mapError, Except.error.injEq, InventoryError.proof.injEq] at failed
          obtain ⟨_,ordinal,same⟩ := failed
          have ordinal := ordinal.symm
          subst reason
          have refusal : Groth16.checkSaplingProof (keys.get kind) input (span.extract raw) = .error e := by
            unfold Keys.verify at head
            split at head
            · rename_i mismatch eq; cases Except.error.inj head; exact eq
            · contradiction
          exact ⟨0, ordinal, [],[],input,span,rest,tail,rfl,rfl,rfl,.nil,.of_error refusal⟩
        | ok verified =>
          simp only [checkRows, head, bind, Except.bind, Except.mapError] at failed
          cases rhs : checkRows keys.verify raw kind (start + 1) rest tail with
          | ok evidence => simp [rhs, pure, Except.pure] at failed
          | error error =>
            simp only [rhs, Except.error.injEq] at failed
            subst error
            obtain ⟨i, ordinal, earlier, prefixes, bad, wire, suffix, trailing, inputs, wires, location, positive, rejected⟩ :=
              ih tail (start + 1) rhs
            exact ⟨i+1, by omega, input::earlier,span::prefixes,bad,wire,suffix,trailing,by simp [inputs],by simp [wires],
              by simp [location], .cons (Groth16.checkSaplingProof_iff.mp verified.down) positive,rejected⟩
  obtain ⟨i, ordinal, original⟩ := reached inputs spans start (start + index) failed
  rwa [show i = index by omega] at original

def BadPair (valid : α → β → Prop) (xs : List α) (ys : List β) (i : Nat) : Prop :=
  ∃ before prior x y after rest, xs = before ++ x :: after ∧ ys = prior ++ y :: rest ∧ i = before.length ∧
    SaplingAuthorization.Rows valid before prior ∧ ¬ valid x y

/-- Failed modern SpendAuth on the selected key, message and original span. -/
def ModernSpendRefusal (site : SaplingAuthorization.Occurrence) (plan : SaplingAuthorization.Plan) (index : Nat) : Prop :=
  BadPair (fun i span => Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid RedJubjub.group RedJubjub.crypto
      i.rk plan.message (span.extract site.transaction.bytes)) plan.spends site.component.spendAuthSigs index

/-- Failed V4 SpendAuth on the selected ZIP 243 message and point policy. -/
def LegacySpendRefusal (site : SaplingV4.Occurrence) (plan : SaplingAuthorization.Plan) (index : Nat) : Prop :=
  BadPair (V4SpendSignature site plan.message) site.transaction.spends plan.spends index

private theorem ModernSpendRefusal.run {site plan index} (bad : ModernSpendRefusal site plan index) (start : Nat) :
    RedJubjub.checkSpends site.transaction.bytes plan.message start plan.spends site.component.spendAuthSigs =
      .error (some (start + index)) := by
  obtain ⟨before, prior, spend, span, after, rest, inputs, spans, rfl, prefixRows, refused⟩ := bad
  rw [inputs, spans]
  have run (a b) (rows : SaplingAuthorization.Rows
      (fun i span => Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid RedJubjub.group RedJubjub.crypto
        i.rk plan.message (span.extract site.transaction.bytes)) a b) (j : Nat) :
      RedJubjub.checkSpends site.transaction.bytes plan.message j (a ++ spend :: after) (b ++ span :: rest) =
        .error (some (j + a.length)) := by
    induction rows generalizing j with
    | nil =>
      have no : ¬ Primitives.RedJubjub.verifyPoint RedJubjub.group.spendBase spend.rk plan.message.val
          (span.extract site.transaction.bytes) = true :=
        fun yes => refused ((Primitives.RedJubjub.tx_iff _ _ _ _).mp yes)
      simp [RedJubjub.checkSpends, no, throw, throwThe, MonadExceptOf.throw]
    | @cons i p prior spans good _ ih =>
      have yes := (Primitives.RedJubjub.tx_iff _ _ _ _).mpr good
      simp only [List.cons_append, RedJubjub.checkSpends, yes, dite_true, bind, Except.bind, ih, List.length_cons]
      rw [show j + 1 + prior.length = j + (prior.length + 1) by omega]
  exact run before prior prefixRows start

private theorem LegacySpendRefusal.run {site plan index} (bad : LegacySpendRefusal site plan index) (start : Nat) :
    checkSpendSignatures site plan.message start site.transaction.spends plan.spends =
      .error (.invalid site.job (some (start + index))) := by
  obtain ⟨before, prior, wire, spend, after, rest, wires, inputs, rfl, prefixRows, refused⟩ := bad
  rw [wires, inputs]
  have run (a b) (rows : SaplingAuthorization.Rows (V4SpendSignature site plan.message) a b) (j : Nat) :
      checkSpendSignatures site plan.message j (a ++ wire :: after) (b ++ spend :: rest) =
        .error (.invalid site.job (some (j + a.length))) := by
    induction rows generalizing j with
    | nil =>
      have no : ¬ SaplingV4.verifyPoint site.policy RedJubjub.group.spendBase spend.rk plan.message
          (wire.spendAuthSigSpan.extract site.transaction.bytes) = true :=
        fun yes => refused ((SaplingV4.verifyPoint_iff _ _ _ _ _).mp yes)
      simp [checkSpendSignatures, no, throw, throwThe, MonadExceptOf.throw]
    | @cons i p prior spans good _ ih =>
      have yes := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr good
      simp only [List.cons_append, checkSpendSignatures, yes, dite_true, bind, Except.bind, ih, List.length_cons]
      rw [show j + 1 + prior.length = j + (prior.length + 1) by omega]
  exact run before prior prefixRows start

/-- Order within one modern authorization inventory: signatures, Spend
proofs, then Output proofs. -/
inductive ModernRefusal (keys : Keys) (site : SaplingAuthorization.Occurrence) :
    InventoryError Groth16.CheckError → Prop where
  | spend {fields index} : RedJubjub.build site = .ok fields →
      ModernSpendRefusal site fields.val index → ModernRefusal keys site (.signature (.invalid site.job (some index)))
  | binding {fields spent} : RedJubjub.build site = .ok fields →
      RedJubjub.checkSpends site.transaction.bytes fields.val.message 0
        fields.val.spends site.component.spendAuthSigs = .ok spent →
      ¬ RedJubjub.Binding site fields.val → ModernRefusal keys site (.signature (.invalid site.job none))
  | spendProof {signed : RedJubjub.Checked site} {index e} :
      RedJubjub.checkOriginal site = .ok signed →
      ProofRefusalAt keys site.transaction.bytes .spend signed.plan.spends site.component.spendProofs index e →
      ModernRefusal keys site (.proof .spend index e)
  | outputProof {signed : RedJubjub.Checked site} {index e spent} :
      RedJubjub.checkOriginal site = .ok signed →
      checkRows keys.verify site.transaction.bytes .spend 0 signed.plan.spends site.component.spendProofs = .ok spent →
      ProofRefusalAt keys site.transaction.bytes .output signed.plan.outputs site.component.outputProofs index e →
      ModernRefusal keys site (.proof .output index e)

theorem ModernRefusal.run {keys site e} (source : ModernRefusal keys site e) :
    checkOriginal keys site = .error e := by
  cases source with
  | spend built bad =>
    simp [checkOriginal, checkInventory, RedJubjub.checkOriginal, built, bad.run 0, Except.mapError, bind, Except.bind]
  | binding built earlier invalid => exact modern_binding_refusal built earlier invalid
  | spendProof signed bad =>
    simp [checkOriginal, checkInventory, signed, bad.run 0, Except.mapError, bind, Except.bind]
  | outputProof signed prior bad =>
    simp [checkOriginal, checkInventory, signed, prior, bad.run 0, Except.mapError, bind, Except.bind]

/-- V4 retains the original per-Spend anchor, ZIP 243 message and selected
point policy, including for a circuit rejection after good signatures. -/
inductive LegacyRefusal (keys : Keys) (site : SaplingV4.Occurrence) :
    InventoryError Groth16.CheckError → Prop where
  | spend {fields digest index} :
      buildV4Fields site = .ok fields → SaplingV4.message Blake2b256.hash site = .ok digest →
      LegacySpendRefusal site ⟨fields.val, digest⟩ index →
      LegacyRefusal keys site (.signature (.invalid site.job (some index)))
  | binding {fields digest} :
      buildV4Fields site = .ok fields → SaplingV4.message Blake2b256.hash site = .ok digest →
      SaplingAuthorization.Rows (V4SpendSignature site digest) site.transaction.spends fields.val.spends →
      ¬ SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto
        fields.val.bindingKey digest site.bindingSignature →
      LegacyRefusal keys site (.signature (.invalid site.job none))
  | spendProof {fields digest index e} :
      buildV4Fields site = .ok fields → SaplingV4.message Blake2b256.hash site = .ok digest →
      SaplingAuthorization.Rows (V4SpendSignature site digest) site.transaction.spends fields.val.spends →
      SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto fields.val.bindingKey digest site.bindingSignature →
      ProofRefusalAt keys site.transaction.bytes .spend fields.val.spends (site.transaction.spends.map (·.proofSpan)) index e →
      LegacyRefusal keys site (.proof .spend index e)
  | outputProof {fields digest index e spent} :
      buildV4Fields site = .ok fields → SaplingV4.message Blake2b256.hash site = .ok digest →
      SaplingAuthorization.Rows (V4SpendSignature site digest) site.transaction.spends fields.val.spends →
      SaplingV4.BindingValid site.policy RedJubjub.group RedJubjub.crypto fields.val.bindingKey digest site.bindingSignature →
      checkRows keys.verify site.transaction.bytes .spend 0 fields.val.spends
        (site.transaction.spends.map (·.proofSpan)) = .ok spent →
      ProofRefusalAt keys site.transaction.bytes .output fields.val.outputs
        (site.transaction.saplingOutputs.map (·.proofSpan)) index e →
      LegacyRefusal keys site (.proof .output index e)

private theorem checkedLegacySpends {site digest rows inputs}
    (source : SaplingAuthorization.Rows (V4SpendSignature site digest) rows inputs) (i : Nat) :
    ∃ result, checkSpendSignatures site digest i rows inputs = .ok result := by
  induction source generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons h _ ih =>
    obtain ⟨result, tail⟩ := ih (i + 1)
    have good := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr h
    exact ⟨⟨.cons h result.down⟩, by simp only [checkSpendSignatures, good, dite_true, tail,
      bind, Except.bind, pure, Except.pure]⟩

theorem LegacyRefusal.run {keys site e} (source : LegacyRefusal keys site e) :
    checkOriginalV4 keys site = .error e := by
  cases source with
  | spend built message bad =>
    simp only [checkOriginalV4, built, bind, Except.bind, Except.mapError]
    split
    · rename_i h; rw [message] at h; cases h
    · rename_i digest found
      cases Except.ok.inj (found.symm.trans message)
      have failed := bad.run 0
      simp [failed, bind, Except.bind, Except.mapError]
  | binding built message earlier invalid => exact legacy_binding_refusal built message earlier invalid
  | spendProof built message earlier binding bad =>
    obtain ⟨_, signed⟩ := checkedLegacySpends earlier 0
    have bindOk := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr binding
    simp only [checkOriginalV4, built, bind, Except.bind, Except.mapError]
    split
    · rename_i h; rw [message] at h; cases h
    · rename_i digest found
      cases Except.ok.inj (found.symm.trans message)
      simp [signed, bindOk, bad.run 0, bind, Except.bind, Except.mapError]
  | outputProof built message earlier binding spent bad =>
    obtain ⟨_, signed⟩ := checkedLegacySpends earlier 0
    have bindOk := (SaplingV4.verifyPoint_iff _ _ _ _ _).mpr binding
    simp only [checkOriginalV4, built, bind, Except.bind, Except.mapError]
    split
    · rename_i h; rw [message] at h; cases h
    · rename_i digest found
      cases Except.ok.inj (found.symm.trans message)
      simp [signed, bindOk, spent, bad.run 0, bind, Except.bind, Except.mapError]

end Zcash.Validation.Historical.SaplingGroth16
