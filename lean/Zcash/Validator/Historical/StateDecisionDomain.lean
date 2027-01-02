import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Runtime.Historical.LocalStateDecisionSource
import Zcash.Transaction.SignatureDigest.V6.Proofs
import Zcash.Validation.Historical.LocalScriptSource

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical WorkerAuthorization LocalState
open Zcash.Pools.Transparent.Script Zcash.Transaction.SignatureDigest
open Zcash.Encoding.Fields (appendLE_size)

private abbrev Verdict := PreparedSourceDiagnostic

attribute [local simp] bind pure Functor.map Except.bind Except.pure Except.map Except.mapError
  throw throwThe MonadExceptOf.throw

/-- The selected signing context is representable; this says nothing about
the signature, public key, digest value, or eventual Script verdict. -/
def ScriptTrialFields (tx : ScriptDigest.TxView) (previous : List Output) (i : Nat)
    (trial : VM.Trial) : Prop :=
  trial.candidate.operand = trial.der.push trial.tag ∧
    match tx with
    | .sprout v => ∃ coin, previous[i]? = some coin ∧ trial.candidate.site.program.size ≤ 10000 ∧
        Sprout.ContextValid v (ScriptDigest.target 0 i trial coin)
    | .zip v branch => ∃ coin, previous[i]? = some coin ∧
        ScriptZip.ContextValid v (ScriptDigest.target branch i trial coin)
    | .v5 v => V5.ContextValid v (ScriptDigest.context previous i trial)
    | .v6 v => V6.ContextValid v (ScriptDigest.context previous i trial)

/-- Availability of signing fields along every width-correct VM path,
including either outcome of each signature check and failed VM leaves. -/
def ScriptSigningGeometry (tx : ScriptDigest.TxView) (previous : List Output) (i : Nat) :
    VM.Plan Unit → Prop
  | .done _ => True
  | .attempt _ next => ScriptSigningGeometry tx previous i next
  | .hash _ a _ next => ∀ bytes, bytes.size = a.width → ScriptSigningGeometry tx previous i (next bytes)
  | .verify trial next => ScriptTrialFields tx previous i trial ∧
      ∀ valid, ScriptSigningGeometry tx previous i (next valid)

structure ScriptDecisionFields (scope : MixedBlockValidation.Prepared) (job : Job) : Prop where
  occurrence : ∃ (view : Zcash.Transaction.Supported.View) (coins : List Output),
    LocalScript.ContextualSite scope job view coins ∧
    let tx := ScriptDigest.TxView.ofView scope.prepared.era view
    let wires := ScriptExecution.spends tx job.txIndex
    wires.length = coins.length ∧ ∀ i w coin, wires[i]? = some w → coins[i]? = some coin →
      ScriptSigningGeometry tx coins i (ScriptExecution.program tx i w coin)

private theorem ScriptTrialFields.message {tx previous i trial} (fields : ScriptTrialFields tx previous i trial) :
    ∃ demand, ScriptDigest.message Blake2b256.hash tx previous i trial = .ok demand := by
  obtain ⟨suffix, contextual⟩ := fields
  cases tx with
  | sprout v =>
    obtain ⟨coin, atCoin, width, valid⟩ := contextual
    obtain ⟨preimage, encoded⟩ := Sprout.preimage_progress valid
    exact ⟨.sha256d preimage, by simp [ScriptDigest.message, ScriptDigest.plan, suffix, atCoin, width, encoded]⟩
  | zip v branch =>
    obtain ⟨coin, atCoin, valid⟩ := contextual
    obtain ⟨digest, _, made⟩ := ScriptZip.digestM_progress Blake2b256.Model.hash ConcreteBlake.exchange
      ConcreteBlake.exchange_truth 0 0 0 _ _ valid
    rw [← ConcreteBlake.hash_model] at made
    exact ⟨.ready digest, by simp [ScriptDigest.message, ScriptDigest.plan, suffix, atCoin, made]⟩
  | v5 v =>
    obtain ⟨node, built⟩ := V5.tree_complete contextual
    exact ⟨.ready (node.eval Blake2b256.hash), by simp [ScriptDigest.message, ScriptDigest.plan, suffix, built]⟩
  | v6 v =>
    obtain ⟨node, built⟩ := V6.tree_complete contextual
    exact ⟨.ready (node.eval Blake2b256.hash), by simp [ScriptDigest.message, ScriptDigest.plan, suffix, built]⟩

private theorem ScriptSigningGeometry.drive {tx previous i plan}
    (fields : ScriptSigningGeometry tx previous i plan) (events signing) :
    ∃ trace, LocalScript.drive tx previous i plan events signing = .ok trace := by
  induction plan generalizing events signing with
  | done result => exact ⟨_, rfl⟩
  | attempt candidate next ih => exact ih fields _ _
  | hash site algorithm raw next ih =>
    let out := ScriptLocal.primitives.hash algorithm raw
    exact ih out.val (fields out.val out.property) _ _
  | verify trial next ih =>
    obtain ⟨demand, made⟩ := fields.1.message
    obtain ⟨trace, ran⟩ := ih _ (fields.2 _) _ _
    exact ⟨trace, by simpa only [LocalScript.drive, made] using ran⟩

private theorem scriptInputs_diagnostic {tx job wires coins i rows count error}
    (lengths : List.length wires = List.length coins)
    (geometry : ∀ n w coin, wires[n]? = some w → coins[n]? = some coin →
      ScriptSigningGeometry tx job.previousOutputs (i + n) (ScriptExecution.program tx (i + n) w coin))
    (ran : LocalScript.inputs tx job i wires coins rows count = .error error) :
    Verdict (produceFailure (.scripts job error)) := by
  induction wires generalizing coins i rows count with
  | nil => cases coins <;> simp [LocalScript.inputs] at lengths ran
  | cons w ws ih =>
    cases coins with
    | nil => simp at lengths
    | cons coin cs =>
      obtain ⟨⟨events, signing, result⟩, driven⟩ :=
        (show ScriptSigningGeometry tx job.previousOutputs i (ScriptExecution.program tx i w coin) from
          by simpa using geometry 0 w coin rfl rfl).drive [] []
      change LocalScript.drive tx job.previousOutputs i
        (VM.execute (ScriptExecution.context tx i w) (w.scriptSig.extract tx.bytes) coin.scriptPubKey) [] [] =
        .ok (events, signing, result) at driven
      cases result with
      | error failure =>
        simp only [LocalScript.inputs, driven, Except.error.injEq] at ran
        subst error
        exact .script
      | ok result =>
        cases result
        exact ih (i := i + 1) (by simpa using lengths) (fun n wire c atWire atCoin => by
          have same : i + (n + 1) = i + 1 + n := by omega
          simpa only [same] using geometry (n + 1) wire c atWire atCoin)
          (by simpa only [LocalScript.inputs, driven] using ran)

private theorem script_diagnostic {parent input scope job error}
    (prep : LocalSource.Preparation parent input scope) (fields : ScriptDecisionFields scope job)
    (ran : LocalScript.produce scope job = .error error) :
    Verdict (produceFailure (.scripts job error)) := by
  obtain ⟨view, coins, context, lengths, geometry⟩ := fields.occurrence
  let tx := ScriptDigest.TxView.ofView scope.prepared.era view
  have site := context.site (context.wire_of_prepared prep.original)
  have reform : ScriptExecution.selected scope.commitments.projection scope.prepared job = some tx := site.selected
  have admit : ScriptExecution.admitted scope.prepared tx = true := site.admitted
  have previous : job.previousOutputs = coins := site.previous
  cases runInputs : LocalScript.inputs tx job 0 (ScriptExecution.spends tx job.txIndex) coins [] 0 with
  | ok pair =>
    cases pair
    simp only [LocalScript.produce, reform, admit, site.coinsAt, not_not_intro site.original,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, runInputs, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at ran
  | error e =>
    have same : e = error := by
      simpa only [LocalScript.produce, reform, admit, site.coinsAt, not_not_intro site.original,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, runInputs, bind, Except.bind, Except.error.injEq] using ran
    subst error
    exact scriptInputs_diagnostic lengths (fun n w c ws cs => by
      simpa only [previous, Nat.zero_add] using geometry n w c ws cs) runInputs

namespace SaplingRecoveryDecision

open Zcash.Pools.Sapling.Recovery Zcash.Pools.Sapling.Recovery.Local

attribute [local simp] Operation.Valid Operation.width wire le appendLE_size part ByteArray.size_extract

/-- Only the widths of answers produced by the selected primitive
deployment, not the existence of an answer to any request. -/
def AnswerWidths : Prop :=
  ∀ op : Operation, op.Valid → ∀ bytes, answer op = some bytes → bytes.size = op.width

private def Geometry : Plan α → Prop
  | .done _ => True
  | .failed stage => stage ≠ .transcript ∧ stage ≠ .outputWidth
  | .request op next => op.Valid ∧ ∀ bytes, bytes.size = op.width → Geometry (next bytes)

private theorem Geometry.done (value : α) : Geometry (pure value : Plan α) := trivial

private theorem Geometry.guardBind {b : Bool} {e : Zcash.Pools.Sapling.Recovery.Error}
    {f : Unit → Plan α} (tr : e ≠ .transcript) (out : e ≠ .outputWidth) (tail : Geometry (f ())) :
    Geometry ((Plan.require b e).bind f) := by
  cases b
  · exact ⟨tr, out⟩
  · exact tail

private theorem Geometry.requestBind {op : Operation} {f : ByteArray → Plan α}
    (valid : op.Valid) (tail : ∀ bytes, bytes.size = op.width → Geometry (f bytes)) :
    Geometry ((Plan.ask op).bind f) := ⟨valid, tail⟩

private theorem planBind (p : Plan α) (next : α → Plan β) : (p >>= next) = Plan.bind p next := rfl

private theorem widthStep (next : Unit → Plan α) :
    (Plan.require true .outputWidth).bind next = next () := rfl

section
attribute [local irreducible] Geometry Plan.bind Plan.require Plan.ask

private theorem Geometry.withPlaintext {i : Zcash.Pools.Sapling.Recovery.Input}
    (enc : i.encCiphertext.size = 580) (out : i.outCiphertext.size = 80)
    {f : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Plan Note}
    (tail : ∀ cmu epk pkd esk plaintext, cmu.size = 32 → epk.size = 32 → pkd.size = 32 →
      esk.size = 32 → plaintext.size = 564 → Geometry (f cmu epk pkd esk plaintext)) :
    Geometry (Plan.withPlaintext i f) := by
  simp only [Plan.withPlaintext, planBind, enc, out, beq_self_eq_true, Bool.and_self]
  rw [widthStep]
  refine Geometry.requestBind (by simp) fun ock hOck => ?_
  refine Geometry.requestBind (by simp [hOck, out]) fun outgoing hOutgoing => ?_
  refine Geometry.guardBind (e := .outgoingScalar) (by decide) (by decide) ?_
  refine Geometry.requestBind (by simp [hOutgoing]) fun canonical _ => ?_
  refine Geometry.guardBind (e := .outgoingPoint) (by decide) (by decide) ?_
  refine Geometry.requestBind (by simp [hOutgoing]) fun shared hShared => ?_
  refine Geometry.requestBind (by simp [hShared]) fun kdf hKdf => ?_
  refine Geometry.requestBind (by simp [hKdf, enc]) fun plaintext hPlaintext => ?_
  exact tail _ _ _ _ _ (by simp) (by simp) (by simp [hOutgoing]) (by simp [hOutgoing]) hPlaintext

private theorem programGeometry {v : Version} {i : Zcash.Pools.Sapling.Recovery.Input}
    (enc : i.encCiphertext.size = 580) (out : i.outCiphertext.size = 80) :
    Geometry (program v i) := by
  cases v with
  | v1 =>
    simp only [program, planV1, planBind]
    refine Geometry.withPlaintext enc out fun cmu epk pkd esk plaintext c e p s t => ?_
    refine Geometry.guardBind (e := .plaintextVersion) (by decide) (by decide) ?_
    refine Geometry.guardBind (e := .plaintextScalar) (by decide) (by decide) ?_
    refine Geometry.requestBind (by simp [t]) fun gd hGd => ?_
    refine Geometry.requestBind (by simp [t, hGd, p]) fun commitment _ => ?_
    refine Geometry.guardBind (e := .commitmentMismatch) (by decide) (by decide) ?_
    refine Geometry.requestBind (by simp [s, hGd]) fun derived _ => ?_
    exact Geometry.guardBind (e := .ephemeralKeyMismatch) (by decide) (by decide) (Geometry.done _)
  | v2 =>
    simp only [program, plan, planBind]
    refine Geometry.withPlaintext enc out fun cmu epk pkd esk plaintext c e p s t => ?_
    refine Geometry.guardBind (e := .plaintextVersion) (by decide) (by decide) ?_
    refine Geometry.requestBind (by simp [t]) fun expandedEsk _ => ?_
    refine Geometry.guardBind (e := .eskMismatch) (by decide) (by decide) ?_
    refine Geometry.requestBind (by simp [t]) fun expandedRcm _ => ?_
    refine Geometry.requestBind (by simp [t]) fun gd hGd => ?_
    refine Geometry.requestBind (by simp [t, hGd, p]) fun commitment _ => ?_
    refine Geometry.guardBind (e := .commitmentMismatch) (by decide) (by decide) ?_
    refine Geometry.requestBind (by simp [s, hGd]) fun derived _ => ?_
    exact Geometry.guardBind (e := .ephemeralKeyMismatch) (by decide) (by decide) (Geometry.done _)

end

private theorem executeDiagnostic (widths : AnswerWidths) {p : Plan Note}
    (geometry : Geometry p) {rev stop} (ran : execute p rev = .error stop) :
    stop.contractFailure = false := by
  induction p generalizing rev with
  | done => cases ran
  | failed stage =>
    cases ran
    have facts : stage ≠ .transcript ∧ stage ≠ .outputWidth := geometry
    cases stage <;> first | rfl | exact (facts.1 rfl).elim | exact (facts.2 rfl).elim
  | request op next ih =>
    have facts : op.Valid ∧ ∀ bytes, bytes.size = op.width → Geometry (next bytes) := geometry
    cases returned : answer op with
    | none =>
      simp only [execute, facts.1, not_true_eq_false, ↓reduceIte, returned, Except.error.injEq] at ran
      subst stop
      cases op <;> rfl
    | some bytes =>
      have width := widths op facts.1 bytes returned
      exact ih bytes (facts.2 bytes width) (by simpa only [execute, facts.1, not_true_eq_false,
        ↓reduceIte, returned, width] using ran)

/-- The selected original output intervals and fixed ciphertext widths. -/
def Fields (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ source : LocalSaplingRecovery.Occurrence,
    LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job source ∧
      ∀ o ∈ source.transaction.outputs, LocalSaplingRecovery.InTransaction source o ∧
        let input := o.input source.transaction.original.cursor.bytes
        input.encCiphertext.size = 580 ∧ input.outCiphertext.size = 80

private theorem rowsDiagnostic {source outputs index error job} (widths : AnswerWidths)
    (fields : ∀ o ∈ outputs, LocalSaplingRecovery.InTransaction source o ∧
      let input := o.input source.transaction.original.cursor.bytes
      input.encCiphertext.size = 580 ∧ input.outCiphertext.size = 80)
    (ran : LocalSaplingRecovery.runRows source index outputs = .error error) :
    Verdict (produceFailure (.sapling job error)) := by
  induction outputs generalizing index with
  | nil => cases ran
  | cons o rest ih =>
    obtain ⟨within, enc, out⟩ := fields o List.mem_cons_self
    cases read : recover source.version (o.input source.transaction.original.cursor.bytes) with
    | error stop =>
      simp [LocalSaplingRecovery.runRows, within, read] at ran
      subst error
      exact .recovery (executeDiagnostic widths (programGeometry enc out) read)
    | ok row =>
      cases row
      cases tail : LocalSaplingRecovery.runRows source (index + 1) rest with
      | ok made => simp [LocalSaplingRecovery.runRows, within, read, tail] at ran
      | error e =>
        simp [LocalSaplingRecovery.runRows, within, read, tail] at ran
        subst error
        exact ih (fun o hit => fields o (List.mem_cons_of_mem _ hit)) tail

private theorem selected_of_source {projection prepared job source}
    (sourceAt : LocalSaplingRecovery.SelectedSource projection prepared job source) :
    LocalSaplingRecovery.select projection prepared job = .ok ⟨source, sourceAt⟩ := by
  open LocalSaplingRecovery in
  obtain ⟨view, version, branch⟩ := source
  obtain ⟨original, tx, projected, bound⟩ := sourceAt
  have versionAt : (if prepared.effective.sapling.plaintextVersion = 2 then Version.v2
      else .v1) = version := by
    have same := bound.2.2.2.2.2.2.2.2.1
    cases version <;> simp [same, Version.tag]
  have branchAt : branch = Zcash.Upgrades.Historical.branchId prepared.era := bound.2.2.2.2.2.2.2.2.2.1
  have parsed : LocalSaplingRecovery.TransactionView.select view.original = some view := by
    cases view with
    | v4 => rfl
    | modern view => cases view <;> rfl
  subst branch
  change projection.view.transactions.head? = some view.original at original
  unfold LocalSaplingRecovery.select
  split
  · rename_i selected tx' head boundAt
    cases Option.some.inj (head.symm.trans original)
    cases Option.some.inj (boundAt.symm.trans projected)
    split
    · rename_i absent; rw [parsed] at absent; cases absent
    · rename_i picked hit
      cases Option.some.inj (hit.symm.trans parsed)
      simp only [versionAt, dite_eq_left bound]
  · rename_i exclude
    exact (exclude _ _ original projected).elim

theorem diagnostic {scope job error} (widths : AnswerWidths) (fields : Fields scope job)
    (ran : LocalSaplingRecovery.produce scope.commitments.projection scope.prepared job = .error error) :
    Verdict (produceFailure (.sapling job error)) := by
  obtain ⟨source, sourceAt, slots⟩ := fields
  have selected := selected_of_source sourceAt
  cases rows : LocalSaplingRecovery.runRows source 0 source.transaction.outputs with
  | ok r => simp [LocalSaplingRecovery.produce, selected, rows] at ran
  | error e =>
    have same : e = error := by simpa [LocalSaplingRecovery.produce, selected, rows] using ran
    subst error
    exact rowsDiagnostic widths slots rows

end SaplingRecoveryDecision

namespace ActionRecoveryDecision

open Zcash.Pools.Orchard.Recovery
open Zcash.Pools.Orchard.WireV5

attribute [local simp] V2.Request.Valid V2.Request.width Operation.Valid Operation.width wire le
  appendLE_size part ByteArray.size_extract

/-- A successful primitive response, if any, has the fixed output
representation of the corresponding deployment. -/
structure AnswerWidths : Prop where
  v2 : ∀ req : V2.Request, req.Valid → ∀ bytes, req.answer = some bytes → bytes.size = req.width
  v3 : ∀ op : Operation, op.Valid → ∀ bytes, LocalExec.answer op = some bytes → bytes.size = op.width

private def GeometryV2 : V2.Plan α → Prop
  | .done _ => True
  | .failed stage => stage ≠ .transcript ∧ stage ≠ .actionWidth
  | .request req next => req.Valid ∧ ∀ bytes, bytes.size = req.width → GeometryV2 (next bytes)

private def GeometryV3 : Plan α → Prop
  | .done _ => True
  | .failed stage => stage ≠ .transcript ∧ stage ≠ .actionWidth
  | .request op next => op.Valid ∧ ∀ bytes, bytes.size = op.width → GeometryV3 (next bytes)

private theorem GeometryV2.done (value : α) : GeometryV2 (pure value : V2.Plan α) := trivial

private theorem GeometryV2.guardBind {b : Bool} {e : Zcash.Pools.Orchard.Recovery.Error}
    {f : Unit → V2.Plan α} (tr : e ≠ .transcript) (out : e ≠ .actionWidth) (tail : GeometryV2 (f ())) :
    GeometryV2 ((V2.Plan.require b e).bind f) := by
  cases b
  · exact ⟨tr, out⟩
  · exact tail

private theorem GeometryV2.requestBind {op : V2.Request} {f : ByteArray → V2.Plan α}
    (valid : op.Valid) (tail : ∀ bytes, bytes.size = op.width → GeometryV2 (f bytes)) :
    GeometryV2 ((V2.Plan.request op V2.Plan.done).bind f) := ⟨valid, tail⟩

private theorem GeometryV3.done (value : α) : GeometryV3 (pure value : Plan α) := trivial

private theorem GeometryV3.guardBind {b : Bool} {e : Zcash.Pools.Orchard.Recovery.Error}
    {f : Unit → Plan α} (tr : e ≠ .transcript) (out : e ≠ .actionWidth) (tail : GeometryV3 (f ())) :
    GeometryV3 ((Plan.require b e).bind f) := by
  cases b
  · exact ⟨tr, out⟩
  · exact tail

private theorem GeometryV3.requestBind {op : Operation} {f : ByteArray → Plan α}
    (valid : op.Valid) (tail : ∀ bytes, bytes.size = op.width → GeometryV3 (f bytes)) :
    GeometryV3 ((Plan.ask op).bind f) := ⟨valid, tail⟩

private theorem planBindV2 (p : V2.Plan α) (next : α → V2.Plan β) :
    (p >>= next) = V2.Plan.bind p next := rfl

private theorem planBindV3 (p : Plan α) (next : α → Plan β) : (p >>= next) = Plan.bind p next := rfl

private theorem widthStepV2 (next : Unit → V2.Plan α) :
    (V2.Plan.require true .actionWidth).bind next = next () := rfl

private theorem widthStepV3 (next : Unit → Plan α) :
    (Plan.require true .actionWidth).bind next = next () := rfl

section
attribute [local irreducible] GeometryV2 GeometryV3 V2.Plan.bind Plan.bind V2.Plan.require Plan.require Plan.ask

private theorem programGeometryV2 {i : Zcash.Pools.Orchard.Recovery.Input}
    (enc : i.encCiphertext.size = 580) (out : i.outCiphertext.size = 80) :
    GeometryV2 (V2.plan i) := by
  simp only [V2.plan, planBindV2, V2.Plan.ask, enc, out, beq_self_eq_true, Bool.and_self]
  rw [widthStepV2]
  refine GeometryV2.guardBind (e := .exceptional) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp) fun ock hOck => ?_
  refine GeometryV2.requestBind (by simp [hOck, out]) fun outgoing hOutgoing => ?_
  refine GeometryV2.guardBind (e := .outgoingScalar) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hOutgoing]) fun affine _ => ?_
  refine GeometryV2.guardBind (e := .outgoingPoint) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hOutgoing]) fun shared hShared => ?_
  refine GeometryV2.guardBind (e := .outgoingPoint) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hShared]) fun kdf hKdf => ?_
  refine GeometryV2.requestBind (by simp [hKdf, enc]) fun plaintext hPlaintext => ?_
  refine GeometryV2.guardBind (e := .plaintextVersion) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hPlaintext]) fun expandedEsk _ => ?_
  refine GeometryV2.guardBind (e := .eskMismatch) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hPlaintext]) fun gd hGd => ?_
  refine GeometryV2.guardBind (e := .exceptional) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hPlaintext]) fun expandedPsi _ => ?_
  refine GeometryV2.requestBind (by simp [hPlaintext]) fun expandedRcm _ => ?_
  refine GeometryV2.requestBind (by simp [hGd, hOutgoing, hPlaintext]) fun commitment _ => ?_
  refine GeometryV2.guardBind (e := .commitmentMismatch) (by decide) (by decide) ?_
  refine GeometryV2.requestBind (by simp [hOutgoing, hGd]) fun derived _ => ?_
  exact GeometryV2.guardBind (e := .ephemeralKeyMismatch) (by decide) (by decide) (GeometryV2.done _)

private theorem programGeometryV3 {i : Zcash.Pools.Orchard.Recovery.Input}
    (enc : i.encCiphertext.size = 580) (out : i.outCiphertext.size = 80) :
    GeometryV3 (plan i) := by
  simp only [plan, planBindV3, enc, out, beq_self_eq_true, Bool.and_self]
  rw [widthStepV3]
  refine GeometryV3.requestBind (by simp) fun ock hOck => ?_
  refine GeometryV3.requestBind (by simp [hOck, out]) fun outgoing hOutgoing => ?_
  refine GeometryV3.guardBind (e := .outgoingScalar) (by decide) (by decide) ?_
  refine GeometryV3.requestBind (by simp [hOutgoing]) fun affine _ => ?_
  refine GeometryV3.guardBind (e := .outgoingPoint) (by decide) (by decide) ?_
  refine GeometryV3.requestBind (by simp [hOutgoing]) fun shared hShared => ?_
  refine GeometryV3.requestBind (by simp [hShared]) fun kdf hKdf => ?_
  refine GeometryV3.requestBind (by simp [hKdf, enc]) fun plaintext hPlaintext => ?_
  refine GeometryV3.guardBind (e := .plaintextVersion) (by decide) (by decide) ?_
  refine GeometryV3.requestBind (by simp [hPlaintext]) fun expandedEsk _ => ?_
  refine GeometryV3.guardBind (e := .eskMismatch) (by decide) (by decide) ?_
  refine GeometryV3.requestBind (by simp [hPlaintext]) fun gd hGd => ?_
  refine GeometryV3.requestBind (by simp [hPlaintext]) fun expandedPsi _ => ?_
  refine GeometryV3.requestBind (by simp [hPlaintext, hGd, hOutgoing]) fun expandedRcm _ => ?_
  refine GeometryV3.requestBind (by simp [hGd, hOutgoing, hPlaintext]) fun commitment _ => ?_
  refine GeometryV3.guardBind (e := .commitmentMismatch) (by decide) (by decide) ?_
  refine GeometryV3.requestBind (by simp [hOutgoing, hGd]) fun derived _ => ?_
  exact GeometryV3.guardBind (e := .ephemeralKeyMismatch) (by decide) (by decide) (GeometryV3.done _)

end

private theorem executeDiagnosticV2 (widths : AnswerWidths) {p : V2.Plan Note}
    (geometry : GeometryV2 p) {rev stop} (ran : V2.execute p rev = .error stop) :
    stop.stage ≠ .transcript ∧ stop.stage ≠ .actionWidth := by
  induction p generalizing rev with
  | done => cases ran
  | failed stage => cases ran; exact geometry
  | request op next ih =>
    have facts : op.Valid ∧ ∀ bytes, bytes.size = op.width → GeometryV2 (next bytes) := geometry
    cases returned : op.answer with
    | none =>
      simp only [V2.execute, decide_eq_true facts.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        returned, Except.error.injEq] at ran
      subst stop
      cases op with
      | rcm => simp [V2.Request.failure]
      | common op => cases op <;> simp [V2.Request.failure, Plan.failure]
    | some bytes =>
      have width := widths.v2 op facts.1 bytes returned
      exact ih bytes (facts.2 bytes width) (by
        simpa only [V2.execute, decide_eq_true facts.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          returned, width] using ran)

private theorem executeDiagnosticV3 (widths : AnswerWidths) {p : Plan Note}
    (geometry : GeometryV3 p) {rev stop} (ran : LocalExec.execute p rev = .error stop) :
    stop.stage ≠ .transcript ∧ stop.stage ≠ .actionWidth := by
  induction p generalizing rev with
  | done => cases ran
  | failed stage => cases ran; exact geometry
  | request op next ih =>
    have facts : op.Valid ∧ ∀ bytes, bytes.size = op.width → GeometryV3 (next bytes) := geometry
    cases returned : LocalExec.answer op with
    | none =>
      simp only [LocalExec.execute, decide_eq_true facts.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        returned, Except.error.injEq] at ran
      subst stop
      cases op <;> simp [Plan.failure]
    | some bytes =>
      have width := widths.v3 op facts.1 bytes returned
      exact ih bytes (facts.2 bytes width) (by
        simpa only [LocalExec.execute, decide_eq_true facts.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          returned, width] using ran)

private theorem orchardRowsDiagnostic {view actions index error job} (widths : AnswerWidths)
    (fields : ∀ a ∈ actions, LocalOrchardRecovery.InCoinbase view a ∧
      let input := Action.View.materialize view.bytes a
      input.encCiphertext.size = 580 ∧ input.outCiphertext.size = 80)
    (ran : LocalOrchardRecovery.runRows view index actions = .error error) :
    Verdict (produceFailure (.orchard job error)) := by
  induction actions generalizing index with
  | nil => cases ran
  | cons a rest ih =>
    obtain ⟨within, enc, out⟩ := fields a List.mem_cons_self
    cases read : V2.recover (a.materialize view.bytes) with
    | error stop =>
      simp [LocalOrchardRecovery.runRows, within, read] at ran
      subst error
      obtain ⟨transcript, width⟩ := executeDiagnosticV2 widths (programGeometryV2 enc out) read
      exact .recovery (by simp [RecoveryFailure.contractFailure, transcript, width])
    | ok row =>
      cases row
      cases tail : LocalOrchardRecovery.runRows view (index + 1) rest with
      | ok made => simp [LocalOrchardRecovery.runRows, within, read, tail] at ran
      | error e =>
        simp [LocalOrchardRecovery.runRows, within, read, tail] at ran
        subst error
        exact ih (fun a hit => fields a (List.mem_cons_of_mem _ hit)) tail

private theorem ironwoodRowsDiagnostic {view actions index error job} (widths : AnswerWidths)
    (fields : ∀ a ∈ actions, LocalIronwoodRecovery.InCoinbase view a ∧
      let input := Action.View.materialize view.bytes a
      input.encCiphertext.size = 580 ∧ input.outCiphertext.size = 80)
    (ran : LocalIronwoodRecovery.runRows view index actions = .error error) :
    Verdict (produceFailure (.ironwood job error)) := by
  induction actions generalizing index with
  | nil => cases ran
  | cons a rest ih =>
    obtain ⟨within, enc, out⟩ := fields a List.mem_cons_self
    cases read : LocalExec.recover (a.materialize view.bytes) with
    | error stop =>
      simp [LocalIronwoodRecovery.runRows, within, read] at ran
      subst error
      obtain ⟨transcript, width⟩ := executeDiagnosticV3 widths (programGeometryV3 enc out) read
      exact .recovery (by simp [RecoveryFailure.contractFailure, transcript, width])
    | ok row =>
      cases row
      cases tail : LocalIronwoodRecovery.runRows view (index + 1) rest with
      | ok made => simp [LocalIronwoodRecovery.runRows, within, read, tail] at ran
      | error e =>
        simp [LocalIronwoodRecovery.runRows, within, read, tail] at ran
        subst error
        exact ih (fun a hit => fields a (List.mem_cons_of_mem _ hit)) tail

def OrchardFields (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view : Zcash.Transaction.V5.View, LocalOrchardRecovery.selected scope.commitments.projection = some view ∧
    LocalOrchardRecovery.Bound scope job view ∧
    ∀ a ∈ view.orchard.actions, LocalOrchardRecovery.InCoinbase view a ∧
      let input := Action.View.materialize view.bytes a
      input.encCiphertext.size = 580 ∧ input.outCiphertext.size = 80

def IronwoodFields (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view : Zcash.Transaction.V6.View, IronwoodRecovery.selected scope.commitments.projection = some view ∧
    LocalIronwoodRecovery.Bound scope job view ∧
    ∀ a ∈ view.ironwood.actions, LocalIronwoodRecovery.InCoinbase view a ∧
      let input := Action.View.materialize view.bytes a
      input.encCiphertext.size = 580 ∧ input.outCiphertext.size = 80

theorem orchard {scope job error} (widths : AnswerWidths) (fields : OrchardFields scope job)
    (ran : LocalOrchardRecovery.produce scope job = .error error) :
    Verdict (produceFailure (.orchard job error)) := by
  obtain ⟨view, selected, bound, outputs⟩ := fields
  cases rows : LocalOrchardRecovery.runRows view 0 view.orchard.actions with
  | ok r => simp [LocalOrchardRecovery.produce, selected, bound, rows] at ran
  | error e =>
    have same : e = error := by simpa [LocalOrchardRecovery.produce, selected, bound, rows] using ran
    subst error
    exact orchardRowsDiagnostic widths outputs rows

theorem ironwood {scope job error} (widths : AnswerWidths) (fields : IronwoodFields scope job)
    (ran : LocalIronwoodRecovery.produce scope job = .error error) :
    Verdict (produceFailure (.ironwood job error)) := by
  obtain ⟨view, selected, bound, outputs⟩ := fields
  cases rows : LocalIronwoodRecovery.runRows view 0 view.ironwood.actions with
  | ok r => simp [LocalIronwoodRecovery.produce, selected, bound, rows] at ran
  | error e =>
    have same : e = error := by simpa [LocalIronwoodRecovery.produce, selected, bound, rows] using ran
    subst error
    exact ironwoodRowsDiagnostic widths outputs rows

end ActionRecoveryDecision

/-- The deployment provides a supported Equihash configuration and the
original fixed prefix. The solution, target and Merkle claim are unchecked. -/
structure HeaderDecisionGeometry (scope : MixedBlockValidation.Prepared) : Prop where
  profile : ∃ p, ConcreteEquihash.selected scope.prepared.before.profile = some p
  fixedPrefix : (Zcash.Header.Equihash.fixedBytes scope.commitments.projection.view.header).size = 140

private theorem HeaderDecisionGeometry.checkView {scope} (geometry : HeaderDecisionGeometry scope) :
    (∃ p, ConcreteEquihash.checkView scope.prepared.before.profile scope.commitments.projection.view.header = .ok p) ∨
    ConcreteEquihash.checkView scope.prepared.before.profile scope.commitments.projection.view.header =
      .error .invalidSolution := by
  obtain ⟨p, selected⟩ := geometry.profile
  let view := scope.commitments.projection.view.header
  by_cases shape : view.solution.length = p.solutionBytes
  · have size : (Zcash.Header.Equihash.fixedBytes view).size = 140 := geometry.fixedPrefix
    cases checked : Zcash.Primitives.Equihash.verifyProfile p p.count
        (Zcash.Header.Equihash.fixedBytes view) (Zcash.Header.Equihash.solutionBytes view) with
    | ok valid =>
      cases valid
      · right
        simp [ConcreteEquihash.checkView, selected, Zcash.Header.Equihash.verifyView, shape, checked, view]
      · left
        exact ⟨p, by simp [ConcreteEquihash.checkView, selected, Zcash.Header.Equihash.verifyView,
          shape, checked, view]⟩
    | error err =>
      simp [Zcash.Primitives.Equihash.verifyProfile, size] at checked
      split at checked <;> contradiction
  · right
    simp [ConcreteEquihash.checkView, selected, Zcash.Header.Equihash.verifyView, shape, view]

private theorem targetError {limit bits hash error}
    (ran : LocalHeader.checkTarget limit bits hash = .error error) : error = .proofOfWork := by
  unfold LocalHeader.checkTarget at ran
  split at ran
  · exact (Except.error.inj ran).symm
  · split at ran
    · contradiction
    · exact (Except.error.inj ran).symm

private theorem header_diagnostic {scope job error} (geometry : HeaderDecisionGeometry scope)
    (bound : LocalHeader.Bound scope job) (ran : LocalHeader.produce scope job = .error error) :
    Verdict (produceFailure (.header job error)) := by
  rcases geometry.checkView with ⟨p, checked⟩ | checked
  · cases target : LocalHeader.checkTarget scope.prepared.before.profile.consensus.pow.powLimit
        scope.prepared.block.nBits scope.prepared.block.hash with
    | error e =>
      have same : e = error := by simpa [LocalHeader.produce, bound, LocalHeader.observe, checked, target] using ran
      subst error
      rw [targetError target]
      exact .header
    | ok value =>
      have merkle : LocalHeader.checkMerkle scope.prepared.block.merkleRoot scope.commitments.transactionTree =
          .error error := by
        cases checkedMerkle : LocalHeader.checkMerkle scope.prepared.block.merkleRoot scope.commitments.transactionTree with
        | error e =>
          have same : e = error := by simpa [LocalHeader.produce, bound, LocalHeader.observe, checked,
            target, checkedMerkle] using ran
          cases same
          rfl
        | ok u =>
          simp [LocalHeader.produce, bound, LocalHeader.observe, checked, target, checkedMerkle] at ran
      unfold LocalHeader.checkMerkle at merkle
      split at merkle
      · cases merkle; exact .header
      · split at merkle
        · cases merkle; exact .header
        · contradiction
  · have same : LocalHeader.Error.equihash .invalidSolution = error := by
      simpa [LocalHeader.produce, bound, LocalHeader.observe, checked] using ran
    subst error
    exact .header

private theorem commitment_diagnostic {scope job error} (bound : LocalCommitment.Bound scope job)
    (available : scope.prepared.before.history.isSome = true)
    (ran : LocalCommitment.produce scope job = .error error) :
    Verdict (produceFailure (.commitment job error)) := by
  obtain ⟨parent, found⟩ := Option.isSome_iff_exists.mp available
  by_cases same : scope.prepared.block.commitment =
      Zcash.Commitments.HistoryAuthorization.combine Blake2b256.hash parent.root scope.commitments.authorizationRoot
  · simp [LocalCommitment.produce, bound, found, LocalCommitment.check, same] at ran
  · have eq : LocalCommitment.Error.mismatch = error := by
      simpa [LocalCommitment.produce, bound, found, LocalCommitment.check, same] using ran
    cases eq
    exact .stateCommitment

/-- The state decision domain covers representation, deployment and
availability of the original selected inputs. Successful note recovery,
Script execution, PoW and commitment comparisons are not premises. -/
structure StateDecisionDomain (scope : MixedBlockValidation.Prepared) : Prop where
  trees : LocalSource.StateTreeGeometry scope
  header : HeaderDecisionGeometry scope
  saplingWidths : SaplingRecoveryDecision.AnswerWidths
  actionWidths : ActionRecoveryDecision.AnswerWidths
  slot : ∀ job ∈ (LocalOriginalRows.coveredPlan scope).jobs,
    match (LocalOriginalRows.coveredPlan scope).mode.owner job.kind with
    | .native | .tree => True
    | .saplingRecovery => SaplingRecoveryDecision.Fields scope job
    | .ironwoodRecovery => ActionRecoveryDecision.IronwoodFields scope job
    | .orchardRecovery => ActionRecoveryDecision.OrchardFields scope job
    | .header => LocalHeader.Bound scope job
    | .scripts => ScriptDecisionFields scope job
    | .commitment => LocalCommitment.Bound scope job ∧ scope.prepared.before.history.isSome = true

theorem StateDecisionDomain.state {check deployment p parent input scope}
    (configured : LocalSelection check (.local deployment) p)
    (prep : LocalSource.Preparation parent input scope) (parentRead : ParentRead parent input)
    (domain : StateDecisionDomain scope) (entered : PreparedAuthorizationPrefix p scope)
    {e} (failed : (LocalOriginalRows.selectedPlan p scope).produce = .error e) :
    PreparedSourceDiagnostic (produceFailure e) := by
  rw [LocalOriginalRows.selectedPlan_eq configured] at failed
  cases Plan.selectedFailure prep.original.binding.2.2.2 failed with
  | tree _ ran =>
    obtain ⟨tree, made⟩ := domain.trees.produce prep parentRead.sprout.current entered.1
    cases made.symm.trans ran
  | sapling listed owned ran =>
    exact SaplingRecoveryDecision.diagnostic (scope := scope) domain.saplingWidths
      (by simpa only [owned] using domain.slot _ listed) ran
  | ironwood listed owned ran =>
    exact ActionRecoveryDecision.ironwood (scope := scope) domain.actionWidths
      (by simpa only [owned] using domain.slot _ listed) ran
  | orchard listed owned ran =>
    exact ActionRecoveryDecision.orchard (scope := scope) domain.actionWidths
      (by simpa only [owned] using domain.slot _ listed) ran
  | header listed owned ran =>
    exact header_diagnostic domain.header (by simpa only [owned] using domain.slot _ listed) ran
  | scripts listed owned ran =>
    exact script_diagnostic prep (by simpa only [owned] using domain.slot _ listed) ran
  | commitment listed owned ran =>
    obtain ⟨bound, available⟩ : LocalCommitment.Bound scope _ ∧ scope.prepared.before.history.isSome = true :=
      by simpa only [owned] using domain.slot _ listed
    exact commitment_diagnostic bound available ran

/-- The state rows come from the packet that passed the capture gate. Neither
Script execution nor coinbase recovery needs an independent success premise. -/
theorem preparedRows_of_capture {check deployment p parent input scope}
    (configured : LocalSelection check (.local deployment) p)
    (prep : LocalSource.Preparation parent input scope)
    (script : p.script = ScriptLocal.combined) (captured : PreparedCapturePrefix p scope)
    (schedules : Nonempty (LocalOriginalRows.Schedules p scope)) :
    Nonempty (LocalOriginalRows.Realization p scope) := by
  obtain ⟨s⟩ := schedules
  obtain ⟨out, made⟩ := captured.1.2
  change (LocalOriginalRows.selectedPlan p scope).produce = .ok out at made
  obtain ⟨packet, woven⟩ := Plan.materialize_complete made s.residualShapes
  obtain ⟨aligned, shapes⟩ := (LocalOriginalRows.selectedPlan p scope).materialize_source_shapes
    prep.original made woven s.residualShapes
  obtain ⟨fold, folded⟩ := (LocalOriginalRows.selectedPlan p scope).complete_of_shapes shapes
  have verdicts : p.state.verdicts = true := by rw [configured.state]; rfl
  have enabled : p.state.enabled = true := by rw [configured.state]; rfl
  obtain ⟨scripts, checked⟩ := WorkerCompletion.materializedScripts verdicts made woven s.residualShapes
    (Slot.Source.receipt_shape prep.original) s.clean
  have matching : JoinSplitPlan.Matches s.inventory.calls (packet.receipts.filter JoinSplitPlan.receiptSelected) := by
    rw [LocalOriginalRows.alignedJoinSplits (Plan.produce_source made).slots aligned shapes, s.signed_eq]
    exact LocalOriginalRows.inventoryMatches (fun _ => LocalOriginalRows.callKind_of_plan s.planned)
  exact ⟨⟨s, out, packet, made, woven, aligned, .ofLocalVerdicts verdicts s.clean,
    .assembled enabled made woven, shapes, script.symm ▸ checked, scripts, matching, fold,
    completeReceipts_success_source_completion _ _ _ _ _ folded⟩⟩

end Zcash.Validator.Historical.Proofs
