module

public import Zcash.Validation.Historical.Pallas.Interface
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Experimental.NU8.Acceptance.Contract

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Pallas

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8.Acceptance (Failure)
open Zcash.Experimental.NU8.Authorization.Shielded (ActionPlan Call Receipt ActionPlan.callsWith)
open Zcash.Transaction.V7.Shielded
open Zcash.Validation.Historical
open Zcash.Experimental.NU8.Acceptance.MixedShielded
  (Job Evidence Plan OldRow OldPool ActionCommitments ActionEphemerals NativeFoldMeaning
    NativeEncodingMeaning jobs)

abbrev Effect := Zcash.Pools.Orchard.WireV5.Action.View

/-- The selected Pallas inputs at one ordered Action, independent of proof or signature validity. -/
structure RowSource (effect : Effect) (input : PublicInputs) : Prop where
  commitment : Point.Decodes effect.cv input.cv
  nullifier : decodeBase effect.nullifier = some input.nullifier
  randomizedKey : Point.Decodes effect.rk input.rk
  randomizedNonidentity : input.rk ≠ .identity
  cmx : decodeBase effect.cmx = some input.cmx
  ephemeral : ∃ point, Point.Decodes effect.ephemeralKey point ∧ point ≠ .identity

inductive SourceRows : List Effect → List PublicInputs → Prop where
  | nil : SourceRows [] []
  | cons : RowSource effect input → SourceRows effects inputs →
      SourceRows (effect :: effects) (input :: inputs)

theorem SourceRows.commitments {effects inputs} (h : SourceRows effects inputs) :
    ActionCommitments (effects.map (·.cv)) (inputs.map (·.cv)) := by
  induction h with
  | nil => trivial
  | cons source _ tail => exact ⟨source.commitment, tail⟩

theorem SourceRows.ephemerals {effects inputs} (h : SourceRows effects inputs) :
    ActionEphemerals (effects.map (·.ephemeralKey)) := by
  induction h with
  | nil => trivial
  | cons source _ tail => exact ⟨source.ephemeral, tail⟩

theorem SourceRows.at {effects inputs} (rows : SourceRows effects inputs)
    {i : Nat} {effect : Effect} (found : effects[i]? = some effect) :
    ∃ input, inputs[i]? = some input ∧ RowSource effect input := by
  induction rows generalizing i with
  | nil => simp at found
  | @cons first input effects inputs source rows ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst effect
      exact ⟨input, rfl, source⟩
    | succ i => exact ih found

private def malformed : Failure := .rejected "shielded input"
private def mismatch : Failure := .provider "shielded concrete correspondence"

private def readPoint (r : Zcash.Validation.Historical.Pallas.Realization) (raw : Hash32) :
    Except Failure {p : Point // Point.Decodes raw p} :=
  match h : r.decoder raw with
  | .error .unavailable => .error (.operational "Pallas decoder capability")
  | .error .resource => .error (.operational "Pallas decoder resource")
  | .error .operational => .error (.operational "Pallas decoder failure")
  | .ok none => .error malformed
  | .ok (some p) => .ok ⟨p, (r.faithful raw p).mp h⟩

private def readRow (r : Zcash.Validation.Historical.Pallas.Realization) (anchor : BaseField)
    (spends outputs cross : Bool) (a : Effect) : Except Failure {i // RowSource a i} := do
  let cv ← readPoint r a.cv
  let rk ← readPoint r a.rk
  if h₁ : rk.val ≠ .identity then
    let epk ← readPoint r a.ephemeralKey
    if h₂ : epk.val ≠ .identity then
      match hnf : decodeBase a.nullifier, hcmx : decodeBase a.cmx with
      | some nf, some cmx =>
        return ⟨⟨anchor, cv.val, nf, rk.val, cmx, spends, outputs, some cross⟩,
          cv.property, hnf, rk.property, h₁, hcmx, ⟨epk.val, epk.property, h₂⟩⟩
      | _, _ => throw malformed
    else throw malformed
  else throw malformed

private def readRows (r : Zcash.Validation.Historical.Pallas.Realization) (anchor : BaseField)
    (spends outputs cross : Bool) : (effects : List Effect) →
      Except Failure {inputs // SourceRows effects inputs}
  | [] => .ok ⟨[], .nil⟩
  | a :: rest => do
    let first ← readRow r anchor spends outputs cross a
    let tail ← readRows r anchor spends outputs cross rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩

structure Expected where
  derived : Hash32
  calls : List Call

/-- The local Pallas result for a particular mixed job. Sapling retains its existing checked route. -/
structure PreparedJob (r : Zcash.Validation.Historical.Pallas.Realization) (j : Job) where
  expected : Option Expected
  key : ∀ derived, (∀ a, expected = some a → a.derived = derived) → j.KeyFold r.group derived
  ephemerals : j.EphemeralMeaning

/-- In a V7 Action job the ordered matrix and binding key come from only the
resolved owner; `callsWith` uses each site's original message and signature. -/
@[no_expose] def prepareModern (r : Zcash.Validation.Historical.Pallas.Realization) (p : ActionPlan) :
    Except Failure {x : Expected //
      ∃ inputs, SourceRows (p.actions.map (·.effect)) inputs ∧
        x.derived = (r.group.bindingKey (inputs.map (·.cv)) p.source.owner.balance).representation ∧
        x.calls = p.callsWith (inputs.map (fun i => i.instanceValues.map encodeBase)) x.derived} := do
  let some flags := p.source.body.effects.flags | throw mismatch
  let some anchorRaw := Hash32.ofWireBytes
      (p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes) | throw malformed
  let some anchor := decodeBase anchorRaw | throw malformed
  let rows ← readRows r anchor (Protocol.enableSpends flags) (Protocol.enableOutputs flags)
    (match p.pool with | .orchard => true | .ironwood => !Protocol.enableCrossAddress flags)
    (p.actions.map (·.effect))
  let key := (r.group.bindingKey (rows.val.map (·.cv)) p.source.owner.balance).representation
  return ⟨⟨key, p.callsWith (rows.val.map (fun i => i.instanceValues.map encodeBase)) key⟩,
    rows.val, rows.property, rfl, rfl⟩

private def oldPool (ironwood : Bool) : OldPool := if ironwood then .ironwood else .orchard

private def prepareOld (r : Zcash.Validation.Historical.Pallas.Realization) (row : OldRow) (ironwood : Bool) :
    Except Failure (PreparedJob r (.old row (oldPool ironwood))) := do
  match wire : row.view.region
      (if ironwood then ActionAuthorization.Pool.ironwood else ActionAuthorization.Pool.orchard) with
  | none => throw mismatch
  | some component =>
    match tailAt : component.tail with
    | none => throw mismatch
    | some tail =>
      let some anchor := decodeBase tail.anchor | throw malformed
      if component.actions.length ≠ tail.actionSigs.length then throw mismatch
      let rows ← readRows r anchor
        (V6Projection.Body.enableSpends tail.flags) (V6Projection.Body.enableOutputs tail.flags)
        (if ironwood then !V6Projection.Body.enableCrossAddress tail.flags else true) component.actions
      let key := (r.group.bindingKey (rows.val.map (·.cv)) tail.balance).representation
      let raw := row.view.bytes
      let signatures := ((component.actions.zip tail.actionSigs).zipIdx).map fun ((a, sig), i) =>
        Call.mk (.actionSignature i) (.signature a.rk row.message (sig.extract raw))
      let calls := ⟨.aggregateProof, .proof (rows.val.map (fun i => i.instanceValues.map encodeBase))
        (tail.proof.extract raw)⟩ :: (signatures ++ [⟨.binding, .signature key row.message (tail.bindingSig.extract raw)⟩])
      return {
        expected := some ⟨key, calls⟩
        key := by
          intro derived checked
          have equal := checked ⟨key, calls⟩ rfl
          cases ironwood <;> simp at wire <;>
            simp [oldPool, Job.KeyFold, wire, tailAt] <;>
            exact ⟨rows.val.map (·.cv), rows.property.commitments, equal⟩
        ephemerals := by
          cases ironwood <;> simp at wire <;>
            simpa [oldPool, Job.EphemeralMeaning, wire, tailAt] using rows.property.ephemerals }

/-- Preflight is run before calling the native provider, on the scheduler's job, not its echo. -/
@[no_expose] def prepareJob (r : Zcash.Validation.Historical.Pallas.Realization) : (j : Job) → Except Failure (PreparedJob r j)
  | .old _ .sapling => .ok ⟨none, fun _ _ => trivial, trivial⟩
  | .old row .orchard => prepareOld r row false
  | .old row .ironwood => prepareOld r row true
  | .modern job =>
    match bundleAt : job.bundle with
    | .sapling _ => .ok ⟨none, by simp [Job.KeyFold, bundleAt], by simp [Job.EphemeralMeaning, bundleAt]⟩
    | .protocol p => do
      let x ← prepareModern r p
      return {
        expected := some x.val
        key := by
          intro key checked
          obtain ⟨inputs, rows, fold, _⟩ := x.property
          simp only [Job.KeyFold, bundleAt]
          exact ⟨inputs.map (·.cv), by
            simpa only [List.map_map, Function.comp_def] using rows.commitments,
            fold.symm.trans (checked x.val rfl)⟩
        ephemerals := by
          simp only [Job.EphemeralMeaning, bundleAt]
          obtain ⟨_, rows, _, _⟩ := x.property
          simpa only [List.map_map, Function.comp_def] using rows.ephemerals }

private def callsAgree : List Call → List Receipt → Bool
  | c :: cs, r :: rs => decide (c = r.call) && callsAgree cs rs
  | [], [] => true
  | _, _ => false

private theorem callsAgree_sound {cs rs} (h : callsAgree cs rs = true) : rs.map Receipt.call = cs := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp_all [callsAgree]
  | cons c cs ih =>
    cases rs with
    | nil => simp [callsAgree] at h
    | cons r rs =>
      simp only [callsAgree, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.1, ih h.2]

@[no_expose] def PreparedJob.check {r j} (a : PreparedJob r j) (e : Evidence) : Bool :=
  match a.expected with
  | none => true
  | some x => decide (x.derived = e.derived) && callsAgree x.calls e.receipts

theorem PreparedJob.calls {r j} {a : PreparedJob r j} {e : Evidence} {x : Expected}
    (checked : a.check e = true) (expected : a.expected = some x) :
    e.derived = x.derived ∧ e.receipts.map Receipt.call = x.calls := by
  simp only [PreparedJob.check, expected, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.1.symm, callsAgree_sound checked.2⟩

theorem PreparedJob.bindingFold {r j} {a : PreparedJob r j} {e : Evidence}
    (checked : a.check e = true) : j.BindingFold r.group e :=
  a.key e.derived fun _ expected => (a.calls checked expected).1.symm

/-- The spine preserves one entry per job, including Sapling and duplicate-valued Actions. -/
inductive PreparedJobs (r : Zcash.Validation.Historical.Pallas.Realization) : List Job → Type where
  | nil : PreparedJobs r []
  | cons : PreparedJob r j → PreparedJobs r js → PreparedJobs r (j :: js)

def PreparedJobs.check {r : Zcash.Validation.Historical.Pallas.Realization} {js : List Job} :
    PreparedJobs r js → List Evidence → Bool
  | .nil, [] => true
  | .cons job rest, e :: es => job.check e && rest.check es
  | _, _ => false

theorem PreparedJobs.at {r : Zcash.Validation.Historical.Pallas.Realization} {js : List Job} {a : PreparedJobs r js}
    {es : List Evidence} (checked : a.check es = true) {i : Nat} {j : Job} {e : Evidence}
    (jobAt : js[i]? = some j) (replyAt : es[i]? = some e) :
    ∃ localJob : PreparedJob r j, localJob.check e = true := by
  induction a generalizing es i with
  | nil => simp at jobAt
  | @cons first rest localJob locals ih =>
    cases es with
    | nil => simp [PreparedJobs.check] at checked
    | cons head tail =>
      simp only [PreparedJobs.check, Bool.and_eq_true] at checked
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at jobAt replyAt
        subst j e
        exact ⟨localJob, checked.1⟩
      | succ i => exact ih checked.2 jobAt replyAt

theorem PreparedJobs.foldMeaning {r : Zcash.Validation.Historical.Pallas.Realization} {js : List Job} {a : PreparedJobs r js}
    {es : List Evidence} (checked : a.check es = true) : NativeFoldMeaning r.group js es :=
  fun _ _ _ hj he => let ⟨_, check⟩ := a.at checked hj he; PreparedJob.bindingFold check

theorem PreparedJobs.encodingMeaning {r : Zcash.Validation.Historical.Pallas.Realization} {js : List Job} {a : PreparedJobs r js}
    {es : List Evidence} (checked : a.check es = true) : NativeEncodingMeaning js es :=
  fun _ _ _ hj he _ _ => let ⟨job, _⟩ := a.at checked hj he; job.ephemerals

private def prepareJobs (r : Zcash.Validation.Historical.Pallas.Realization) : (js : List Job) → Except Failure (PreparedJobs r js)
  | [] => .ok .nil
  | j :: js => do
    return .cons (← prepareJob r j) (← prepareJobs r js)

@[no_expose] def prepare (r : Zcash.Validation.Historical.Pallas.Realization) (plan : Plan) : Except Failure (PreparedJobs r (jobs plan)) :=
  prepareJobs r (jobs plan)

end Zcash.Experimental.NU8.Acceptance.Pallas
