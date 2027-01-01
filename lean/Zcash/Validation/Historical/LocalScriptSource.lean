module

public import Zcash.Validation.Historical.LocalScriptProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalScript

open Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Transaction
open Zcash.Transaction.Historical (Format)
open ScriptDigest (TxView)

/-- The selected consensus format admits transaction *families*. Raw word,
flag, and group constants come from each family's original wire grammar,
including the full unflagged effective-V2 alias range. -/
def ContextualFormat (era : Era) (view : Supported.View) : Prop :=
  match view with
  | .legacy _ => era = .sprout
  | .v3 _ => formatFor era = .overwinteredV3
  | .v4 _ => formatFor era = .overwinteredV4 ∨ formatFor era = .nu5 ∨ formatFor era = .nu6_3
  | .v5 _ => formatFor era = .nu5 ∨ formatFor era = .nu6_3 ∨ formatFor era = .nu7
  | .v6 _ => formatFor era = .nu6_3 ∨ formatFor era = .nu7

/-- Only modern layouts carry an original branch word. For ZIP 143/243 the
selected era supplies the digest personalization instead. -/
def ContextualBranch (era : Era) : Supported.View → Prop
  | .v5 v => v.branchId.toNat = branchId era
  | .v6 v => v.branchId.toNat = branchId era
  | _ => True

/-- Admission is a consequence of the original wire grammar and active era,
not an assumed evaluation of the Script guard. -/
theorem admittedAt_of_wire {era : Era} {view : Supported.View}
    (wire : (TxView.ofView era view).Wire) (format : ContextualFormat era view)
    (branch : ContextualBranch era view) : ScriptExecution.admittedAt era (TxView.ofView era view) = true := by
  have grammar : Supported.ViewWireSpec view.cursor view view.next := by
    simpa only [TxView.Wire, TxView.supported_ofView] using wire
  rcases view with legacy | v | v | v | v
  · change era = .sprout at format
    subst era
    have header : legacy.version.overwintered = false ∧ 0 < legacy.version.raw := by
      cases legacy with
      | v1 v =>
        obtain ⟨_, _, _, _, _, _, _, select, _⟩ := grammar
        exact ⟨select.1, by change 0 < v.version.raw; rw [select.2]; decide⟩
      | effectiveV2 v =>
        obtain ⟨_, _, _, _, _, _, _, _, _, select, _⟩ := grammar
        exact ⟨select.1, Nat.lt_of_lt_of_le (by decide : 0 < 2) select.2⟩
    have bound : legacy.version.raw < 2147483648 := VersionWord.raw_lt_overwinterFlag _
    have positive : (0 : Int) < Int.ofNat legacy.version.raw := Int.ofNat_lt.mpr header.2
    have below : Int.ofNat legacy.version.raw < (2147483648 : Int) := Int.ofNat_lt.mpr bound
    change (true && Format.legacy.acceptsVersion (Int.ofNat legacy.version.raw)
      legacy.version.overwintered 0 0) = true
    rw [Format.acceptsVersion, header.1, decide_eq_true positive, decide_eq_true below]
    rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨flag, raw, group⟩, _⟩ := grammar
    simp [ScriptExecution.admittedAt, TxView.ofView, TxView.supported, TxView.branch,
      Supported.View.version, Supported.View.groupId,
      -formatFor, Format.acceptsVersion, show formatFor era = .overwinteredV3 from format,
      flag, raw, group, Zcash.Transaction.V3.overwinterV3GroupId]
  · obtain ⟨_, _, _, _, _, ⟨flag, raw, group⟩, _⟩ := grammar
    rcases (show formatFor era = .overwinteredV4 ∨ formatFor era = .nu5 ∨ formatFor era = .nu6_3 from format)
      with active | active | active <;>
      simp [ScriptExecution.admittedAt, TxView.ofView, TxView.supported, TxView.branch,
        Supported.View.version, Supported.View.groupId,
        -formatFor, Format.acceptsVersion, active, flag, raw, group, Zcash.Transaction.V4.saplingV4GroupId]
  · obtain ⟨_, _, _, _, _, ⟨flag, raw, group⟩, _⟩ := grammar
    have same : v.branchId.toNat = branchId era := branch
    rcases (show formatFor era = .nu5 ∨ formatFor era = .nu6_3 ∨ formatFor era = .nu7 from format)
      with active | active | active <;>
      simp [ScriptExecution.admittedAt, TxView.ofView, TxView.supported, TxView.branch,
        Supported.View.version, Supported.View.groupId,
        -formatFor, Format.acceptsVersion, active, flag, raw, group, same, Zcash.Transaction.V5.nu5GroupId]
  · obtain ⟨_, _, _, _, ⟨flag, raw, group⟩, _⟩ := grammar
    have same : v.branchId.toNat = branchId era := branch
    rcases (show formatFor era = .nu6_3 ∨ formatFor era = .nu7 from format) with active | active <;>
      simp [ScriptExecution.admittedAt, TxView.ofView, TxView.supported, TxView.branch,
        Supported.View.version, Supported.View.groupId,
        -formatFor, Format.acceptsVersion, active, flag, raw, group, same, Zcash.Transaction.V6.nu6GroupId]

/-- The Script job's occurrence is determined by the original transaction
ordinal and the ordered parent resolutions, with independent context rules. -/
structure ContextualSite (scope : MixedBlockValidation.Prepared) (job : Job)
    (view : Supported.View) (coins : List Output) : Prop where
  occurrence : scope.commitments.projection.view.transactions[job.txIndex]? = some view
  format : ContextualFormat scope.prepared.era view
  branch : ContextualBranch scope.prepared.era view
  resolved : scope.prepared.scriptContexts[job.txIndex]? = some coins
  jobAt : job = originalJob scope job.txIndex coins

theorem ContextualSite.site {scope job view coins} (source : ContextualSite scope job view coins)
    (wire : (TxView.ofView scope.prepared.era view).Wire) :
    Site scope job (TxView.ofView scope.prepared.era view) coins := by
  have kind : job.kind = .scripts := congrArg Job.kind source.jobAt
  exact ⟨by simp [ScriptExecution.selected, kind, source.occurrence],
    admittedAt_of_wire wire source.format source.branch, source.resolved, source.jobAt⟩

/-- The ordered original inputs (none for the block's coinbase) are validated
against the exact resolved outputs. The VM evaluations and primitive digest
relations are independent of Script selection and local row production. -/
def ContextualSpend (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ (view : Supported.View) (coins : List Output),
    ContextualSite scope job view coins ∧ (TxView.ofView scope.prepared.era view).Wire ∧
      ValidInputs (TxView.ofView scope.prepared.era view) coins 0
        (if job.txIndex = 0 then [] else view.inputs) coins

theorem ContextualSite.wire_of_prepared {scope job view coins sha blake parent raw time}
    (context : ContextualSite scope job view coins)
    (prepared : MixedBlockValidation.PreparedSource sha blake parent raw time scope) :
    (TxView.ofView scope.prepared.era view).Wire := by
  obtain ⟨_, _, wire, _, _, assembled⟩ := prepared.commitments.projection
  have original : Zcash.Block.Supported.ViewWireSpec raw scope.commitments.projection.view
      { raw with position := raw.limit } := by
    rw [assembled]
    exact wire
  simpa only [TxView.Wire, TxView.supported_ofView] using (original.transaction_at context.occurrence).1

theorem ContextualSpend.input {scope job} (source : ContextualSpend scope job) : InputSource scope job := by
  obtain ⟨view, coins, context, wire, valid⟩ := source
  exact ⟨TxView.ofView scope.prepared.era view, coins, context.site wire, wire,
    by simpa only [ScriptExecution.spends, TxView.supported_ofView] using valid⟩

/-- A non-coinbase contextual spend can be built directly from the ordered
wire input/coin pairs and original representation, without invoking Script
or constructing either executable guard. -/
theorem ContextualSite.spend {scope job view coins}
    (context : ContextualSite scope job view coins) (ordinal : job.txIndex ≠ 0)
    (wire : (TxView.ofView scope.prepared.era view).Wire)
    (valid : ValidInputs (TxView.ofView scope.prepared.era view) coins 0 view.inputs coins) :
    ContextualSpend scope job :=
  ⟨view, coins, context, wire, by simpa only [ite_eq_right ordinal] using valid⟩

private theorem inputIndices {tx job start wires coins rows additional}
    (source : Inputs tx job start wires coins rows additional) :
    rows.map ScriptInput.index = List.range' start coins.length := by
  induction source with
  | nil => rfl
  | next _ _ ih => simp [ih, List.range'_succ]

/-- The actual Script producer supplies every resolved input ordinal. In
particular, a nonempty contextual spend cannot be realized by an empty row. -/
theorem ContextualSpend.produce {scope job} (source : ContextualSpend scope job) :
    ∃ w, LocalScript.produce scope job = .ok w ∧
      w.execution.inputs.map ScriptInput.index = List.range' 0 job.previousOutputs.length := by
  obtain ⟨w, made⟩ := produce_complete source.input
  obtain ⟨_, _, _, site, execution, inputs⟩ := produce_sound made
  exact ⟨w, made, by rw [execution, site.previous]; exact inputIndices inputs⟩

end Zcash.Validation.Historical.LocalScript
