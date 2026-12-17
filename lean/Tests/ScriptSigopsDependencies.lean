module

import Lean
import Lean.Util.CollectAxioms
import Tests.ScriptSigopsControls
import Zcash.Chain.Historical.SigopsProofs
meta import Tests.ScriptSigopsControls
meta import Zcash.Chain.Historical.SigopsProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.HistoricalGenesisFixtures
import all Tests.PrivateHistory
import all Tests.ScriptSigopsControls
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.SigopsProofs
import all Zcash.Chain.Historical.SigopsSpec
import all Zcash.Pools.Transparent.Script.Proofs
import all Zcash.Transaction.EffectiveV2.LayoutProofs
import all Zcash.Transaction.V3.LayoutProofs
import all Zcash.Transaction.V4.LayoutProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.SigopsProofs
import all Zcash.Validation.Historical.SigopsWireProofs
-- END generated private audit imports

namespace Tests.ScriptSigopsDependencies
open Lean Elab Command Zcash.Validation.Historical Zcash.Primitives.Historical

open Tests.ScriptSigopsControls

#guard framing && chronology

-- Both inputs select a two-byte redeem script. Moving the first witness
-- and repairing both coordinates must not justify the second charge.
open Zcash.Pools.Transparent.Script in
example (lock : ByteArray) (p2shLock : IsP2SH lock) :
    P2SHSpec ⟨#[2,81,174]⟩ lock (some ⟨1,3,1⟩) ∧
    ¬ P2SHSpec ⟨#[76,2,83,174]⟩ lock (some ⟨2,4,1⟩) := by
  rw [← p2sh_iff, ← p2sh_iff]
  simp only [p2sh, ite_eq_left p2shLock]
  decide

#guard multi == [34,52,40,7,1,0,0,0,0, 0,1,1,22,0, 1,2,2,2,3, 2,2,2,2,3,
  3,2,2,2,3, 4,2,2,2,3, 5,2,2,2,3, 6,2,2,2,3]
#guard [19999,20000,20001,4294967296].map limit == ["past-limit","past-limit","sigops","sigops"]

private def overRaw : ByteArray :=
  ⟨Array.replicate 141 0⟩ ++ ⟨#[1, 1,0,0,0, 0, 1]⟩ ++
    ⟨Array.replicate 8 0⟩ ++ ⟨#[253,233,3]⟩ ++
    ⟨Array.replicate 1001 174⟩ ++ ⟨#[0,0,0,0]⟩

private def overWitness : Bool :=
  match Zcash.Block.Supported.decodeExact ⟨overRaw, 0, overRaw.size⟩ with
  | .error _ => false
  | .ok view =>
    match Sigops.build overRaw view.transactions [[]] with
    | none => false
    | some plan => decide (overRaw.size = 1164 ∧ plan.total = 20020 ∧
        overRaw.size ≤ Zcash.Types.maxBlockBytes ∧ Zcash.Types.maxBlockSigops < plan.total)

private theorem overWitness_true : overWitness = true := by native_decide

/-- This source-framed candidate is size-admissible but over the sigop limit.
The concrete decoding observation uses native evaluation; the general
source-bound theorem audited below does not depend on that evaluator. -/
example : ∃ view plan,
    Zcash.Block.Supported.ViewWireSpec ⟨overRaw, 0, overRaw.size⟩ view
      ⟨overRaw, overRaw.size, overRaw.size⟩ ∧
    Sigops.build overRaw view.transactions [[]] = some plan ∧
    overRaw.size = 1164 ∧ plan.total = 20020 ∧
    overRaw.size ≤ Zcash.Types.maxBlockBytes ∧ Zcash.Types.maxBlockSigops < plan.total ∧
    plan.total ≤ 40 * overRaw.size := by
  have observed := overWitness_true
  unfold overWitness at observed
  cases decoded : Zcash.Block.Supported.decodeExact ⟨overRaw, 0, overRaw.size⟩ with
  | error err => simp [decoded] at observed
  | ok view =>
    simp only [decoded] at observed
    cases built : Sigops.build overRaw view.transactions [[]] with
    | none => simp [built] at observed
    | some plan =>
      simp only [built, decide_eq_true_eq] at observed
      have wire := (Zcash.Block.Supported.decodeExact_view_iff _ _).1 decoded
      exact ⟨view, plan, wire, built, observed.1, observed.2.1, observed.2.2.1, observed.2.2.2,
        (Sigops.pre_limit_bound wire built).2.2.2.2⟩

run_cmd do
  let env ← getEnv
  for root in [``Sigops.accepted_source, ``Sigops.accepted_history, ``Sigops.BlockSource.script_valid,
      ``Sigops.pre_limit_bound, ``Sigops.pre_limit_transport, ``Sigops.pre_limit_receipt_transport] do
    let mut seen : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let name := stack.back!
      stack := stack.pop
      if seen.contains name then continue
      seen := seen.insert name
      if let some info := env.find? name then
        for dep in info.getUsedConstantsAsSet do stack := stack.push dep
    for old in [``HistoricalPrimitives.legacySigops, ``HistoricalPrimitives.scripts,
        ``SourceNativeJob, ``CheckedHistory.ExactRemainingNativeMeanings, ``HistoricalProviderContract] do
      if seen.contains old then throwError "{root} depends on {old}"
    if root == ``Sigops.accepted_source || root == ``Sigops.accepted_history then
      for symbol in [``Sigops.build_inventory, ``Sigops.receipt_fold, ``Sigops.checkReplies_iff,
          ``MixedBlockValidation.planNotes, ``MixedBlockValidation.finishM,
          ``Zcash.Pools.Transparent.Script.p2sh_spec, ``acceptPrepared] do
        unless seen.contains symbol do throwError "{root} omits {symbol}"
    if root == ``Sigops.pre_limit_bound || root == ``Sigops.pre_limit_transport ||
        root == ``Sigops.pre_limit_receipt_transport then
      for symbol in [``Sigops.block_fields_bound, ``Sigops.redeem_count_le_unlock] do
        unless seen.contains symbol do throwError "{root} omits {symbol}"
    for axiomName in ← collectAxioms root do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "{root} unexpected axiom: {axiomName}"
    IO.println s!"sigops-proof: {root}"

end Tests.ScriptSigopsDependencies
