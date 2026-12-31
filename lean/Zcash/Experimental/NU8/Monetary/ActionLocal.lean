import Zcash.Experimental.NU8.Monetary
import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Knowledge
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8.Authorization.Shielded (ActionSemanticAlgorithms)
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement.Ironwood

/-- Local proof checking uses the actual formal input read at the installed
job. Conditional signature use belongs to the source transition, not to
this extraction of accounting values. -/
theorem action_v7_local {m p plan es u primitives sem Transcript} {use : AcceptedUse m p plan es u}
    (formal : FormalUse use) (body : u.resolved.frame.body = .modern u.view u.roots)
    {family : Family use.input} (linked : Matches use.supported family) (agree : Compatible primitives)
    (events : Exclusions family) (group : m.group = Zcash.Primitives.Pallas.group) (t : Transcript)
    (binding : m.shielded.meaning (u.job p) ⟨.binding,
      .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
      sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
        u.action.binding.message u.action.binding.signature)
    (conditions : ∀ ws, Extracted use.input family primitives ws → BindingConditions m.group primitives sem u.action
      (bindingKey m.group u.action use.input.actions) ws t) :
    ∃ ws b wire, Extracted use.input family primitives ws ∧
      (ShieldedState.events u.resolved).bundle (statePool (protocolPool u.action.pool)) = some b ∧
      actionWire u.resolved (u.action.pool == .ironwood) = some wire ∧ ActionOpened primitives b wire ws := by
  obtain ⟨ws, extracted, _⟩ := formal.extraction linked agree events group
  obtain ⟨b, wire, found, paired, opened⟩ :=
    action_v7_ordered use body group t extracted.ordered binding (conditions ws extracted)
  exact ⟨ws,b,wire,extracted,found,paired,opened⟩

open Zcash.Types Zcash.Experimental.NU8.Authorization.Shielded
open Acceptance.MixedShielded (Evidence ActionEvidence)
open Zcash.Validation.Historical.Ironwood

/-- In an older-format mixed job the same local residual produces both the
accepted aggregate and the compatibility call. Glue by the exact installed
reply slot, not by searching for matching matrix or bytes. -/
theorem action_local_aggregate_at {es : List Evidence} {slot : Nat} {e : Evidence}
    {a : ActionEvidence} {matrix : List (List Hash32)} {raw : ByteArray}
    (_atReply : es[slot]? = some e)
    (localAt : e.action? = some a)
    (call : (e.receipts.map Receipt.call)[0]? = some ⟨.aggregateProof, .proof matrix raw⟩)
    (checker : a.residual.checker = LocalDecision.check) :
    encodedRows a.residual.input.actions = matrix ∧ a.residual.input.proof = raw ∧
      Zcash.Primitives.Ironwood.Selected.Supported a.residual.input ∧
      Zcash.Primitives.Ironwood.Selected.Accepted a.residual.input := by
  have head : (e.receipts.map Receipt.call)[0]? = some a.residual.proofCall := by
    cases e with
    | mk | localSapling => simp [Evidence.action?] at localAt
    | localAction checked =>
      simp only [Evidence.action?, Option.some.injEq] at localAt
      subst a
      simp [Evidence.receipts, Acceptance.LocalActionCheck.Residual.calls, ActionEvidence.residual]
    | conditionalAction checked spends safe =>
      simp only [Evidence.action?, Option.some.injEq] at localAt
      subst a
      simp [Evidence.receipts, ActionEvidence.residual]
  have fields := congrArg Call.args (Option.some.inj (head.symm.trans call))
  have same := Arguments.proof.inj fields
  exact ⟨same.1, same.2, LocalDecision.check_iff.mp (checker ▸ a.residual.proof)⟩

end Zcash.Experimental.NU8.Monetary
