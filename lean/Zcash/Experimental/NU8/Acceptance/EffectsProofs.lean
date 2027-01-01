module

public import Zcash.Experimental.NU8.Acceptance.Effects
public import Zcash.Experimental.NU8.Policy.Proofs
public import Zcash.Experimental.NU8.ShieldedState.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Experimental.NU8.ShieldedState
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- All indices are against the original block, including old coinbases and
rows that have no proof jobs. No identifier-based lookup is involved. -/
theorem bound_of_prepared {sha q f p}
    (prepared : Policy.PreparedFrom sha (Scope.request q f) p) : Bound q f p := by
  obtain ⟨deployment,source,_⟩ := Policy.selected_bindings prepared.flight.policy.selected
  obtain ⟨original,_,cut,parent,params,funding,_⟩ := prepared.bindings
  refine ⟨deployment,source,cut.symm,parent,funding,congrArg Coins.Parameters.job params,
    congrArg Coins.Parameters.budget params,?_⟩
  intro i r row
  obtain ⟨range,_⟩ := List.getElem?_eq_some_iff.mp row
  rw [Block.Resolver.original_count original.toInventory prepared.requested prepared.submitted] at range
  let wire := p.block.view.transactions[i]
  have found : p.block.view.transactions[i]? = some wire := List.getElem?_eq_getElem range
  obtain ⟨_,_,_,resolved,_,_,_,_,_,hit,_,_,request,_⟩ := prepared.original found
  cases Option.some.inj (hit.symm.trans row)
  exact ⟨congrArg Coins.Occurrence.ordinal request,wire,found,congrArg Coins.Occurrence.source request⟩

/-- Reuse the standalone adapter's refinement theorems without repeating its
resolver in the executable route. -/
theorem effects_adapter {sha q f p candidate}
    (policy : Policy.PreparedFrom sha (Scope.request q f) p)
    (ok : effects q.before p = .ok candidate) :
    ShieldedState.fromBlock q.input p.flight.context.block q.before.asState q.before.parent f p.block =
      .ok candidate := by
  obtain ⟨_,_,_,_,profile,_,_,_,_,_,_,history⟩ := Policy.selected_bindings policy.flight.policy.selected
  have prof : p.flight.context.profile = q.before.profile := profile
  have selected := Policy.selected_fees_cut policy.flight.policy.selected
  rw [prof] at selected
  have submitted := policy.submitted
  rw [prof] at submitted
  unfold effects at ok
  split at ok
  · contradiction
  rename_i active
  simp at active
  have agreed := q.before.agreement p.flight.context.block (bound_of_prepared policy).cut selected history
    active.1.1 active.1.2 active.2
  dsimp only at ok
  have found : (p.proposal.rows.map events).find? (fun row => !decide (OrchardRule row)) = none := by
    cases h : (p.proposal.rows.map events).find? (fun row => !decide (OrchardRule row))
    · rfl
    · simp [h, throw, bind, Except.bind] at ok
  simp only [found, bind_ok, map_ok, pure_ok] at ok
  have orchard : ∀ row ∈ p.proposal.rows.map events, OrchardRule row := by
    intro row mem
    simpa using List.find?_eq_none.mp found row mem
  obtain ⟨fresh,checked,inputs,built,rfl⟩ := ok
  simp only [fromBlock, agreed, not_true_eq_false, ↓reduceIte, bind_ok,map_ok]
  refine ⟨_,policy.matched,_,policy.requested,_,submitted,?_⟩
  split
  · contradiction
  simp only [bind_ok, map_ok, pure_ok]
  exact ⟨fresh,checked,inputs,built,rfl⟩

theorem effects_sound {sha q f p candidate}
    (policy : Policy.PreparedFrom sha (Scope.request q f) p)
    (ok : effects q.before p = .ok candidate) :
    Contextual q.before.asState (stateRequest q f p) candidate ∧
    candidate.block = p.block ∧ candidate.request = p.request ∧ candidate.proposal = p.proposal ∧
    candidate.rows = p.proposal.rows.map events := by
  obtain ⟨block,ctx⟩ := fromBlock_sound (q := stateRequest q f p) (effects_adapter policy ok)
  have manifest := ctx.manifest
  rw [block] at manifest
  have req := Except.ok.inj (manifest.symm.trans policy.requested)
  have submitted := ctx.submitted
  have profile : p.flight.context.profile = q.before.asState.profile :=
    (Policy.selected_bindings policy.flight.policy.selected).2.2.2.2.1
  rw [req, ← profile] at submitted
  have proposal := Except.ok.inj (submitted.symm.trans policy.submitted)
  exact ⟨ctx,block,req,proposal,by rw [ctx.ordered,proposal]⟩


end Zcash.Experimental.NU8.Acceptance
