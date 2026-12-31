module

public import Zcash.Experimental.NU8.Monetary.Creator
public import Zcash.Experimental.NU8.Monetary.Sapling
public import Zcash.Experimental.NU8.Monetary.Action

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain.Historical.Monetary (ShieldedPool)
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs OrderedActions ActionRelation)
open Zcash.Validation.Historical
open SaplingAuthorization (Witnesses Ordered componentOf)
open Acceptance (Transition)
open Acceptance.SaplingInputs (V7BundleAt v7CircuitPlan group)
open Acceptance.SaplingLifecycle (SuffixOccurrence)
open Authorization.Shielded (ActionSemanticAlgorithms)
open Authorization.Shielded.Ironwood

/-- Each constructor names its original resolver row and the verifier's
actual input. The only value assumptions are the ordered proof opening and
the paired binding return. No transaction net is a constructor argument. -/
inductive SaplingOffer {m q after build c w r a trees mmr}
    (step : Transition m q after build c w r a trees mmr) (i : Nat) (resolved : Coins.Resolved) :
    Option Witnesses → Prop where
  | absent : (ShieldedState.events resolved).sapling = none → SaplingOffer step i resolved none
  | modern {tx v s bs k b rep e roots ws}
      (use : V7BundleAt c.prepared w.plan r.shielded i tx resolved v s bs k b rep e m.shielded)
      (body : resolved.frame.body = .modern v roots)
      (ordered : Ordered group Zcash.Pools.Sapling.Statement.Concrete.primitives (v7CircuitPlan b rep) ws)
      (binding : SaplingBindingPair (Authorization.Shielded.saplingBindingKey group b rep) b.source.owner.balance ws) :
      SaplingOffer step i resolved (some ws)
  | old {v : ActionAuthorization.TxView} {body ws}
      (wire : c.prepared.block.view.transactions[i]? = some (.old v.supported))
      (resolvedAt : c.prepared.proposal.rows[i]? = some resolved)
      (original : resolved.frame.body = .old body)
      (present : (componentOf v).bindingSig.isSome = true)
      (opens : SaplingLegacyOpens m w r i v ws) : SaplingOffer step i resolved (some ws)

/-- Modern extraction uses the reached aggregate's full typed inputs (not
an independently supplied matrix); the older-format constructor reads the
same information at the reached mixed job's slot. -/
inductive ActionOffer {m q after build c w r a trees mmr}
    (step : Transition m q after build c w r a trees mmr) (primitives : Primitives) (i : Nat)
    (resolved : Coins.Resolved) (ironwood : Bool) : Option (List AuxiliaryInputs) → Prop where
  | absent : (ShieldedState.events resolved).bundle (statePool (legacyPool ironwood)) = none →
      ActionOffer step primitives i resolved ironwood none
  | modern {u ws sem Transcript}
      (use : AcceptedUse m c.prepared w.plan r.shielded u)
      (ordinal : u.ordinal = i) (row : u.resolved = resolved)
      (pool : (u.action.pool == .ironwood) = ironwood)
      (body : u.resolved.frame.body = .modern u.view u.roots)
      (concrete : m.group = Zcash.Primitives.Pallas.group) (t : Transcript)
      (ordered : OrderedActions (ActionRelation Zcash.Primitives.Pallas.group primitives .postNu63) use.input.actions ws)
      (binding : m.shielded.meaning (u.job c.prepared) ⟨.binding,
        .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
        sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
          u.action.binding.message u.action.binding.signature)
      (conditions : BindingConditions m.group primitives sem u.action
        (bindingKey m.group u.action use.input.actions) ws t) : ActionOffer step primitives i resolved ironwood (some ws)
  | old {v : ActionAuthorization.TxView} {body component ws}
      (wire : c.prepared.block.view.transactions[i]? = some (.old v.supported))
      (resolvedAt : c.prepared.proposal.rows[i]? = some resolved)
      (original : resolved.frame.body = .old body)
      (region : v.region (if ironwood then .ironwood else .orchard) = some component)
      (present : component.tail.isSome = true)
      (opens : ActionLegacyOpens m w r i v ironwood component primitives ws) :
      ActionOffer step primitives i resolved ironwood (some ws)

private def SaplingRead : Option ShieldedState.Bundle → Option Witnesses → Prop
  | none, none => True
  | some b, some ws => SaplingOpened b ws
  | _, _ => False

private theorem SaplingOffer.read {m q after build c w r a trees mmr i resolved selection}
    {step : Transition m q after build c w r a trees mmr} (offer : SaplingOffer step i resolved selection) :
    SaplingRead (ShieldedState.events resolved).sapling selection := by
  cases offer with
  | absent h => simp [h, SaplingRead]
  | modern use body ordered binding =>
    obtain ⟨b, found, result⟩ := sapling_v7_ordered use body ordered binding
    rwa [found]
  | old wire atRow body present opens =>
    obtain ⟨b, found, result⟩ := sapling_old_opened step wire atRow body present opens
    rwa [found]

private def ActionRead (p : Primitives) (resolved : Coins.Resolved) (ironwood : Bool) :
    Option ShieldedState.Bundle → Option (List AuxiliaryInputs) → Prop
  | none, none => True
  | some b, some ws => ∃ wire, actionWire resolved ironwood = some wire ∧ ActionOpened p b wire ws
  | _, _ => False

private theorem ActionOffer.read {m q after build c w r a trees mmr p i resolved ironwood selection}
    {step : Transition m q after build c w r a trees mmr} (offer : ActionOffer step p i resolved ironwood selection) :
    ActionRead p resolved ironwood ((ShieldedState.events resolved).bundle (statePool (legacyPool ironwood)))
      selection := by
  cases offer with
  | absent h => simp [h, ActionRead]
  | @modern u ws sem Transcript use ordinal row pool body concrete t ordered binding conditions =>
    obtain ⟨b, wire, found, actual, result⟩ := action_v7_ordered use body concrete t ordered binding conditions
    have lane : protocolPool u.action.pool = legacyPool ironwood := by
      cases h : u.action.pool
      · rw [h] at pool
        change false = ironwood at pool
        cases pool
        rfl
      · rw [h] at pool
        change true = ironwood at pool
        cases pool
        rfl
    rw [row, lane] at found
    rw [row, pool] at actual
    rw [found]
    exact ⟨_,actual,result⟩
  | old wire atRow body region present opens =>
    obtain ⟨b, shape, found, actual, result⟩ := action_old_opened step wire atRow body ironwood region present opens
    rw [found]
    exact ⟨shape,actual,result⟩

/-- Granular witness choices for the actual reached transition. The resolver
rows, plan, checked replies and job slots are all indices of the constructors.
Neither an `OpeningFamily` nor a balance equation is supplied by the caller. -/
structure OfferOpenings {p : Primitives} (choice : OpeningChoices p)
    {m q after build c w r a trees mmr} (step : Transition m q after build c w r a trees mmr) : Prop where
  sapling : ∀ (i : Nat) resolved, c.prepared.proposal.rows[i]? = some resolved →
    SaplingOffer step i resolved (choice.atOccurrence (SuffixOccurrence.ofTransition q c w r after) i).sapling
  orchard : ∀ (i : Nat) resolved, c.prepared.proposal.rows[i]? = some resolved →
    ActionOffer step p i resolved false (choice.atOccurrence (SuffixOccurrence.ofTransition q c w r after) i).orchard
  ironwood : ∀ (i : Nat) resolved, c.prepared.proposal.rows[i]? = some resolved →
    ActionOffer step p i resolved true (choice.atOccurrence (SuffixOccurrence.ofTransition q c w r after) i).ironwood

theorem OfferOpenings.readback {p} {choice : OpeningChoices p} {m q after build c w r a trees mmr}
    {step : Transition m q after build c w r a trees mmr} (laws : OfferOpenings choice step) :
    ∃ family, choice.Realized (SuffixOccurrence.ofTransition q c w r after) family := by
  apply OpeningChoices.certify
  intro i resolved source
  exact ⟨⟨choice.atOccurrence _ i, (laws.sapling i resolved source).read,
    (laws.orchard i resolved source).read, (laws.ironwood i resolved source).read⟩, rfl⟩

end Zcash.Experimental.NU8.Monetary
