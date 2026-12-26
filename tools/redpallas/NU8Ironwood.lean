import Zcash.Experimental.NU8.Acceptance.RedPallas
import Zcash.Experimental.NU8.Acceptance.Ironwood

/- Additional verification of an already accepted original occurrence. This
client, not the signature library or runtime, imports the formal checker. -/
namespace NU8Composition
open Zcash.Experimental.NU8 Acceptance.RedPallas Authorization.Shielded.Ironwood
open Zcash.Primitives.Ironwood (postNu63)
open Zcash.Primitives.RedPallas (Valid)

/-- The extra verification is an explicit premise on the input obtained from
coverage, not a way to discharge a signature or omit the native proof. -/
theorem additionallyChecked {m p plan es i tx r v roots pool source}
    (coverage : Acceptance.Coverage (meaning m) p plan es)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.shielded.protocol pool = some source) :
    ∃ u : Occurrence, u.ordinal = i ∧ u.tx = tx ∧ u.resolved = r ∧ u.view = v ∧
      u.action.pool = pool ∧ u.action.source = source ∧
      ∃ use : AcceptedUse (meaning m) p plan es u, use.input.check use.supported postNu63 = true →
        FormalUse use ∧ (∀ (j : Nat) (a : Authorization.Shielded.Action), u.action.actions[j]? = some a →
          SiteMeaning u.ordinal u.resolved u.view u.signing a.auth ∧
          Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature) ∧
        SiteMeaning u.ordinal u.resolved u.view u.signing u.action.binding ∧
        Valid .binding u.evidence.derived.toWireBytes u.action.binding.message.val u.action.binding.signature := by
  obtain ⟨u,ord,atTx,atR,atView,_,atPool,atSource,use⟩ := ofCoverage coverage hit resolved body present
  refine ⟨u,ord,atTx,atR,atView,atPool,atSource,use,fun h =>
    ⟨use.check_iff.mp h,?_,use.bindingSite.1,?_⟩⟩
  · intro j a selected
    obtain ⟨site,sig⟩ := use.spendSite selected
    refine ⟨site,?_⟩
    cases hp : u.action.pool <;> simpa [meaning,primitives,Acceptance.MixedShielded.Primitives.meaning,
      Occurrence.job,Acceptance.MixedShielded.Job.pool,Authorization.Shielded.job,hp] using sig
  · cases hp : u.action.pool <;> simpa [meaning,primitives,Acceptance.MixedShielded.Primitives.meaning,
      Occurrence.job,Acceptance.MixedShielded.Job.pool,Authorization.Shielded.job,hp] using use.bindingSite.2

#print axioms additionallyChecked
#check @Acceptance.Ironwood.consume
end NU8Composition
