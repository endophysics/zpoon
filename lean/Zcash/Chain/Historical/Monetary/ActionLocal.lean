import Zcash.Chain.Historical.Monetary.AuthorizedFamily
import Zcash.Chain.Historical.Monetary.SaplingJoint
import Zcash.Chain.Historical.Ironwood.LocalAcceptance

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Primitives.Ironwood.Deployment
open Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Historical (Bundle)
open Zcash.Chain.Historical.Ironwood
open ActionAuthorization

/-- Normalize the exact installed local opening, not an alleged verifier
receipt. The concrete proof row and original signature result were used by
`openFinishedAuthorizedBundle` before this projection. -/
theorem actionOpened_of_local {edge : Branch.Edge} {site : LocalSite edge.result}
    {f : Family (input site.source site.plan)} {p : Primitives} {rows : List AuxiliaryInputs}
    {tx : Transaction} {bundle : Bundle} {alg : Algorithms}
    (opened : LocalOpened edge.before edge.source.raw edge.source.receivedAt site alg f p rows tx bundle) :
    ActionOpened Zcash.Primitives.Pallas.group p Blake2b256.hash edge site.source.pool site.source.job.txIndex
      tx bundle site.source site.plan rows := by
  have balance := opened.net.publicBalance
  simp only [opened.present, Zcash.Pools.Orchard.Historical.balance] at balance
  exact ⟨opened.atTx, opened.present, rfl, rfl, opened.original, opened.inputs,
    site.postNu63.symm ▸ opened.extracted.ordered, balance⟩

/-- Each selected original Action site must have a matching producer and
a binding extraction/exclusion for exactly that producer's returned list.
The public verification verdicts are read from `FullActions`, not assumed. -/
structure FullLocalOpeningSecurity (keys : SaplingGroth16.Keys) (p : Primitives) (edge : Branch.Edge) : Prop where
  compatible : Compatible p
  action : ∀ {result}, result = edge.result → ∀ site : LocalSite result,
    site.source.Original edge.result.prepared edge.result.commitments.projection edge.source.raw →
    ∃ f : Family (input site.source site.plan), Matches site.supported f ∧ Exclusions f ∧
      ∀ ws, Extracted (input site.source site.plan) f p ws →
        Nonempty (ResidualConditions Zcash.Primitives.Pallas.group
          (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan site ws)
  sapling : JointSaplingSecurity keys edge

/-- The selected returned Action site supplies the exact aggregate, instance
and signature roles, and the same producer return used in accounting. -/
inductive JointActionSite (out : Finished LocalDecision.check) (e : Branch.Edge)
    (p : Primitives) (pool : Pool) (i : Nat) :
    ActionAuthorization.Occurrence → Plan → List AuxiliaryInputs → Prop
  | recorded {inventory} {slot : Nat} {site : LocalSite out.result} {ws} {f : Family (input site.source site.plan)} :
    out.result = e.result → out.action = some inventory → inventory.val[slot]? = some site →
    site.source.pool = pool → site.source.job.txIndex = i →
    Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan →
    Matches site.supported f → Extracted (input site.source site.plan) f p ws →
    ResidualConditions Zcash.Primitives.Pallas.group (RedPallas.algorithms LocalDecision.aggregate)
      site.source site.plan site ws →
    JointActionSite out e p pool i site.source site.plan ws

/-- Select the original scheduled Action aggregate from the worker's actual
returned inventory, including both signature roles. This uses the same
opening reduction as `openFinishedAuthorizedBundle`, with no restriction
on the worker's SHA or tree interpretations. -/
theorem actionOpened_of_fullLocal {sha hash sinsemilla pedersen e keys p} {out : Finished LocalDecision.check}
    (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (full : out.FullActions e.source.raw (some keys))
    (parent : StateInvariant e.before) (era : ActionEra e.result.prepared)
    (security : FullLocalOpeningSecurity keys p e)
    {pool : Pool} {ordinal : Nat} {tx : Transaction} {bundle : Bundle}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ source plan ws,
      ActionOpened Zcash.Primitives.Pallas.group p Blake2b256.hash e pool ordinal tx bundle source plan ws ∧
      JointActionSite out e p pool ordinal source plan ws := by
  obtain ⟨inventory, returned, checked⟩ := full
  have atOut : out.result.commitments.projection.block.transactions[ordinal]? = some tx := same.symm ▸ atTx
  obtain ⟨previous, context⟩ := SaplingAuthorization.contextAt (done.source.fold parent) atOut
  have policy : pool.revision out.result.prepared.era = some .postNu63 := same.symm ▸ era.revision pool
  obtain ⟨site, member, samePool, sameOrdinal, _⟩ :=
    inventory.atBundle done.source.preparation.binding atOut present policy context
  obtain ⟨slot, atSite⟩ := List.getElem?_of_mem member
  obtain ⟨originalOut, inputs, formal, verified, _, _⟩ := checked site member
  have original : site.source.Original e.result.prepared e.result.commitments.projection e.source.raw :=
    same ▸ originalOut
  obtain ⟨f, linked, exclusions, conditions⟩ := security.action same site original
  obtain ⟨ws, extracted⟩ := linked.extract formal security.compatible exclusions
  obtain ⟨residual⟩ := conditions ws extracted
  have net := inventoryBalance original inputs.toSourcePlanFields verified.binding
    Zcash.Primitives.Pallas.laws extracted.ordered residual
  obtain ⟨actualTx, actualBundle, hit, bundled, balance, _, _⟩ := original.projected
  rw [← original.block, sameOrdinal, atTx] at hit
  cases Option.some.inj hit
  rw [samePool, present] at bundled
  cases Option.some.inj bundled
  exact ⟨site.source, site.plan, ws,
    ⟨atTx, present, samePool, sameOrdinal, original, inputs, site.postNu63.symm ▸ extracted.ordered, balance.trans net⟩,
    .recorded (slot := slot) same returned atSite samePool sameOrdinal verified linked extracted residual⟩

/-- Local Action and local Sapling openings of the one returned result. The
concrete Action selector computes its original signing digests with BLAKE2b. -/
theorem authorizedFamily_of_fullLocal {p : Branch.Interpreters} {e : Branch.Edge} {keys primitives}
    {out : Finished LocalDecision.check} (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) p.sha p.blake p.sinsemilla p.pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (full : out.FullActions e.source.raw (some keys)) (parent : StateInvariant e.before)
    (hash : p.blake = Blake2b256.hash) (era : ActionEra e.result.prepared)
    (security : FullLocalOpeningSecurity keys primitives e) :
    Nonempty (AuthorizedFamily e Zcash.Primitives.Pallas.group primitives p.blake
      (JointSaplingSite out keys e) (JointActionSite out e primitives)) := by
  have projection := done.source.preparation.commitments.projection
  have source : MixedBlockProjection.Source p.sha p.blake ⟨e.source.raw, 0, e.source.raw.size⟩
      e.result.commitments.projection := same ▸ projection
  refine ⟨AuthorizedFamily.ofSites (fun _ _ atTx present => saplingSite_of_fullLocal same done parent security.sapling
    atTx present (saplingViewAt source atTx present)) (fun _ _ _ _ atTx present => ?_)⟩
  obtain ⟨source, plan, ws, opened, site⟩ := actionOpened_of_fullLocal same done full parent era security atTx present
  exact ⟨source, plan, ws, hash.symm ▸ opened, site⟩

theorem blockOpenings_of_fullLocal {p : Branch.Interpreters} {e : Branch.Edge} {keys primitives}
    {out : Finished LocalDecision.check} (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) p.sha p.blake p.sinsemilla p.pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (full : out.FullActions e.source.raw (some keys)) (parent : StateInvariant e.before)
    (hash : p.blake = Blake2b256.hash) (era : ActionEra e.result.prepared)
    (security : FullLocalOpeningSecurity keys primitives e) :
    Nonempty (BlockOpenings e Zcash.Primitives.Pallas.group primitives p.blake) :=
  (authorizedFamily_of_fullLocal same done full parent hash era security).map (·.openings)

end Zcash.Chain.Historical.Monetary
