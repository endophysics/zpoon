import Zcash.Chain.Historical.Monetary.AuthorizedFamily
import Zcash.Chain.Historical.Monetary.SaplingJoint
import Zcash.Chain.Historical.Ironwood.LocalAcceptance

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Primitives.Ironwood (Supported)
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
    opened.modern.symm ▸ opened.extracted.ordered, balance⟩

/-- The designated producer and Binding conditions for the same ordered
return from this Action verification site. -/
structure LocalActionOpeningSecurity {result} (site : LocalSite result) (p : Primitives) where
  family : Family (input site.source site.plan)
  linked : ∃ support : Supported (input site.source site.plan), Matches support family
  exclusions : Exclusions family
  residual : ∀ ws, Extracted (input site.source site.plan) family p ws →
    ResidualConditions Zcash.Primitives.Pallas.group
      (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan site ws

/-- Select one extraction context for each original site. The checked
aggregate and signature verdicts come from `FullActions`, not this context. -/
structure FullLocalOpeningSecurity (keys : SaplingGroth16.Keys) (p : Primitives) (edge : Branch.Edge) where
  compatible : Compatible p
  action : ∀ {result}, result = edge.result → ∀ site : LocalSite result,
    site.source.Original edge.result.prepared edge.result.commitments.projection edge.source.raw →
    LocalActionOpeningSecurity site p
  sapling : JointSaplingSecurity keys edge

/-- The returned Action site supplies the actual verification evidence.
Only the ordered return from the designated producer can enter accounting. -/
inductive JointActionSite (out : Finished LocalDecision.check) (e : Branch.Edge)
    (p : Primitives) {keys : SaplingGroth16.Keys} (security : FullLocalOpeningSecurity keys p e)
    (pool : Pool) (i : Nat) : ActionAuthorization.Occurrence → Plan → List AuxiliaryInputs → Prop
  | recorded {inventory} {slot : Nat} {site : LocalSite out.result} {ws}
    (same : out.result = e.result) :
    out.action = some inventory → inventory.val[slot]? = some site →
    site.source.pool = pool → site.source.job.txIndex = i →
    (original : site.source.Original e.result.prepared e.result.commitments.projection e.source.raw) →
    Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan →
    Extracted (input site.source site.plan) (security.action same site original).family p ws →
    JointActionSite out e p security pool i site.source site.plan ws

/-- Read back the designated producer's return and its Binding opening on
the same Original site and witness list. -/
theorem JointActionSite.certified {keys e p pool i source plan ws} {out : Finished LocalDecision.check}
    {security : FullLocalOpeningSecurity keys p e} (used : JointActionSite out e p security pool i source plan ws) :
    ∃ (same : out.result = e.result) (site : LocalSite out.result)
        (original : site.source.Original e.result.prepared e.result.commitments.projection e.source.raw)
        (extracted : Extracted (input site.source site.plan) (security.action same site original).family p ws),
      site.source = source ∧ site.plan = plan ∧
      ∃ zero, ((security.action same site original).residual ws extracted).bindingReturned zero := by
  cases used with
  | @recorded inventory slot site ws same returned atSite samePool sameOrdinal original verified extracted =>
    obtain ⟨zero, atZero⟩ := ((security.action same site original).residual ws extracted).binding verified.binding
    exact ⟨same, site, original, extracted, rfl, rfl, zero, atZero⟩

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
      JointActionSite out e p security pool ordinal source plan ws := by
  obtain ⟨inventory, returned, coverage, checked⟩ := full
  have atOut : out.result.commitments.projection.block.transactions[ordinal]? = some tx := same.symm ▸ atTx
  obtain ⟨previous, context⟩ := SaplingAuthorization.contextAt (done.source.fold parent) atOut
  have policy : pool.revision out.result.prepared.era = some .postNu63 := same.symm ▸ era.revision pool
  obtain ⟨site, member, samePool, sameOrdinal, _, modern⟩ :=
    inventory.atBundle done.source.preparation.binding atOut present policy (.inl coverage) context
  obtain ⟨slot, atSite⟩ := List.getElem?_of_mem member
  obtain ⟨originalOut, inputs, _, verified, _, _⟩ := checked site member
  have original : site.source.Original e.result.prepared e.result.commitments.projection e.source.raw :=
    same ▸ originalOut
  let selected := security.action same site original
  obtain ⟨support, linked⟩ := selected.linked
  obtain ⟨ws, extracted⟩ := linked.extract (site.formalPostNu63 modern) security.compatible selected.exclusions
  have net := inventoryBalance original inputs.toSourcePlanFields verified.binding
    Zcash.Primitives.Pallas.laws extracted.ordered (selected.residual ws extracted)
  obtain ⟨actualTx, actualBundle, hit, bundled, balance, _, _⟩ := original.projected
  rw [← original.block, sameOrdinal, atTx] at hit
  cases Option.some.inj hit
  rw [samePool, present] at bundled
  cases Option.some.inj bundled
  exact ⟨site.source, site.plan, ws,
    ⟨atTx, present, samePool, sameOrdinal, original, inputs, modern.symm ▸ extracted.ordered, balance.trans net⟩,
    .recorded (slot := slot) same returned atSite samePool sameOrdinal original verified extracted⟩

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
      (JointSaplingSite out keys e security.sapling) (JointActionSite out e primitives security)) := by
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
