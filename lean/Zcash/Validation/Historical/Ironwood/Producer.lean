import Zcash.Primitives.Ironwood.Deployment.Producer
import Zcash.Primitives.Ironwood.Deployment.Knowledge
import Zcash.Chain.Historical.Ironwood.LocalInstalled

namespace Zcash.Validation.Historical.Ironwood

open Zcash Zcash.Snark
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard.Statement.Ironwood

namespace LocalAuthorization.Site

variable {scope : MixedBlockValidation.Prepared}

/-- A producer designated for this original site, with its ordered rows and
exact emitted bytes. The verifier verdict does not establish producer
correspondence, but it does establish that these bytes pass the reader. -/
structure ProducerRun (site : LocalAuthorization.Site LocalDecision.check scope) where
  represented : Producer (params (input site.source site.plan))
  rows : let b := input site.source site.plan
    adaptiveActionStatementRawInstances (params b)
      (represented.runAt b (represented.family b).halo2Coins).inputs = b.columns (deployed b)
  bytes : let b := input site.source site.plan
    serializeProof (represented.runAt b (represented.family b).halo2Coins).toAlgebraicWfProof.proof.1 =
      b.proof.data.toList

abbrev ProducerRun.family {site : LocalAuthorization.Site LocalDecision.check scope}
    (run : ProducerRun site) : Family (input site.source site.plan) :=
  run.represented.family _

theorem supportedPostNu63 (site : LocalAuthorization.Site LocalDecision.check scope)
    (modern : site.source.revision = .postNu63) : Supported (input site.source site.plan) :=
  ((LocalDecision.check_postNu63_iff modern).mp site.ran).1

/-- Compatibility projection for opening consumers expecting `Matches`.
The site itself, not the producer certificate, establishes selected support. -/
theorem ProducerRun.matches {site : LocalAuthorization.Site LocalDecision.check scope}
    (run : ProducerRun site) (modern : site.source.revision = .postNu63) :
    Matches (site.supportedPostNu63 modern) run.family :=
  (Producer.Emits.ofAccepted (site.formalPostNu63 modern) run.rows run.bytes).toMatches
    (site.supportedPostNu63 modern)

/-- The actual local proof site has either one ordered return from its
represented program or the classified failure of that very program. -/
theorem producerAlternatives (site : LocalAuthorization.Site LocalDecision.check scope)
    (modern : site.source.revision = .postNu63) (run : ProducerRun site)
    {p : Primitives} (agree : Compatible p) :
    (∃ ws, Extracted (input site.source site.plan) run.family p ws) ∨ Failure run.family :=
  (run.matches modern).alternatives (site.formalPostNu63 modern) agree

/-- Witness-only specialization, conditional on relation, zero, IPA, root,
and semantic exclusions at this run's exact basis and coins. -/
theorem producerExtract (site : LocalAuthorization.Site LocalDecision.check scope)
    (modern : site.source.revision = .postNu63) (run : ProducerRun site)
    {p : Primitives} (agree : Compatible p) (events : Exclusions run.family) :
    ∃ ws, Extracted (input site.source site.plan) run.family p ws :=
  (run.matches modern).extract (site.formalPostNu63 modern) agree events

end LocalAuthorization.Site

namespace Finished.Source

variable {keys sha hash before raw receivedAt} {out : Finished LocalDecision.check}

/-- Physical selection, original transaction/plan and both signature roles,
indexed by the original covered-job ordinal in the returned finisher. -/
structure ProducerSite (out : Finished LocalDecision.check) (raw : ByteArray) (i : Nat) (job : Job)
    (site : LocalAuthorization.Site LocalDecision.check out.result.checked.scope) : Prop where
  returned : ∃ inventory, out.action = some inventory ∧ inventory.val[i]? = some site
  owner : site.source.job = job
  original : site.source.Original out.result.prepared out.result.commitments.projection raw
  inputs : ActionAuthorization.SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site.source site.plan
  verified : ActionAuthorization.Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan

/-- Recover the covered site at the original ordinal whether or not its
selected circuit is eligible for the producer reduction. -/
theorem producerSiteAt
    (source : out.Source .fullLocal keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt)
    (parent : StateInvariant before) {i : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[i]? = some job) :
    ∃ site, ProducerSite out raw i job site := by
  obtain ⟨inventory, site, returned, indexed, owner, signed, original, inputs, _, _⟩ :=
    source.fullActionAt parent atJob
  exact ⟨site, ⟨⟨inventory, returned, indexed⟩, owner, original, inputs, site.localVerification signed⟩⟩

/-- The failure alternative is attached to the same selected physical site,
not reported as validation failure or as an unclassified missing witness. -/
theorem producerAlternativesAt
    (source : out.Source .fullLocal keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt)
    (parent : StateInvariant before) {i : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[i]? = some job)
    (active : out.result.prepared.era.hasIronwood = true)
    (select : ∀ site, ProducerSite out raw i job site → site.ProducerRun)
    {p : Primitives} (agree : Compatible p) :
    ∃ (site : LocalAuthorization.Site LocalDecision.check out.result.checked.scope)
        (original : ProducerSite out raw i job site),
      (∃ ws, Extracted (input site.source site.plan) (select site original).family p ws) ∨
        Failure (select site original).family := by
  obtain ⟨site, original⟩ := source.producerSiteAt parent atJob
  exact ⟨site, original, site.producerAlternatives (site.postNu63_of_active active) (select site original) agree⟩

/-- Same accepted site and same return as the alternatives theorem, with all
five pointwise exclusions for the selected producer. -/
theorem producerExtractAt
    (source : out.Source .fullLocal keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt)
    (parent : StateInvariant before) {i : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[i]? = some job)
    (active : out.result.prepared.era.hasIronwood = true)
    (select : ∀ site, ProducerSite out raw i job site → site.ProducerRun)
    {p : Primitives} (agree : Compatible p)
    (events : ∀ site (original : ProducerSite out raw i job site), Exclusions (select site original).family) :
    ∃ (site : LocalAuthorization.Site LocalDecision.check out.result.checked.scope)
        (original : ProducerSite out raw i job site) (ws : List AuxiliaryInputs),
      Extracted (input site.source site.plan) (select site original).family p ws := by
  obtain ⟨site, original⟩ := source.producerSiteAt parent atJob
  obtain ⟨ws, extracted⟩ := site.producerExtract (site.postNu63_of_active active)
    (select site original) agree (events site original)
  exact ⟨site, original, ws, extracted⟩

end Finished.Source

end Zcash.Validation.Historical.Ironwood
