-- Proof-only leaf for the concrete historical Action checker.
import Zcash.Primitives.Blake2b256.Proofs
import Zcash.Runtime.Historical.MonetaryPublication
import Zcash.Runtime.NU8MonetaryHistoricalTransport
import Zcash.Experimental.NU8.Monetary.PublicationSelection

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance Monetary
open Zcash.Runtime.NU8BatchPublication
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch (Checked Edge Observed recorded)
open Zcash.Chain.Historical.Monetary
open Zcash.Runtime.Historical
open Zcash.Pools.Orchard.Statement (Primitives)

abbrev HistoricalDomain {m p} (b : Boundary m p) (v : Selection.Validators IO)
    (sources : List Selection.Request) : Prop :=
  ∀ {c : Selection.Controller} {x : Selection.Request} {edges live}, x ∈ sources →
    b.Prefix c.active.image.past edges live → ∀ {ok : Checked (Selection.historicalParent c) x.block},
    Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok) → FrozenDomain (recorded ok)

structure HistoricalOffer (m : Meaning) (p : Primitives) (edge : Edge) where
  observed : CutObservation (Selection.primitives m) edge
  family : SelectedFamily (Selection.primitives m) p edge

abbrev HistoricalReader (m : Meaning) (p : Primitives) (v : Selection.Validators IO) (sources : List Selection.Request) :=
  ∀ {c : Selection.Controller} {x : Selection.Request} {ok : Checked (Selection.historicalParent c) x.block},
    x ∈ sources → Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok) →
    StateInvariant (recorded ok).before → ReplayDomain (recorded ok) →
    HistoricalOffer m p (recorded ok)

/-- The arithmetic premises concern the readback's one witness family. The
caller does not supply an observation, an authorized family, or a transition. -/
abbrev HistoricalOfferLaws {m p} (b : Boundary m p) (v : Selection.Validators IO) {sources}
    (domain : HistoricalDomain b v sources) (read : HistoricalReader m p v sources) : Prop :=
  ∀ {c : Selection.Controller} {x : Selection.Request} {edges live} (member : x ∈ sources)
    (prior : b.Prefix c.active.image.past edges live)
    (ok : Checked (Selection.historicalParent c) x.block)
    (seen : Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok)),
    HistoricalOpeningRequirements b prior (read member seen prior.stateInvariant (domain member prior seen).toReplayDomain).family

theorem HistoricalOfferLaws.historical {m p v sources} {b : Boundary m p}
    {domain : HistoricalDomain b v sources} {read : HistoricalReader m p v sources}
    (h : HistoricalOfferLaws b v domain read)
    {c : Selection.Controller} {x : Selection.Request} {edges live} (member : x ∈ sources)
    (prior : b.Prefix c.active.image.past edges live)
    (ok : Checked (Selection.historicalParent c) x.block)
    (seen : Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok)) :
    HistoricalOpenRule b prior (recorded ok) :=
  ⟨(read member seen prior.stateInvariant (domain member prior seen).toReplayDomain).observed,domain member prior seen,
    _,h member prior ok seen⟩

/-- Native historical authorization at the actual tree/transport configuration.
The laws interpret only exchanges of the backend created by that worker. -/
abbrev NativeHistoricalExchanges (m : Meaning) (providers : NU8Acceptance.Providers) (i : Invocation) : Prop :=
  ∀ action sapling, BranchProbe.NativeIOExchanges (Selection.primitives m)
    {i.old with localSapling := providers.localSapling}
    (NU8LocalAction.historicalTrees i.memo providers.localPedersen action sapling)

abbrev NativeHistoricalExtraction (m : Meaning) (p : Primitives) (v : Selection.Validators IO)
    (sources : List Selection.Request) :=
  ∀ {c : Selection.Controller} {x : Selection.Request} {ok : Checked (Selection.historicalParent c) x.block},
    x ∈ sources → Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok) →
    NativeOpeningSecurity (Selection.primitives m) p (recorded ok)

theorem nativeHistoricalObserved {m : Meaning} {providers : NU8Acceptance.Providers} {i : Invocation} {book : Selection.Book}
    {session c x} {ok : Checked c x}
    (exchanges : NativeHistoricalExchanges m providers i)
    (seen : Returned ((nativeSelectionValidators i providers book).historical session c x) (.ok ok)) :
    Observed m.sha (Selection.primitives m).blake m.sinsemilla m.pedersen (recorded ok) := by
  obtain ⟨a,s,returned⟩ := nativeHistoricalEntered seen
  exact BranchProbe.attemptWith_native_observed (exchanges a s) returned

noncomputable def nativeHistoricalReader {m p providers i book sources}
    (exchanges : NativeHistoricalExchanges m providers i)
    (extract : NativeHistoricalExtraction m p (nativeSelectionValidators i providers book) sources) :
    HistoricalReader m p (nativeSelectionValidators i providers book) sources :=
  fun member seen parent _ =>
    let actual := nativeHistoricalObserved exchanges seen
    let used := Classical.choice (authorizedFamily_of_native actual parent (extract member seen))
    ⟨.native actual,⟨_,_,used⟩⟩

theorem nativeHistoricalReader_selected {m p providers i book sources} {c : Selection.Controller} {x : Selection.Request}
    {ok : Checked (Selection.historicalParent c) x.block}
    (exchanges : NativeHistoricalExchanges m providers i) (extract : NativeHistoricalExtraction m p (nativeSelectionValidators i providers book) sources)
    (member : x ∈ sources) (seen : Returned ((nativeSelectionValidators i providers book).historical c.session (Selection.historicalParent c) x.block)
      (.ok ok)) (parent domain) :
    NativeSelected (extract member seen) (nativeHistoricalReader exchanges extract member seen parent domain).family :=
  ⟨nativeHistoricalObserved exchanges seen,_,rfl⟩

abbrev JointHistoricalExtraction (keys : SaplingGroth16.Keys) (p : Primitives) (v : Selection.Validators IO)
    (sources : List Selection.Request) :=
  ∀ {c : Selection.Controller} {x : Selection.Request} {ok : Checked (Selection.historicalParent c) x.block},
    x ∈ sources → Returned (v.historical c.session (Selection.historicalParent c) x.block) (.ok ok) →
    FullLocalOpeningSecurity keys p (recorded ok)

/-- The local inventories are projections of the actual checked result,
not another `Finished` merely agreeing on the ledger state. -/
structure JointHistoricalReturn (m : Meaning) (keys : SaplingGroth16.Keys)
    {c x} (ok : Checked c x) where
  out : Finished LocalDecision.check
  same : out.result = ok.result
  sapling : ok.localAuthorization = same ▸ out.sapling
  action : ok.localAction = same ▸ out.action.map (⟨LocalDecision.check, ·⟩)
  completed : out.Completed .fullLocal (some keys) (Selection.primitives m).sha (Selection.primitives m).blake
    (Selection.primitives m).sinsemilla (Selection.primitives m).pedersen c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt
  full : out.FullActions x.source.raw (some keys)

theorem jointHistoricalObserved {providers : NU8Acceptance.Providers} {check : NU8Acceptance.ActionCheck} {m : Meaning}
    {i : Invocation} {book : Selection.Book} {keys session c x} {ok : Checked c x}
    (laws : NU8LocalAction.PublicationLaws i.old providers check m i.memo)
    (checker : check = LocalDecision.check)
    (configured : providers.localSapling = some keys)
    (seen : Returned ((jointSelectionValidators i providers check book).historical session c x) (.ok ok))
    (parent : StateInvariant c.active.state) :
    Nonempty (JointHistoricalReturn (NU8LocalAction.selectedMeaning providers check m) keys ok) := by
  subst check
  obtain ⟨a,s,returned⟩ := jointHistoricalEntered seen
  obtain ⟨out,same,sapling,action,done,_⟩ := BranchProbe.attemptWithLocalAction_completed (laws.historical a s) returned
  change out.Completed .fullLocal providers.localSapling _ _ _ _ _ _ _ at done
  rw [configured] at done
  exact ⟨⟨out,same,sapling,action,done,done.source.authorizedActions parent⟩⟩

private theorem concreteHistoricalHash (m : Meaning) :
    (Selection.primitives m).blake = Zcash.Primitives.Blake2b256.hash := by
  funext p bytes
  exact (Zcash.Primitives.Blake2b256.hash_eq_model p bytes).symm

noncomputable def jointHistoricalReader {m p} {providers : NU8Acceptance.Providers} {i : Invocation}
    {check : NU8Acceptance.ActionCheck} {book : Selection.Book} {keys sources}
    (laws : NU8LocalAction.PublicationLaws i.old providers check m i.memo)
    (checker : check = LocalDecision.check)
    (configured : providers.localSapling = some keys)
    (extract : JointHistoricalExtraction keys p (jointSelectionValidators i providers check book) sources) :
    HistoricalReader (NU8LocalAction.selectedMeaning providers check m) p (jointSelectionValidators i providers check book) sources :=
  fun member seen parent domain =>
    let actual := Classical.choice (jointHistoricalObserved laws checker configured seen parent)
    let used := Classical.choice (authorizedFamily_of_fullLocal (p := Selection.primitives _) actual.same
      actual.completed actual.full parent (concreteHistoricalHash _) domain.era (extract member seen))
    ⟨.localProofs (check := LocalDecision.check) (mode := .fullLocal) (keys := some keys)
      ⟨actual.out,actual.same,actual.completed⟩,⟨_,_,used⟩⟩

/-- Each packed family names the same local inventories that were retained
in `ok`, including their original proof and signing sites. -/
theorem jointHistoricalReader_selected {m p} {providers : NU8Acceptance.Providers} {i : Invocation}
    {check : NU8Acceptance.ActionCheck} {book : Selection.Book} {keys sources} {c : Selection.Controller} {x : Selection.Request}
    {ok : Checked (Selection.historicalParent c) x.block}
    (laws : NU8LocalAction.PublicationLaws i.old providers check m i.memo)
    (checker : check = LocalDecision.check)
    (configured : providers.localSapling = some keys)
    (extract : JointHistoricalExtraction keys p (jointSelectionValidators i providers check book) sources)
    (member : x ∈ sources)
    (seen : Returned ((jointSelectionValidators i providers check book).historical c.session (Selection.historicalParent c) x.block)
      (.ok ok)) (parent domain) :
    ∃ actual : JointHistoricalReturn (NU8LocalAction.selectedMeaning providers check m) keys ok,
      ∃ authorized : AuthorizedFamily (recorded ok) Zcash.Primitives.Pallas.group p
          (Selection.primitives (NU8LocalAction.selectedMeaning providers check m)).blake
          (JointSaplingSite actual.out keys (recorded ok) (extract member seen).sapling)
          (JointActionSite actual.out (recorded ok) p (extract member seen)),
        (jointHistoricalReader laws checker configured extract member seen parent domain).family = ⟨_,_,authorized⟩ := by
  let actual := Classical.choice (jointHistoricalObserved laws checker configured seen parent)
  exact ⟨actual,_,rfl⟩

end Zcash.Runtime.NU8MonetaryPublication
