module

import all Zcash.Runtime.NU8Acceptance
public import Zcash.Experimental.NU8.Acceptance.ProtocolEquihashProofs
public import Zcash.Runtime.NU8PedersenPublication
public import Zcash.Chain.Historical.ConcreteEquihashProofs
import Zcash.Primitives.Sinsemilla.EmptyRoot

public section

namespace Zcash.Runtime.NU8EquihashPublication

open Zcash.Experimental.NU8 Acceptance Selection Authorization
open Zcash.Chain.Historical
open NU8RedJubjub (Admitted Modes productionAttempt productionValidators)

abbrev combined (m : Meaning) := NU8PedersenPublication.meaning (ProtocolEquihash.meaning m)
abbrev model (m : Meaning) := ProtocolPedersen.meaning (combined m)

/-- In strict comparison, a successful reply already includes native agreement;
this theorem never treats a native refusal as a negative solution verdict. -/
theorem header_law {mode : NU8Acceptance.HeaderMode} (isLocal : mode = .lean ∨ mode = .comparison)
    (command : Array String) (deadline : IO.Ref Nat) :
    NU8RedJubjub.HeaderLaw ProtocolEquihash.Valid mode command deadline := by
  intro session log request ran
  rcases isLocal with rfl | rfl
  · exact (ProtocolEquihash.exchange_io_sound ran).2
  · unfold NU8RedJubjub.configuredHeader NU8Acceptance.headerExchange at ran
    exact (ProtocolEquihash.compare_io_sound ran).2

/-- The selected SHA and PQ implementation and reached nonlocal calls are
still independent premises. No hidden premise asserts header truth. -/
structure Providers (m : Meaning) (p : NU8Acceptance.Providers) (session : Nat) : Prop where
  localMode : p.headerMode = .lean ∨ p.headerMode = .comparison
  sha : m.sha = Digest.sha
  build : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha
  collected : ∀ q (out : Ready q) (a : Admitted q out), Modes p session a →
    NU8PedersenPublication.Residual m p a

private theorem Providers.realizes {m p session} (res : Providers m p session) :
    NU8PedersenPublication.Providers (ProtocolEquihash.meaning m) p session :=
  ⟨res.sha,res.build,header_law res.localMode _ _,fun q out a chosen =>
    let h := res.collected q out a chosen
    ⟨h.legacy,h.historical,h.pq,h.shielded,h.recovery⟩⟩

/-- The success of the real serial or parallel attempt installs the full
source interpretation, with the local signature and tree claims preserved. -/
theorem attempt_installed {m p session traces q out} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p session) (prior : Fidelity (model m) q.before)
    (ran : Returned (productionAttempt p session traces q) (.ok out)) :
    ProtocolPedersen.Installed (combined m) q out.after := by
  obtain ⟨_,_,executed⟩ := ran
  exact (NU8PedersenPublication.attempt_checked sapling action jubjub executed).installed prior providers.realizes

/-- A real publication revalidates the private replacement suffix, and its
winner is ranked by independently sourced compact work, not the local Boolean. -/
theorem publication_certified {m root old p traces memo book budget key result}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p book.current.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (registry : ∀ tip ∈ eligible book, Certified (model m) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base → Certified (model m) root base.image)
    (ran : Returned (publishM (productionValidators old p traces (some memo) book budget) book key) result)
    (success : result.status = .published) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      Certified (model m) root result.book.current.active.image := by
  obtain ⟨_,_,executed⟩ := ran
  exact NU8PedersenPublication.publication_certified sapling action jubjub providers.realizes
    historical comparison registry retained executed success

/-- Mixed activation history: native historical authorization is scoped to
that prefix. The post-activation chain uses concrete Equihash, including on
fresh private replay, and keeps each stored original scope and generation. -/
theorem publication_source {m pr root old p traces memo book budget key result}
    (sapling : p.localPedersen = true) (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (providers : Providers m p book.current.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (rootAuthorized : ProtocolPedersen.HistoricalSource pr root)
    (deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a)
    (rootProfile : Zcash.Validation.Historical.ConcretePedersen.checkProfile root.state.profile = true)
    (registry : ∀ tip ∈ eligible book, Certified (model m) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base → Certified (model m) root base.image)
    (ran : Returned (publishM (productionValidators old p traces (some memo) book budget) book key) result)
    (success : result.status = .published)
    (authorization : ProtocolPedersen.HistoricalResidual pr root result.book.current.active.image) :
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      ProtocolPedersen.Across (combined m) (ProtocolPedersen.withoutSaplingAppend pr) root
        result.book.current.active.image := by
  obtain ⟨_,_,executed⟩ := ran
  exact NU8PedersenPublication.publication_source sapling action jubjub providers.realizes
    historical comparison rootAuthorized deployment rootProfile registry retained executed success authorization

open Zcash.Validation.Historical.ConcreteEquihash in
/-- A separately locally checked historical prefix can be supplied from the
existing genesis/branch route. Preserve the exact activation parent: this is
not a claim that the ordinary NU8 prefix worker used that historical mode. -/
theorem local_historical_prefix {m pr root i sha hash sinsemilla pedersen edges profile raw block receipt state}
    (modern : Certified (model m) root i)
    (base : Zcash.Validation.Historical.ConcretePedersen.checkProfile i.past.state.profile = true)
    (origin : initializeRaw profile raw block receipt = .ok state)
    (projection : Zcash.Primitives.Historical.FaithfulBlockProjection pr raw block)
    (header : HeaderResidual pr (Zcash.Validation.Historical.genesisNativeContext raw profile block) receipt)
    (path : Branch.Forward sha hash sinsemilla pedersen ⟨state,[]⟩ edges i.past)
    (execution : Branch.BranchHistory sha hash sinsemilla pedersen ⟨state,[]⟩)
    (checks : ∀ e ∈ edges, Branch.EquihashChecked e ∧ Branch.EquihashResidual pr e) :
    Branch.FullSource (realized pr) i.past ∧
      ∃ xs, Chain (model m) (embed i.past.state) xs i.phase.view ∧
        xs.map Occurrence.request = i.recent.map (fun e => scope e.before.view e.issued e.source) :=
  by
    refine ⟨path.localEquihashHistory execution (Branch.localEquihashGenesis origin projection header) checks,?_⟩
    by_cases active : i.recent = []
    · refine ⟨[],?_,by rw [active]; rfl⟩
      simp only [Selection.Image.phase,active,RetainedCore.Phase.view]
      exact .origin
    · obtain ⟨cut,configured⟩ := modern.cut active
      have initial := (Zcash.Validation.Historical.ConcretePedersen.profile_iff _).mp base
      exact accept_history_of_fidelity
        (embedding_fidelity modern.past cut configured initial Zcash.Primitives.Sinsemilla.initialRoot) modern.suffix

end Zcash.Runtime.NU8EquihashPublication
