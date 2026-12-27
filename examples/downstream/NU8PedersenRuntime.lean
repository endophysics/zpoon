module

import Zcash.Runtime.NU8PedersenPublication
meta import Zcash.Runtime.NU8PedersenPublication

open Zcash.Experimental.NU8 Acceptance Selection Authorization
open Zcash.Runtime Zcash.Primitives

private def model (m : Meaning) : Meaning :=
  {RedJubjub.meaning m with pedersen := Pedersen.Protocol.tree, sinsemilla := Sinsemilla.tree}

example (m : Meaning) :
    (NU8PedersenPublication.meaning m).sha = m.sha ∧
    (NU8PedersenPublication.meaning m).sinsemilla = Sinsemilla.tree ∧
    (ProtocolPedersen.meaning (NU8PedersenPublication.meaning m)).pedersen = Pedersen.Protocol.tree :=
  ⟨rfl,rfl,rfl⟩

-- Use the configured build alone, including when there are no PQ records.
-- The other assumptions are indexed by the selected session's real collector.
example {m p session q out} (checked : NU8PedersenPublication.Checked p session q out)
    (prior : Fidelity (model m) q.before)
    (sha : m.sha = Digest.sha)
    (selected : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha)
    (other : ∀ a : NU8RedJubjub.Admitted q out, NU8RedJubjub.Modes p session a →
      NU8PedersenPublication.Residual m p a) :
    Source (model m) q out.after :=
  (checked.installed prior sha selected other).source

example {p session q out} (checked : NU8PedersenPublication.Checked p session q out) :
    ∃ a : NU8RedJubjub.Admitted q out, a.backend.build = p.scripts.pq.identity ∧
      ∃ log, Returned (NU8RedJubjub.configuredCollect p session log a.observer a.candidate a.work.plan)
        (.ok a.answers) := by
  obtain ⟨a,actual⟩ := checked.observed
  obtain ⟨log,_,returned⟩ := actual.collector
  exact ⟨a,actual.build,log,returned⟩

example {old p traces memo book budget key out} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Returned (publishM (NU8RedJubjub.productionValidators old p traces memo book budget) book key) out)
    (success : out.status = .published) :
    ∃ tip base next, winner book = some tip ∧ key = ticket book tip ∧ Matches out.book.current.active tip.path ∧
      Replayed (@install) (fun c x ok => NU8PedersenPublication.PublishedEdge p
        (NU8RedJubjub.productionValidators old p traces memo book budget) c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,_,best,owner,_,fresh,_,matched,_⟩ :=
    NU8PedersenPublication.publication_checked sapling action jubjub executed success
  exact ⟨tip,base,next,best,owner,matched,fresh⟩

/-- At the public IO boundary, the same source-certified image that the
production selector publishes—not an `Id` simulation—has the winning work. -/
example {m pr root old p traces memo book budget key out} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (sem : NU8PedersenPublication.ReplaySemantics m p
      (NU8RedJubjub.productionValidators old p traces memo book budget) book.current.session)
    (authority : ProtocolPedersen.HistoricalAuthority (NU8PedersenPublication.meaning m) pr root)
    (registry : ∀ tip ∈ eligible book, Certified (model m) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Certified (model m) root base.image)
    (ran : Returned (publishM (NU8RedJubjub.productionValidators old p traces memo book budget) book key) out)
    (success : out.status = .published)
    (history : ProtocolPedersen.HistoricalResidual pr root out.book.current.active.image) :
    let image := out.book.current.active.image
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches out.book.current.active tip.path ∧
      ProtocolPedersen.HistoricalSource (ProtocolPedersen.withoutSaplingAppend pr) image.past ∧
      ∃ xs, Chain (model m) (embed image.past.state) xs image.phase.view ∧
        xs.map Occurrence.request = image.recent.map (fun e => scope e.before.view e.issued e.source) := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,best,owner,matched,published⟩ := NU8PedersenPublication.publication_source
    sapling action jubjub sem authority registry retained executed success history
  exact ⟨tip,best,owner,matched,published.authorized,published.chain⟩
