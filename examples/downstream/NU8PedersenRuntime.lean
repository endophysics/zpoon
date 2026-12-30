module

import Zcash.Runtime.NU8PedersenPublication
import Zcash.Runtime.NU8LocalSaplingPublication
import all Zcash.Validation.Historical.SaplingTreeStaged
meta import Zcash.Runtime.NU8PedersenPublication

open Zcash.Experimental.NU8 Acceptance Selection Authorization
open Zcash.Runtime Zcash.Primitives

private def model (m : Meaning) : Meaning :=
  {RedJubjub.meaning (RedPallas.meaning m) with
    pedersen := Pedersen.Protocol.tree, sinsemilla := Sinsemilla.tree}

example (m : Meaning) :
    let selected := ProtocolPedersen.meaning (NU8PedersenPublication.meaning m)
    selected.sha = m.sha ∧ selected.group = Pallas.group ∧
    selected.sinsemilla = Sinsemilla.tree ∧ selected.pedersen = Pedersen.Protocol.tree ∧
    selected.shielded.actionSignature = (RedPallas.primitives m.shielded).actionSignature ∧
    selected.shielded.saplingBinding = (RedJubjub.primitives m.shielded).saplingBinding :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Use the configured verifier and build alone (even for an empty PQ schedule).
-- Only proofs, transparent calls and recovery remain at collection.
example {m p session traces q out} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out))
    (prior : Fidelity (model m) q.before)
    (sha : m.sha = Digest.sha)
    (selected : PQ.Refines m.transparent.pq p.scripts.pq.identity m.transparent.bonsai m.sha)
    (header : NU8RedJubjub.HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline)
    (other : ∀ q (out : Ready q) (a : NU8RedJubjub.Admitted q out), NU8RedJubjub.Modes p session a →
      NU8PedersenPublication.Residual m p a) :
    Source (model m) q out.after := by
  obtain ⟨_,_,executed⟩ := ran
  have checked := NU8PedersenPublication.attempt_checked sapling action jubjub executed
  exact (checked.installed prior ⟨sha,selected,header,other⟩).source

example {p session q out} (checked : NU8PedersenPublication.Checked p session q out) :
    ∃ a : NU8RedJubjub.Admitted q out, a.backend.build = p.scripts.pq.identity ∧
      Returned (NU8RedJubjub.configuredHeader p.headerMode p.headerCommand p.headerDeadline session a.log
        (Header.request q a.candidate.prepared.block)) a.reply ∧
      Returned (NU8RedJubjub.configuredCollect p session a.log a.observer a.candidate a.work.plan)
        (.ok a.answers) := by
  obtain ⟨a,actual⟩ := checked.observed
  exact ⟨a,actual.build,actual.header_returned,actual.collector.2⟩

-- Changing only the command cannot relabel the actual invocation.
example {p session q out command} {a : NU8RedJubjub.Admitted q out}
    (actual : NU8RedJubjub.Modes p session a) (different : command ≠ p.headerCommand) :
    ¬ NU8RedJubjub.Modes {p with headerCommand := command} session a :=
  fun foreign => different (foreign.headerCommand.symm.trans actual.headerCommand)

-- Even a successful invocation under the changed command needs its own law.
example {p : NU8Acceptance.Providers} {session q out valid command owner} {a : NU8RedJubjub.Admitted q out}
    (foreign : NU8RedJubjub.Modes {p with headerCommand := command} session a)
    (_original : NU8RedJubjub.HeaderLaw valid p.headerMode p.headerCommand p.headerDeadline)
    (selected : NU8RedJubjub.HeaderLaw valid p.headerMode command p.headerDeadline)
    (positive : a.reply = .result owner true) : valid owner := by
  fail_if_success exact foreign.header_sound _original owner positive
  exact foreign.header_sound selected owner positive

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
    (providers : NU8PedersenPublication.Providers m p book.current.session)
    (historical : NU8PedersenHistorical.Providers m.sha old) (comparison : p.localSapling = none)
    (rootAuthorized : ProtocolPedersen.HistoricalSource pr root)
    (deployment : ∃ a, Deployment.Admissible root.state.profile a ∧ root.state.height < a)
    (rootProfile : Zcash.Validation.Historical.ConcretePedersen.checkProfile root.state.profile = true)
    (registry : ∀ tip ∈ eligible book, Certified (model m) root tip.path.image)
    (retained : ∀ tip base, winner book = some tip →
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Certified (model m) root base.image)
    (ran : Returned
      (publishM (NU8RedJubjub.productionValidators old p traces (some memo) book budget) book key) out)
    (success : out.status = .published)
    (history : ProtocolPedersen.HistoricalResidual pr root out.book.current.active.image) :
    let image := out.book.current.active.image
    ∃ tip, Greatest (roster book) tip ∧ key = ticket book tip ∧ Matches out.book.current.active tip.path ∧
      ProtocolPedersen.HistoricalSource (ProtocolPedersen.withoutSaplingAppend pr) image.past ∧
      ∃ xs, Chain (model m) (embed image.past.state) xs image.phase.view ∧
        xs.map Occurrence.request = image.recent.map (fun e => scope e.before.view e.issued e.source) := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,best,owner,matched,published⟩ := NU8PedersenPublication.publication_source
    sapling action jubjub providers historical comparison rootAuthorized deployment rootProfile
    registry retained executed success history
  exact ⟨tip,best,owner,matched,published.authorized,published.chain⟩

/-- The installed result of the configured local worker retains the actual
local inventory at its original generation. The old comparison signature
mode and native Sapling receipt laws are not premises. -/
example {p session keys traces m} {c : RetainedCore.Controller} {x : RetainedCore.Input}
    {out : Ready (scope c.active.state.view c.generation x)}
    (mode : p.localSapling = some keys) (sha : m.sha = Digest.sha)
    (header : NU8RedJubjub.HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline)
    (trees : NU8LocalSapling.ConfiguredTrees m p) (residual : NU8LocalSapling.CollectorLaw m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) c.active.state.view)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces
      (scope c.active.state.view c.generation x)) (.ok out)) :
    ∃ e, (RetainedCore.install out).active.records.head? = some e ∧
      e.before = c.active.state ∧ e.source = x ∧ e.issued = c.generation ∧
      e.checked.localSapling = out.localSapling ∧ e.after.view = out.after := by
  obtain ⟨e,head,parent,source,generation,inventory,after,_⟩ :=
    SaplingLocal.installedEdge
      (NU8LocalSapling.attempt_installed mode (.ofConfigured sha header trees residual) prior ran)
  exact ⟨e,head,parent,source,generation,inventory,after⟩

-- With both local tree exchanges selected, no external compression law is needed.
example {p session keys traces m q out}
    (mode : p.localSapling = some keys) (sapling : p.localPedersen = true) (action : p.localSinsemilla = true)
    (pedersen : m.pedersen = Pedersen.Protocol.tree) (sinsemilla : m.sinsemilla = Sinsemilla.tree)
    (sha : m.sha = Digest.sha)
    (header : NU8RedJubjub.HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline)
    (residual : NU8LocalSapling.CollectorLaw m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out)) :
    SaplingLocal.Installed keys m q out := by
  refine NU8LocalSapling.attempt_installed mode (.ofConfigured sha header ?_ residual) prior ran
  exact ⟨fun native => Bool.noConfusion (sapling.symm.trans native),fun _ => pedersen,
    fun native => Bool.noConfusion (action.symm.trans native),fun _ => sinsemilla⟩

section OffPath

open Zcash.Validation.Historical SaplingTreeStaged
open Zcash.Pools.Sapling.NoteTree (Node uncommitted)

/-- Change only the append path; every required reply still echoes the request. -/
private def changeAppend [Monad m]
    (send : SaplingTreeStaged.Request → m (Except Error (List Reply))) (replacement : Node) :
    SaplingTreeStaged.Request → m (Except Error (List Reply)) := fun req =>
  match req.call.role with
  | .append _ => pure (.ok [⟨req,replacement⟩])
  | _ => send req

private def singleRound (site : Site) : Program Node :=
  .call {role := site, level := ⟨0,by decide⟩, left := uncommitted, right := uncommitted} .done

-- Identical on the reached parent round, but a separately supplied append
-- can accept a different node. Association alone cannot separate the two.
example (context : Context) (fits : context.job < 2 ^ 64) (original replacement : Node)
    (different : replacement ≠ original) :
    let send : SaplingTreeStaged.Request → Except Error (List Reply) := fun req => .ok [⟨req,original⟩]
    let changed := changeAppend (m := Id) send replacement
    run (m := Id) changed context (singleRound (.parent 0)) = .ok original ∧
    run (m := Id) send context (singleRound (.append 0)) = .ok original ∧
    run (m := Id) changed context (singleRound (.append 0)) = .ok replacement ∧
    ¬ ∃ node, run (m := Id) changed context (singleRound (.append 0)) = .ok node ∧
      run (m := Id) send context (singleRound (.append 0)) = .ok node := by
  obtain ⟨fuel,positive⟩ : ∃ f, maxRounds = f + 1 := ⟨maxRounds - 1,by decide⟩
  have position : 0 < Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth := by decide
  simp [run,positive,TreeRounds.run,resolve,checkRequest,checkReply,singleRound,
    changeAppend,Site.position,fits,position,pure,bind,Except.bind,-Nat.reducePow]
  exact fun _ first second => different ((Except.ok.inj first).trans (Except.ok.inj second).symm)

-- Even if the worker's reached path is unaffected, a modified exchange
-- behind the same configuration and log cannot be its readback.
example {p session keys q out} (a : NU8LocalSapling.Entered p session keys q out)
    (probe : SaplingTreeStaged.Request) (pos : Nat) (append : probe.call.role = .append pos) (replacement : Node)
    (different : (pure (.ok [⟨probe,replacement⟩]) : IO _) ≠ a.backend.sapling probe) :
    ¬ ∃ b : NU8LocalSapling.Entered p session keys q out,
      b.saplingLog = a.saplingLog ∧ b.backend.sapling = changeAppend a.backend.sapling replacement := by
  rintro ⟨b,log,changed⟩
  have same : b.backend.sapling = a.backend.sapling := b.sapling.trans (log ▸ a.sapling.symm)
  apply different
  simpa only [changeAppend,append] using congrFun (changed.symm.trans same) probe

end OffPath
