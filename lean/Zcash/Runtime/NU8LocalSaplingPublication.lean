module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8LocalSaplingProofs
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local
public import Zcash.Runtime.NU8PedersenHistorical

public section
namespace Zcash.Runtime.NU8LocalSapling

open Lean Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Validation.Historical
open NU8RedJubjub (productionAttempt productionValidators configuredHeader)

/-- The selected ordinary collector, whether serial or pooled. The same
    gate serves both and only residual Action packets reach the provider. -/
def collector (p : NU8Acceptance.Providers) (session : Nat) (log : IO.Ref (List (String × Json)))
    (observe : NU8RedJubjub.Observers) (trace : Trace) (keys : SaplingGroth16.Keys) :
    Economics.Candidate → MixedShielded.Plan → IO (Except Failure Answers) :=
  match p.workers with
  | none => NU8Acceptance.collectWith {NU8Acceptance.ordinaryEngines with
      bundles := run session none observe keys trace} p session log
  | some workers => fun c plan =>
      NU8Acceptance.schedule p session workers log c plan none (some (keys,observe,trace))

theorem collector_ordered {p session log observe trace keys c plan s r t}
    (ran : collector p session log observe trace keys c plan s = .ok (.ok r) t) :
    Collected keys session plan (MixedShielded.jobs plan).zipIdx r.shielded := by
  unfold collector at ran
  cases h : p.workers with
  | none =>
    simp only [h] at ran
    obtain ⟨_,_,_,_,_,evidence⟩ := (NU8RedJubjub.collectWith_reached ran).1 r rfl
    exact collected evidence
  | some width =>
    simp only [h,NU8Acceptance.schedule] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨pool,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,body,_⟩ := NU8RedJubjub.after_cleanup ran
    obtain ⟨_,_,_,_,_,evidence⟩ := (NU8RedJubjub.collectWith_reached body).1 r rfl
    exact collected (session := session) (pool := some pool) (keys := keys) (observe := observe) evidence

/-- The very backend that returned the ticket. This is proof readback, not
    execution of another validator or substitution of an alternate backend. -/
structure Entered (p : NU8Acceptance.Providers) (session : Nat) (keys : SaplingGroth16.Keys)
    (q : Scope) (out : Ready q) where
  backend : Backend IO
  log : IO.Ref (List (String × Json))
  observe : NU8RedJubjub.Observers
  trace : Trace
  header : backend.header = configuredHeader p.headerMode p.headerCommand p.headerDeadline session log
  hashes : backend.send = Digest.send Digest.sha
  build : backend.build = p.scripts.pq.identity
  collect : backend.collect = collector p session log observe trace keys
  returned : Returned (validateM backend q) (.ok out)

private theorem enteredResult {p session log observe trace keys aLog sLog} {b : Backend IO} {q out s t}
    (hashes : b.send = Digest.send Digest.sha)
    (build : b.build = p.scripts.pq.identity)
    (header : b.header = configuredHeader p.headerMode p.headerCommand p.headerDeadline session log)
    (collects : b.collect = collector p session log observe trace keys)
    (ran : (let selected := if p.localPedersen then
              ProtocolPedersen.withLocalTree b (NU8ProtocolPedersen.observe sLog) else b
            let selected := if p.localSinsemilla then
              ProtocolSinsemilla.withLocalTree selected (NU8ProtocolSinsemilla.observe aLog) else selected
            let run := validateM selected q
            if p.localPedersen then ProtocolPedersen.withProfile q run else run) s = .ok (.ok out) t) :
    Nonempty (Entered p session keys q out) := by
  let sapling := if p.localPedersen then ProtocolPedersen.withLocalTree b (NU8ProtocolPedersen.observe sLog) else b
  let selected := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree sapling
    (NU8ProtocolSinsemilla.observe aLog) else sapling
  change (if p.localPedersen then ProtocolPedersen.withProfile q (validateM selected q)
    else validateM selected q) s = .ok (.ok out) t at ran
  have succeeded : validateM selected q s = .ok (.ok out) t := by
    cases h : p.localPedersen with
    | false => simpa only [h,Bool.false_eq_true,↓reduceIte] using ran
    | true =>
      simp only [h,↓reduceIte,ProtocolPedersen.withProfile] at ran
      split at ran
      · exact ran
      · split at ran <;> cases ran
  have fields : selected.send = b.send ∧ selected.collect = b.collect ∧ selected.build = b.build ∧
      selected.header = b.header := by
    refine ⟨?_,?_,?_,?_⟩ <;> cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [selected,sapling,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl
  exact ⟨⟨selected,log,observe,trace,fields.2.2.2.trans header,fields.1.trans hashes,fields.2.2.1.trans build,
    fields.2.1.trans collects,⟨s,t,succeeded⟩⟩⟩

/-- Successful production attempts in `--local-sapling` mode entry-read
    the validator using the configured in-process checker. -/
theorem attempt_entered {p session traces q out s t} (localMode : p.localSapling = some keys)
    (returned : productionAttempt p session traces q s = .ok (.ok out) t) :
    Nonempty (Entered p session keys q out) := by
  unfold productionAttempt NU8Acceptance.attempt NU8Acceptance.attemptUsing at returned
  have compareOff : p.localRedJubjub = false := by
    cases mode : p.localRedJubjub with
    | false => rfl
    | true =>
      simp only [mode,localMode,Option.isSome,Bool.true_and,↓reduceIte] at returned
      cases returned
  simp only [compareOff,localMode,Option.isSome,Bool.false_and,Bool.false_eq_true,↓reduceIte] at returned
  obtain ⟨job,_,_,go⟩ := returned_bind returned
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,_,_,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨_,_,_,go⟩ := returned_bind go
        obtain ⟨log,_,_,go⟩ := returned_bind go
        obtain ⟨saplingOps,_,_,go⟩ := returned_bind go
        obtain ⟨localTrace,_,_,go⟩ := returned_bind go
        obtain ⟨actionOps,_,_,go⟩ := returned_bind go
        let observe : NU8RedJubjub.Observers :=
          ⟨fun rows => unless rows.isEmpty do saplingOps.modify (· ++ rows.toArray.map NU8RedJubjub.render),
           if p.localSinsemilla || p.redpallas.isSome then some (fun rows =>
             unless rows.isEmpty do actionOps.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩
        simp only [Bool.false_or,↓reduceIte] at go
        obtain ⟨result,_,ran,rest⟩ := returned_bind go
        cases localAction : p.localSinsemilla <;> cases pallas : p.redpallas <;>
          simp only [localAction,pallas,Bool.or_false,Bool.or_true,Bool.false_eq_true,↓reduceIte] at rest
        all_goals
          first
          | have noAction : p.localSinsemilla = false ∧ p.redpallas = none := ⟨localAction,pallas⟩
            clear noAction
          | obtain ⟨_,_,_,rest⟩ := returned_bind rest
            obtain ⟨_,_,_,rest⟩ := returned_bind rest
          replace rest := NU8RedJubjub.skipPure rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest -- read the local observations
          replace rest := NU8RedJubjub.skipPure rest
          cases result with
          | error f =>
            obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
            replace rest := NU8RedJubjub.skipPure rest
            obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
            cases rest
          | ok ready =>
            replace rest := NU8RedJubjub.skipPure rest
            obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
            cases rest
            simp only [id_eq] at ran
            refine enteredResult (p := p) (session := session) (log := log) (observe := observe)
              (trace := localTrace) (keys := keys) rfl rfl rfl ?_ (NU8RedJubjub.catch_success ran)
            unfold collector
            simp only [observe]
            cases p.workers <;> rfl
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

/-- The provider boundary contains only native residual receipt truth,
    never the shape of the native subset and never a Sapling verdict. -/
structure Residual (m : Acceptance.Meaning) (build : Authorization.PQ.Build) (plan : MixedShielded.Plan)
    (r : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build r.scripts r.old
  calls : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e → e.local? = none →
    j.pool ≠ .sapling → ∀ receipt : Authorization.Shielded.Receipt,
    receipt ∈ e.receipts → receipt.accepted = true → m.shielded.meaning j receipt.call
  binding : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e → j.pool ≠ .sapling →
    j.BindingFold m.group e
  encoding : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e → j.pool ≠ .sapling →
    MixedShielded.association j e = true → e.receipts.all Authorization.Shielded.Receipt.accepted = true →
    j.EphemeralMeaning
  recovery : Economics.truthful m.recovery r.recovery

private theorem saplingStructures {j : MixedShielded.Job} {group e} (pool : j.pool = .sapling) :
    j.BindingFold group e ∧ j.EphemeralMeaning := by
  cases j with
  | old r q => cases q <;> first | exact ⟨trivial,trivial⟩ | contradiction
  | modern j =>
    cases h : j.bundle with
    | sapling b => simp [MixedShielded.Job.BindingFold,MixedShielded.Job.KeyFold,MixedShielded.Job.EphemeralMeaning,h]
    | protocol b => cases hp : b.pool <;> simp [MixedShielded.Job.pool,h,hp] at pool

theorem Entered.installed {p session keys q out} (a : Entered p session keys q out) (m : Acceptance.Meaning)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before) (sha : m.sha = Digest.sha)
    (header : ∀ request owner, Returned (configuredHeader p.headerMode p.headerCommand p.headerDeadline
      session a.log request) (.result owner true) → m.equihash owner)
    (trees : ∀ (c : Economics.Candidate) (w : Work) (x : TreesAt), Returned (ShieldedState.Trees.run
      a.backend.sapling a.backend.action (saplingContext q a.backend.treeJob c)
      (actionContext q a.backend.treeJob c) w.effects.inputs) (.ok x) →
        ShieldedState.Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x)
    (truth : ∀ c plan r, Returned (a.backend.collect c plan) (.ok r) → Residual m a.backend.build plan r) :
    SaplingLocal.Installed keys m q out := by
  obtain ⟨s,t,ran⟩ := a.returned
  have hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job a.backend.send) := by
    rw [sha,a.hashes]
    exact Digest.truth Digest.sha q.input.job
  refine SaplingLocal.installedIO ran keys m prior hashes ?_ trees ?_
  · intro demand owner got
    exact header demand owner (a.header ▸ got)
  · intro c plan r got
    have boundary := truth c plan r got
    obtain ⟨_,_,executed⟩ := show Returned (collector p session a.log a.observe a.trace keys c plan) (.ok r) from
      a.collect ▸ got
    have ordered := collector_ordered executed
    refine ⟨boundary.transparent,?_,?_,?_,boundary.recovery⟩
    · intro i j e job reply native
      have other : j.pool ≠ .sapling := by
        intro sapling
        have indexed : (MixedShielded.jobs plan).zipIdx[i]? = some (j,i) := by
          simp [List.getElem?_zipIdx,job]
        obtain ⟨localEvidence,rfl,_⟩ := (ordered.at indexed reply) sapling
        cases native
      exact ⟨other,boundary.calls i j e job reply native other⟩
    · intro i j e job reply
      by_cases sapling : j.pool = .sapling
      · exact (saplingStructures sapling).1
      · exact boundary.binding i j e job reply sapling
    · intro i j e job reply associated accepted
      by_cases sapling : j.pool = .sapling
      · exact (saplingStructures (group := m.group) (e := e) sapling).2
      · exact boundary.encoding i j e job reply sapling associated accepted

/-- The same production validator used for submission and publication has
    entered the local collector on the original modern edge. -/
theorem modern_entered {old p traces memo book budget session q ok}
    (localMode : p.localSapling = some keys)
    (ran : Returned ((productionValidators old p traces memo book budget).modern session q) (.ok ok)) :
    Nonempty (Entered p session keys q ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold NU8RedJubjub.productionValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ book.current.generation + budget
  · simp only [cap,↓reduceIte] at ran; cases ran
  · simp only [cap,↓reduceIte] at ran
    obtain ⟨_,_,ran⟩ := NU8RedJubjub.default_tree ran
    exact attempt_entered (p := {p with sapling := p.sapling}) localMode ran

open Zcash.Chain.Historical Zcash.Runtime.Historical

inductive PublishedEdge (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys) (v : Validators IO)
    (c : Controller) (x : Zcash.Experimental.NU8.Selection.Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (returned : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      PublishedEdge p keys v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (returned : Returned (v.modern c.session (modernScope c x)) (.ok ok))
      (gate : Nonempty (Entered p c.session keys (modernScope c x) ok)) :
      PublishedEdge p keys v c x (extend c.active.image c.generation x.block.source ok)

/-- Read the actual newly published path, preserving its original retained
    cut, requests and physical generation. Each newly checked modern edge
    carries the producer consumed by `Entered.installed`. -/
theorem publication_entered {old p traces memo book budget key result s t}
    (localMode : p.localSapling = some keys)
    (ran : publishM (productionValidators old p traces memo book budget) book key s = .ok result t)
    (success : result.status = .published) :
    ∃ tip base next, nominate book = .ok tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Replayed (@install) (fun c x ok => PublishedEdge p keys
        (productionValidators old p traces memo book budget) c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next ∧
      result.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) ∧
      Matches result.book.current.active tip.path ∧ result.progress = (replacement book.current.active tip.path).length := by
  obtain ⟨tip,base,next,winning,owner,cut,replayed,installed,whole,count⟩ := publishIO ran success
  refine ⟨tip,base,next,winning,owner,cut,replayed.consequence ?_,installed,whole,count⟩
  intro c x ok edge
  generalize ok.image = reached at edge ⊢
  cases edge with
  | historical h lane checked => exact .historical h lane checked
  | modern h lane empty checked => exact .modern h lane empty checked (modern_entered localMode checked)

open SaplingLifecycle

/-- The selected non-Sapling laws for a returned modern attempt. These
apply only to the actual collector and tree exchanges of the original job. -/
structure Exchanges (m : Acceptance.Meaning) (p : NU8Acceptance.Providers) (keys : SaplingGroth16.Keys) : Prop where
  sha : m.sha = Digest.sha
  header : ∀ session q out (a : Entered p session keys q out) request owner,
    Returned (configuredHeader p.headerMode p.headerCommand p.headerDeadline session a.log request)
      (.result owner true) → m.equihash owner
  trees : ∀ session q out (a : Entered p session keys q out) (c : Economics.Candidate) (w : Work) (x : TreesAt),
    Returned (ShieldedState.Trees.run a.backend.sapling a.backend.action (saplingContext q a.backend.treeJob c)
      (actionContext q a.backend.treeJob c) w.effects.inputs) (.ok x) →
    ShieldedState.Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x
  collected : ∀ session q out (a : Entered p session keys q out) c plan r,
    Returned (a.backend.collect c plan) (.ok r) → Residual m a.backend.build plan r

theorem attempt_installed {m p session keys traces q out}
    (mode : p.localSapling = some keys) (laws : Exchanges m p keys)
    (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (ran : Returned (productionAttempt p session traces q) (.ok out)) :
    SaplingLocal.Installed keys m q out := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨entered⟩ := attempt_entered mode executed
  exact entered.installed m prior laws.sha (laws.header _ _ _ entered) (laws.trees _ _ _ entered)
    (laws.collected _ _ _ entered)

/-- Native tree exchanges, local Sapling authorization. The actual fork
validator supplies both the historical local receipt inventory and the
modern worker readback. The activation premise is only fidelity of the
selected embedded parent, not a result about its successor or any sibling. -/
theorem publication_localReplay {m old p keys traces book budget key result}
    (mode : p.localSapling = some keys) (external : p.localPedersen = false)
    (actions : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree)
    (historical : NU8PedersenHistorical.Providers m.sha old)
    (trees : NU8PedersenHistorical.ExternalTrees old keys)
    (laws : Exchanges (ProtocolPedersen.meaning m) p keys)
    (ran : Returned (publishM (productionValidators old p traces none book budget) book key) result)
    (success : result.status = .published)
    (activation : ∀ {c x} (out : Ready (modernScope c x)), route c.active.image = .ok .activation →
      Returned ((productionValidators old p traces none book budget).modern c.session (modernScope c x)) (.ok out) →
      Branch.RetainedLocal (Selection.primitives (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)))
        keys c.active.image.past →
      Fidelity (ProtocolPedersen.meaning (SaplingLocal.meaning keys m)) (embed c.active.image.past.state))
    (totals : ∀ t ∈ eligible book, SourceTotal t.path.image.past (t.path.image.recent.map RetainedCore.Edge.source)
      (score t))
    (rewound : ∀ tip base, nominate book = .ok tip →
      rewind book.current.session book.current.generation book.current.active (handles book.current.active tip.path) =
        .ok base → LocalReplay (SaplingLocal.meaning keys m) keys base.image) :
    ∃ tip, Greatest (roster book) tip ∧ nominate book = .ok tip ∧ key = ticket book tip ∧
      Matches result.book.current.active tip.path ∧
      LocalReplay (SaplingLocal.meaning keys m) keys result.book.current.active.image := by
  refine publishIO_localReplay ran success ⟨?_, activation⟩ ?_ totals rewound
  · intro session c x ok returned
    have readback := NU8PedersenHistorical.observedLocalExternal historical external mode trees returned
    simpa only [Selection.primitives, ProtocolPedersen.meaning, SaplingLocal.meaning, actions] using readback
  · intro session q out returned
    obtain ⟨entered⟩ := modern_entered mode returned
    exact installedPreserves (out := out) fun prior => entered.installed (ProtocolPedersen.meaning m) prior
      laws.sha (laws.header _ _ _ entered) (laws.trees _ _ _ entered) (laws.collected _ _ _ entered)

end Zcash.Runtime.NU8LocalSapling
