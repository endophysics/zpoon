module

import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Experimental.NU8.Resources.Opening
public import Zcash.Experimental.NU8.Resources.TreeRoute
public import Zcash.Experimental.NU8.Resources.HistoryRoute

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Attempt
open Acceptance ShieldedState Zcash.Primitives Zcash.Validation.Historical

/-- Source projections are only required for a reached cut. In particular
`none` is admissible on a failed resolver. No plan, acceptance, cost, or
primitive success is required on a failing prefix. -/
structure Domain (m : Meaning) (b : Backend Id) (q : Scope) (source : Option Policy.Prepared) : Prop where
  send : b.send = Digest.send m.sha
  projection : ∀ c, Economics.staged (Digest.send m.sha) q = .ok c → source = some c.prepared
  association : ∀ c p a, Economics.staged (Digest.send m.sha) q = .ok c →
    MixedShielded.prepare c.prepared = .ok p → b.collect c p = Except.ok a → Aligned p a
  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling
  action : NoteTreeStaged.Truthful m.sinsemilla b.action

/-- On a coherent independent source interpretation the projection premise
is discharged by construction and determinism, not a candidate supplied
by the caller of `validateM`. -/
theorem source_projection {m q x} (source : PreparedSource m q x) :
    ∀ c, Economics.staged (Digest.send m.sha) q = .ok c →
      some (x.view q) = some c.prepared := by
  obtain ⟨expected,_,staged,demand⟩ := source.complete
  intro c reached
  rw [staged] at reached
  cases reached
  exact congrArg some demand.prepared.symm

/-- Reserve the full source inventory when a collector aborts before returning
an answer. Only a returned transcript enters the second pass. -/
def collect (b : Backend Id) (c : Economics.Candidate) (p : MixedShielded.Plan) : Run Answers :=
  let r := b.collect c p
  ⟨r, match r with
    | .error _ => collectionBudget true p
    | .ok a => collected true p a⟩

def treeCharge (s a : Nat) : Cost
  | .saplingRequests => s
  | .actionRequests => a
  | .stages => 1
  | _ => 0

def treeCeiling (rows : List Events) :=
  treeCharge (32 * (3 + (commitments .sapling rows).length))
    (32 * (5 + (commitments .orchard rows).length + (commitments .ironwood rows).length))

def build (b : Backend Id) (q : Scope) (c : Economics.Candidate) (w : Acceptance.Work) : Run TreesAt :=
  let result := TreeRoute.run b.sapling b.action (saplingContext q b.treeJob c)
    (actionContext q b.treeJob c) w.effects.inputs
  ⟨result.1.mapError constructionError,treeCharge result.2.1 result.2.2⟩

def historyCharge (n : Nat) : Cost
  | .historyHashes => n
  | .stages => 1
  | _ => 0

def extend (q : Scope) (c : Economics.Candidate) (w : Acceptance.Work) (trees : TreesAt) : Run MMR :=
  let r := HistoryRoute.run q.before c.prepared.block w.effects.rows
    (assemble q.before.asState w.effects trees).historyRoots
  ⟨r.1,historyCharge r.2⟩

def finalCharge (q : Scope) (p : Policy.Prepared) (issued : Bool) : Cost
  | .compareExchanges | .stages => 1
  | .publications => if issued then 1 else 0
  | .outputReserved =>
    -- Logical state-field reservation; actual JSONL widths belong to Transport.
    stateSize q.before + q.input.cursor.bytes.size + p.proposal.rows.length
  | _ => 0

@[no_expose] def finish (b : Backend Id) (q : Scope) (c : Economics.Candidate) (w : Acceptance.Work)
    (a : Authorized) (trees : TreesAt) (mmr : MMR) : Run (Ready q) :=
  let r := match comparison mmr (b.compare mmr) with
    | .error e => .error e
    | .ok _ => issue q c w a trees mmr
  ⟨r,finalCharge q c.prepared r.toOption.isSome⟩

def scripts (q : Scope) (p : Policy.Prepared) : Cost
  | .scriptStepsReserved =>
    -- Up to four traversals for a diagnosed failure; include a terminal
    -- instruction on each program, and the potential P2SH redeem script.
    let rows := p.proposal.rows.map shape
    4 * (rows.map fun r => r.unlocks.sum + r.spentScripts.sum + r.pqScripts.sum +
      (10000 + 3) * r.inputs).sum
  | .materializationReserved =>
    let n := q.input.cursor.bytes.size + (deploymentSize q.before).parentScriptBytes
    let inputs := (p.proposal.rows.map fun r => r.frame.inputs.length).sum
    (inputs + 1) * (n + 1) * (inputs + 1)
  | .rootCallsReserved => (p.proposal.signatures.map fun x => Hash.calls (signingMessages x)).sum
  | .rootBytesReserved => (p.proposal.signatures.map fun x => Hash.bytes (signingMessages x)).sum
  | .rootBlocksReserved => (p.proposal.signatures.map fun x => Hash.blocks (signingMessages x)).sum
  | _ => 0

def post (b : Backend Id) (q : Scope) (c : Economics.Candidate) (w : Acceptance.Work) : Run (Ready q) :=
  chain (collect b c w.plan) fun answer =>
  chain ⟨authorize b.build c w answer,collected false w.plan answer⟩ fun auth =>
  chain (build b q c w) fun trees =>
  chain (extend q c w trees) fun mmr =>
  finish b q c w auth trees mmr

def later (b : Backend Id) (q : Scope) (c : Economics.Candidate) : Run (Ready q) :=
  let x := beginStage b q c
  chain ⟨x.result,add (scripts q c.prepared) x.spent⟩ (post b q c)

@[no_expose] def run (sha : Sha256.Interpretation) (b : Backend Id) (q : Scope) : Run (Ready q) :=
  match admit q with
  | .error _ => ⟨.error (domainFailure q),zero⟩
  | .ok () => chain (prepare sha q) (later b q)

def postBudget (q : Scope) (p : Policy.Prepared) (plan : MixedShielded.Plan) : Cost :=
  add (collectionBudget true plan) (add (collectionBudget false plan)
    (add (treeCeiling (p.proposal.rows.map events))
      (add (historyCharge (HistoryRoute.budget q.before)) (finalCharge q p true))))

def laterBudget (q : Scope) : Option Policy.Prepared → Cost
  | none => zero
  | some p => add (add (scripts q p) (opening q (poolCeiling (p.proposal.rows.map events)) 1))
      (match MixedShielded.prepare p with | .error _ => zero | .ok plan => postBudget q p plan)

def budget (sha : Sha256.Interpretation) (q : Scope) (source : Option Policy.Prepared) : Cost :=
  add (preparation q (ResolutionRoute.budget sha q)) (laterBudget q source)

theorem erases {sha} {b : Backend Id} {q} (send : b.send = Digest.send sha) :
    (run sha b q).result = validateM (m := Id) b q := by
  simp only [run,validateM,validateWithM,readOrdinary,bind,pure,send]
  cases admit q with
  | error => rfl
  | ok u =>
    cases u
    simp only [chain_result,prepare,ResolutionRoute.erases,later,beginStage,post,collect,
      build,TreeRoute.run_erases,extend,(HistoryRoute.run_erases ..).1,historyFor,finish]
    cases Economics.staged (Digest.send sha) q with
    | error => rfl
    | ok c =>
      dsimp only
      cases beginWithHeader q c (Header.checkM (m := Id) b.header q c.prepared.block) with
      | error => rfl
      | ok w =>
        dsimp only
        cases b.collect c w.plan with
        | error => rfl
        | ok r =>
          dsimp only
          cases authorize b.build c w r with
          | error => rfl
          | ok a =>
            dsimp only
            cases Trees.run (m := Id) b.sapling b.action (saplingContext q b.treeJob c)
                (actionContext q b.treeJob c) w.effects.inputs with
            | error => rfl
            | ok t =>
              dsimp only [Except.mapError]
              cases History.construct q.before c.prepared.block w.effects.rows
                (assemble q.before.asState w.effects t).historyRoots <;> rfl

private theorem finished {b q c w a t m} :
    Below (finish b q c w a t m).spent (finalCharge q c.prepared true) := by
  intro i
  cases i <;> simp only [finish,finalCharge,↓reduceIte] <;> try exact Nat.le_refl _
  have issued : ∀ yes : Bool, (if yes then 1 else 0) ≤ 1 := by decide
  exact issued _

theorem post_bound {m b q src c w h} (d : Domain m b q src)
    (resolved : Economics.staged (Digest.send m.sha) q = .ok c)
    (start : beginWithHeader q c h = .ok w) :
    Below (post b q c w).spent (postBudget q c.prepared w.plan) := by
  obtain ⟨prepared, planned⟩ := opened start
  have association := fun a => d.association c w.plan a resolved planned
  unfold post postBudget
  apply compose
  · simp only [collect]
    cases hv : b.collect c w.plan with
    | error => exact fun _ => Nat.le_refl _
    | ok a => exact collected_bound (association a hv) true
  intro answer ha
  apply compose (collected_bound (association answer ha) false)
  intro auth _
  apply compose
  · obtain ⟨sap,act⟩ := TreeRoute.source_bound _ _ _ _ d.sapling d.action
      (saplingContext q b.treeJob c) (actionContext q b.treeJob c) prepared
    intro i
    cases i <;> simp only [build,treeCeiling,treeCharge] <;> first | exact Nat.le_refl _ | exact sap | exact act
  intro trees _
  apply compose
  · intro i
    cases i <;> simp only [extend,historyCharge,(HistoryRoute.run_erases ..).2] <;>
      first | exact Nat.le_refl _ | exact HistoryRoute.bound ..
  exact fun _ _ => finished

/-- Every returned result, including the maximal reached prefix of a failed
attempt. The conditional projection is of the original resolved rows, not
of costs, observed successes, a full plan, or acceptance. -/
theorem bound {m b q src} (d : Domain m b q src) :
    Below (run m.sha b q).spent (budget m.sha q src) := by
  unfold run budget
  split
  · exact fun _ => Nat.zero_le _
  apply compose (prepare_bound m.sha q)
  intro c resolved
  change (ResolutionRoute.run m.sha q).result = .ok c at resolved
  rw [ResolutionRoute.erases] at resolved
  rw [d.projection c resolved,laterBudget,later]
  apply compose
  · exact plus (fun i => Nat.le_refl (scripts q c.prepared i)) (begin_bound b q c)
  intro w start
  change beginWithHeader q c _ = .ok w at start
  rw [(opened start).2]
  exact post_bound d resolved start

theorem attempt_bound {m b q src} (d : Domain m b q src) :
    (run m.sha b q).result = validateM (m := Id) b q ∧
    ∀ axis, (run m.sha b q).spent axis ≤ budget m.sha q src axis :=
  ⟨erases d.send,bound d⟩

end Zcash.Experimental.NU8.Resources.Attempt
