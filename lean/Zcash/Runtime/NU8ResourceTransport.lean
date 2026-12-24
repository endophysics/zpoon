module

public import Zcash.Experimental.NU8.Resources.LocalRoute
public import Zcash.Runtime.NU8MixedShieldedWire
public import Zcash.Runtime.V7PQDriver
public import Zcash.Runtime.V7LegacyDriver
public import Zcash.Runtime.NU8OldScript
import all Zcash.Runtime.NU8MixedShieldedWire

@[expose] public section

namespace Zcash.Runtime.NU8ResourceTransport
open Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire NU8Framing
open Zcash.Validation.Historical

/-- Independent of adapter limits: each source occurrence supplies the
largest vector in that request and its unencoded schema. Bad shapes (e.g.
a missing binding or mismatched parallel arrays) are not selectable. -/
def project (p : Policy.Prepared) (job : MixedShielded.Job) : Except String (Nat × Lean.Json) := do
  let s ← schema p job
  return (s.items, ← s.payload ())

theorem request_of_project {p j k item} (l : Limits) (h : project p j = .ok (k,item))
    (small : k < l.itemBound) : requestJob l p j = .ok item := by
  cases hs : schema p j with
  | error e => simp [project,hs,bind,Except.bind] at h
  | ok s =>
    cases hx : s.payload () with
    | error e => simp [project,hs,hx,bind,Except.bind] at h
    | ok x =>
      simp [project,hs,hx,bind,Except.bind,pure,Except.pure] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [requestJob,hs,Except.bind,Schema.request,hx,Nat.not_le_of_lt small]

theorem requests_of_project {p} {jobs : List MixedShielded.Job} {rows : List (Nat × Lean.Json)} (l : Limits)
    (h : jobs.mapM (project p) = Except.ok rows)
    (small : ∀ row ∈ rows, row.1 < l.itemBound) :
    jobs.mapM (requestJob l p) = .ok (rows.map Prod.snd) := by
  induction jobs generalizing rows with
  | nil => cases h; rfl
  | cons j js ih =>
    rw [List.mapM_cons] at h ⊢
    cases first : project p j with
    | error e => rw [first] at h; cases h
    | ok pair =>
      rcases pair with ⟨k,item⟩
      cases rest : js.mapM (project p) with
      | error e => rw [first,rest] at h; cases h
      | ok tail =>
        rw [first,rest] at h
        cases h
        rw [request_of_project l first (small _ List.mem_cons_self),
          ih rest (fun row mem => small row (List.mem_cons_of_mem _ mem))]
        rfl

/-- Successful source executions, not provider JSON. `ModernInputs` and
`OldSource` below bind the event ordinals, complete jobs and VM runs. -/
def legacy (a : Policy.Answers) := a.legacy.records.map (fun r => V7LegacyProbe.render r (.ok ()))
def pq (a : Policy.Answers) := a.pq.records.map (fun r => V7PQ.render r none)
def old (t : OldScript.Transcript) := t.records.map (fun r => NU8OldScript.observation r.events)

structure Capacity where
  mixed : Limits
  legacyBytes : Nat
  pqBytes : Nat
  oldBytes : Nat

def production : Capacity :=
  ⟨productionLimits,V7LegacyProbe.maxBytes,V7PQ.maxBytes,NU8OldScript.maxTranscriptBytes⟩

structure Increases (x y : Capacity) : Prop where
  items : x.mixed.itemBound ≤ y.mixed.itemBound
  input : x.mixed.requestBytes ≤ y.mixed.requestBytes
  legacy : x.legacyBytes ≤ y.legacyBytes
  pq : x.pqBytes ≤ y.pqBytes
  old : x.oldBytes ≤ y.oldBytes

/-- No compressed lines, transcript byte observations or guard results
are inputs. The selector pays for constructing each typed schema, including
hex and decimal fields. It is not a cheap bound from block length alone. -/
def Selected (c : Capacity) (p : MixedShielded.Plan) (a : Policy.Answers)
    (t : OldScript.Transcript) : Prop :=
  (∃ rows, (MixedShielded.jobs p).mapM (project p.prepared) = Except.ok rows ∧
    (∀ row ∈ rows, row.1 < c.mixed.itemBound) ∧ Fits 1 c.mixed.requestBytes (rows.map Prod.snd)) ∧
  Fits 0 c.legacyBytes (legacy a) ∧ Fits 0 c.pqBytes (pq a) ∧ Fits 0 c.oldBytes (old t)

theorem Selected.mono {x y p a t} (h : Selected x p a t) (larger : Increases x y) :
    Selected y p a t := by
  obtain ⟨⟨rows,shape,items,width⟩,l,q,o⟩ := h
  exact ⟨⟨rows,shape,fun r m => Nat.lt_of_lt_of_le (items r m) larger.items,
    width.weaken larger.input⟩,l.weaken larger.legacy,q.weaken larger.pq,o.weaken larger.old⟩

def EveryPrefix (cap : Nat) (js : List Lean.Json) : Prop :=
  ∀ pre rest, js = pre ++ rest → retained cap 0 pre = some (bytes 0 pre)

private theorem every {cap js} (h : Fits 0 cap js) : EveryPrefix cap js := by
  intro pre rest eq
  subst js
  exact retain_prefix h

/-- Concrete calls from runWithTrace, collectWithTrace and the three
transparent collectors, including the first item when the prefix is empty. -/
structure Delivered (c : Capacity) (p : MixedShielded.Plan) (r : Answers) : Prop where
  legacyOK : EveryPrefix c.legacyBytes (legacy r.scripts)
  pqOK : EveryPrefix c.pqBytes (pq r.scripts)
  oldOK : EveryPrefix c.oldBytes (old r.old)
  mixedOK : ∃ js, (MixedShielded.jobs p).mapM (requestJob c.mixed p.prepared) = Except.ok js ∧
    pack c.mixed.requestBytes 0 [] js = .ready (String.join (js.map line))

theorem deliver {c p r} (h : Selected c p r.scripts r.old) : Delivered c p r := by
  obtain ⟨⟨rows,shape,items,width⟩,l,q,o⟩ := h
  exact ⟨every l,every q,every o,_,requests_of_project c.mixed shape items,source_packed width⟩

/-- As in Realizes, provider truth and delivery are demand-local. The
provider may withhold the answer if any *local* guard refuses. In particular
`collect` is not assumed to return successfully before the guards are proved. -/
structure Available (m : Meaning) (q : Scope) (x : Prescription) (p : MixedShielded.Plan)
    (r : Answers) (c : Capacity) (b : Backend Id) : Prop where
  send : b.send = Digest.send m.sha
  header : b.header (Header.request q x.block) = Header.Reply.result (Header.request q x.block) true
  collect : ∀ candidate, Demanded q x candidate → Delivered c p r → b.collect candidate p = Except.ok r
  sapling : b.sapling = SaplingTreeStaged.idealExchange m.pedersen
  action : b.action = NoteTreeStaged.idealExchange m.sinsemilla
  job : b.treeJob < 2 ^ 64
  compare : b.compare x.mmr = Except.ok none

/-- The projections and ordered mathematical event histories are constructed
*before* choosing capacities or a backend. They are the same at all larger
analyzed capacities. Only the four specified local representations are covered. -/
theorem sufficient {m s g raw i build} (d : Resources.Domain m s g raw i)
    (source : SourceReplies.Source m (scope s g raw) (i.retained s) build)
    (config : Configured s) (active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1)
    (generation : g < 2 ^ 64) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible (scope s g raw) i.block) :
    ∃ trees mmr p r, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) p build r ∧
      ∀ c, Selected c p r.scripts r.old → Delivered c p r ∧
        ∀ b : Backend Id, b.build = build →
          Available m (scope s g raw) (i.fill trees mmr) p r c b →
          ScopedProgress m (scope s g raw) (i.fill trees mmr) b r ∧
          ∃ w, Resources.LocalRoute.Trace m b (scope s g raw) w ∧
            Resources.Collector.Below (Resources.LocalRoute.spent (scope s g raw) w)
              (Resources.LocalRoute.budget (scope s g raw) (some ((i.fill trees mmr).view (scope s g raw)))) := by
  obtain ⟨trees,mmr,p,r,canonical,admission⟩ :=
    d.facts.admitted source config active generation prior initialS initialM
  refine ⟨trees,mmr,p,r,canonical,admission.obligations,?_⟩
  intro c selected
  have guards := deliver (r := r) selected
  refine ⟨guards,?_⟩
  intro b buildEq env
  subst build
  have ready : Realizes m (scope s g raw) (i.fill trees mmr) p r b :=
    ⟨env.send,env.header,fun candidate demand => env.collect candidate demand guards,
      env.sapling,env.action,env.job,env.compare⟩
  exact ⟨scoped_complete admission prior initialS initialM eligible ready,
    Resources.LocalRoute.prescribed_bound admission ready⟩

end Zcash.Runtime.NU8ResourceTransport
