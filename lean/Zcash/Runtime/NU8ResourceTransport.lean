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
  return (s.items, s.payload none)

theorem request_of_project {p j k item} (l : Limits) (h : project p j = .ok (k,item))
    (small : k < l.itemBound) : requestJob l p j = .ok item := by
  cases hs : schema p j with
  | error e => simp [project,hs,bind,Except.bind] at h
  | ok s =>
    simp [project,hs,bind,Except.bind,pure,Except.pure] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [requestJob,prepareJob,hs,bind,Except.bind,Nat.not_le_of_lt small,pure,Except.pure,Except.map]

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

private theorem spendLengths {raw message anchor effects proofs sigs receipts i value}
    (h : MixedShielded.oldSpendCalls raw message anchor i effects proofs sigs receipts = some value) :
    effects.length = proofs.length ∧ effects.length = sigs.length := by
  induction effects generalizing proofs sigs receipts i value with
  | nil => cases proofs <;> cases sigs <;> simp_all [MixedShielded.oldSpendCalls]
  | cons effect effects ih =>
    cases proofs with
    | nil => simp [MixedShielded.oldSpendCalls] at h
    | cons proof proofs =>
      cases sigs with
      | nil => simp [MixedShielded.oldSpendCalls] at h
      | cons sig sigs =>
        cases receipts with
        | nil => simp [MixedShielded.oldSpendCalls] at h
        | cons r rs =>
          cases rs with
          | nil => simp [MixedShielded.oldSpendCalls] at h
          | cons signature rs =>
            simp only [MixedShielded.oldSpendCalls] at h
            split at h
            · split at h
              · rename_i row _
                cases rest : MixedShielded.oldSpendCalls raw message anchor (i+1) effects proofs sigs rs with
                | none => simp [rest] at h
                | some found =>
                  obtain ⟨len₁,len₂⟩ := ih rest
                  exact ⟨congrArg Nat.succ len₁,congrArg Nat.succ len₂⟩
              · cases h
            · cases h

private theorem outputLengths {raw effects proofs receipts i value}
    (h : MixedShielded.oldOutputCalls raw i effects proofs receipts = some value) :
    effects.length = proofs.length := by
  induction effects generalizing proofs receipts i value with
  | nil => cases proofs <;> simp_all [MixedShielded.oldOutputCalls]
  | cons effect effects ih =>
    cases proofs with
    | nil => simp [MixedShielded.oldOutputCalls] at h
    | cons proof proofs =>
      cases receipts with
      | nil => simp [MixedShielded.oldOutputCalls] at h
      | cons r rs =>
        simp only [MixedShielded.oldOutputCalls] at h
        split at h
        · split at h
          · cases rest : MixedShielded.oldOutputCalls raw (i+1) effects proofs rs with
            | none => simp [rest] at h
            | some found => simpa only [List.length_cons] using congrArg Nat.succ (ih rest)
          · cases h
        · cases h

private theorem project_sapling (p : Policy.Prepared) {r : MixedShielded.OldRow} {e}
    (h : MixedShielded.association (.old r .sapling) e = true) :
    ∃ row, project p (.old r .sapling) = .ok row := by
  let c := SaplingAuthorization.componentOf r.view
  change MixedShielded.checkOldSapling r e.derived e.receipts = true at h
  cases bal : c.balance with
  | none =>
    dsimp [c] at bal
    simp [MixedShielded.checkOldSapling,bal] at h
  | some balv =>
    obtain ⟨balance,span⟩ := balv
    dsimp [c] at bal
    cases binding : c.bindingSig with
    | none =>
      dsimp [c] at binding
      simp [MixedShielded.checkOldSapling,bal,binding] at h
    | some bindingSpan =>
      dsimp [c] at binding
      cases sp : MixedShielded.oldSpendCalls r.view.bytes r.message (c.anchor.map Prod.fst)
          0 c.spends c.spendProofs c.spendAuthSigs e.receipts with
      | none =>
        dsimp [c] at sp
        simp [MixedShielded.checkOldSapling,bal,binding,sp] at h
      | some triple =>
        obtain ⟨_,_,remaining⟩ := triple
        dsimp [c] at sp
        cases out : MixedShielded.oldOutputCalls r.view.bytes 0 c.outputs c.outputProofs remaining with
        | none =>
          dsimp [c] at out
          simp [MixedShielded.checkOldSapling,bal,binding,sp,out] at h
        | some accepted =>
          have ⟨n,m⟩ := spendLengths sp
          have k := outputLengths out
          dsimp [c] at k
          simp [project,schema,sapling,bal,binding,n,m,n.symm.trans m,k,bind,Except.bind,pure,Except.pure]

/-- Selection does not assume the runtime's shape/serialization gate.
The checked primitive inventory implies that the old-format bundle has a
binding and matching wire vectors; the V7 owner already carries them. -/
theorem project_of_association (p : Policy.Prepared) {job e}
    (h : MixedShielded.association job e = true) : ∃ row, project p job = .ok row := by
  cases job with
  | modern j => exact ⟨_,rfl⟩
  | old r pool =>
    cases pool with
    | sapling => exact project_sapling p h
    | orchard =>
      obtain ⟨c,t,_,source,tail,n,_,_,_⟩ :=
        MixedShielded.checkOldAction_source (show MixedShielded.checkOldAction r false e.derived e.receipts = true from h)
      simp only [Bool.false_eq_true,↓reduceIte] at source
      simp [project,schema,action,source,tail,n,bind,Except.bind,pure,Except.pure]
    | ironwood =>
      obtain ⟨c,t,_,source,tail,n,_,_,_⟩ :=
        MixedShielded.checkOldAction_source (show MixedShielded.checkOldAction r true e.derived e.receipts = true from h)
      simp only [Bool.false_eq_true,↓reduceIte] at source
      simp [project,schema,action,source,tail,n,bind,Except.bind,pure,Except.pure]

theorem projected (p : Policy.Prepared) {jobs evidence m}
    (verified : MixedShielded.Verified m jobs evidence) :
    ∃ rows, jobs.mapM (project p) = .ok rows := by
  induction verified with
  | nil => exact ⟨[],rfl⟩
  | cons associated _ _ ih =>
    obtain ⟨row,r⟩ := project_of_association p associated
    obtain ⟨rows,rs⟩ := ih
    exact ⟨row :: rows,by simp [List.mapM_cons,r,rs,bind,Except.bind,pure,Except.pure]⟩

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

/-- Each row carries the ABI vector cardinality and the source request. The
two cumulative fields are spool extents; the two peaks are independently
sized Lean records. In a bounded wave, only the peaks multiply by width. -/
structure Extent where
  requests : Nat
  requestPeak : Nat
  replies : Nat
  replyPeak : Nat

def providerNeed (rows : List (Nat × Lean.Json)) : Extent :=
  let requests := rows.map fun r => extent r.2
  let replies := rows.map fun r => replyCapacity r.2
  ⟨requests.sum, requests.foldl max 0, replies.sum, replies.foldl max 0⟩

/-- Includes every reached occurrence. It charges repeated scripts, owner
fields and events, and also the first refused record when it was produced. -/
def recordNeed (records : List Lean.Json) : Nat :=
  (records.map fun r => extent r - 1).sum

def derivedCapacity (rows : List (Nat × Lean.Json)) (a : Policy.Answers)
    (t : OldScript.Transcript) : Capacity :=
  let n := providerNeed rows
  ⟨{productionLimits with requestBytes := n.requests, outputBytes := n.replies},
    recordNeed (legacy a),recordNeed (pq a),recordNeed (old t)⟩

/-- The selected native adapter takes up to 65535 items in each verification
vector. This is a native capability domain, not a local byte-buffer check. -/
def NativeDomain (rows : List (Nat × Lean.Json)) : Prop :=
  ∀ r ∈ rows, r.1 < productionLimits.itemBound

structure Increases (x y : Capacity) : Prop where
  items : x.mixed.itemBound ≤ y.mixed.itemBound
  input : x.mixed.requestBytes ≤ y.mixed.requestBytes
  output : x.mixed.outputBytes ≤ y.mixed.outputBytes
  legacy : x.legacyBytes ≤ y.legacyBytes
  pq : x.pqBytes ≤ y.pqBytes
  old : x.oldBytes ≤ y.oldBytes

/-- No compressed batch, transcript byte observations or guard results
are inputs. The selector derives the requirement before choosing host
quotas, including expansion of escaped and non-ASCII strings. -/
def Selected (c : Capacity) (p : MixedShielded.Plan) (a : Policy.Answers)
    (t : OldScript.Transcript) : Prop :=
  (∃ rows, (MixedShielded.jobs p).mapM (project p.prepared) = Except.ok rows ∧
    (∀ row ∈ rows, row.1 < c.mixed.itemBound) ∧
    (providerNeed rows).requests ≤ c.mixed.requestBytes ∧
    (providerNeed rows).replies ≤ c.mixed.outputBytes) ∧
  recordNeed (legacy a) ≤ c.legacyBytes ∧ recordNeed (pq a) ≤ c.pqBytes ∧
  recordNeed (old t) ≤ c.oldBytes

theorem derived {p rows a t} (shape : (MixedShielded.jobs p).mapM (project p.prepared) = .ok rows)
    (abi : NativeDomain rows) : Selected (derivedCapacity rows a t) p a t :=
  ⟨⟨rows,shape,abi,Nat.le_refl _,Nat.le_refl _⟩,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Selected.mono {x y p a t} (h : Selected x p a t) (larger : Increases x y) :
    Selected y p a t := by
  obtain ⟨⟨rows,shape,items,input,output⟩,l,q,o⟩ := h
  exact ⟨⟨rows,shape,fun r m => Nat.lt_of_lt_of_le (items r m) larger.items,
    input.trans larger.input,output.trans larger.output⟩,
    l.trans larger.legacy,q.trans larger.pq,o.trans larger.old⟩

theorem records_bounded (js : List Lean.Json) : bytes 0 js ≤ recordNeed js := by
  induction js with
  | nil => simp [bytes,recordNeed]
  | cons j js ih =>
    have head := line_le_extent j
    rw [line_width] at head
    simp only [bytes,List.map_cons,List.sum_cons,Nat.add_zero,recordNeed] at ih ⊢
    omega

def EveryPrefix (cap : Nat) (js : List Lean.Json) : Prop :=
  ∀ pre rest, js = pre ++ rest → retained cap 0 pre = some (bytes 0 pre)

private theorem every {cap js} (h : recordNeed js ≤ cap) : EveryPrefix cap js := by
  intro pre rest eq
  subst js
  have fit := (records_bounded (pre ++ rest)).trans h
  simp only [bytes,List.map_append,List.sum_append] at fit
  exact (by simpa using retained_eq cap 0 pre (by unfold bytes; omega))

/-- Concrete calls from runWithTrace, collectWithTrace and the three
transparent collectors, including the first item when the prefix is empty. -/
structure Delivered (c : Capacity) (p : MixedShielded.Plan) (r : Answers) : Prop where
  legacyOK : EveryPrefix c.legacyBytes (legacy r.scripts)
  pqOK : EveryPrefix c.pqBytes (pq r.scripts)
  oldOK : EveryPrefix c.oldBytes (old r.old)
  mixedOK : ∃ js, (MixedShielded.jobs p).mapM (requestJob c.mixed p.prepared) = Except.ok js ∧
    bytes 1 js ≤ c.mixed.requestBytes ∧ (js.map replyCapacity).sum ≤ c.mixed.outputBytes

theorem request_bounded (rows : List (Nat × Lean.Json)) :
    bytes 1 (rows.map Prod.snd) ≤ (providerNeed rows).requests := by
  induction rows with
  | nil => simp [bytes,providerNeed]
  | cons row rest ih =>
    have first := line_le_extent row.2
    rw [line_width] at first
    simpa only [bytes,providerNeed,List.map_cons,List.sum_cons]
      using Nat.add_le_add first ih

theorem deliver {c p r} (h : Selected c p r.scripts r.old) : Delivered c p r := by
  obtain ⟨⟨rows,shape,items,input,output⟩,l,q,o⟩ := h
  refine ⟨every l,every q,every o,_,requests_of_project c.mixed shape items,
    (request_bounded rows).trans input,?_⟩
  simpa only [providerNeed,List.map_map,Function.comp_def] using output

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
    ∃ trees mmr p r rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) p build r ∧
      (MixedShielded.jobs p).mapM (project p.prepared) = .ok rows ∧
      ∀ c, NativeDomain rows → Increases (derivedCapacity rows r.scripts r.old) c → Delivered c p r ∧
        ∀ b : Backend Id, b.build = build →
          Available m (scope s g raw) (i.fill trees mmr) p r c b →
          ScopedProgress m (scope s g raw) (i.fill trees mmr) b r ∧
          ∃ w, Resources.LocalRoute.Trace m b (scope s g raw) w ∧
            Resources.Collector.Below (Resources.LocalRoute.spent (scope s g raw) w)
              (Resources.LocalRoute.budget (scope s g raw) (some ((i.fill trees mmr).view (scope s g raw)))) := by
  obtain ⟨trees,mmr,p,r,canonical,admission⟩ :=
    d.facts.admitted source config active generation prior initialS initialM
  obtain ⟨rows,shape⟩ := projected p.prepared admission.obligations.shielded
  refine ⟨trees,mmr,p,r,rows,canonical,admission.obligations,shape,?_⟩
  intro c abi more
  have guards := deliver (r := r) ((derived shape abi).mono more)
  refine ⟨guards,?_⟩
  intro b buildEq env
  subst build
  have ready : Realizes m (scope s g raw) (i.fill trees mmr) p r b :=
    ⟨env.send,env.header,fun candidate demand => env.collect candidate demand guards,
      env.sapling,env.action,env.job,env.compare⟩
  exact ⟨scoped_complete admission prior initialS initialM eligible ready,
    Resources.LocalRoute.prescribed_bound admission ready⟩

end Zcash.Runtime.NU8ResourceTransport
