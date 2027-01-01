module

import all Init.System.IO
import all Zcash.Runtime.Historical.ScriptBackendCapacity
public import Zcash.Runtime.Historical.ScriptBackendExchange
import all Init.System.ST
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.Historical.BlakeEnvelopeCapacity
public import Zcash.Runtime.Historical.BranchRuntime

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- The actual IO computation returned this value. This does not assert
provider availability or termination from a supplied world. -/
def Returned (action : IO α) (value : α) : Prop := ∃ s t, action s = .ok value t

abbrev Returns {failure : Type} (action : ExceptT failure IO α) (value : α) : Prop :=
  Returned action.run (.ok value)

theorem returned_bind {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind, h] at ok
  | ok a w => exact ⟨a, w, rfl, by simpa only [EST.bind, h] using ok⟩


private theorem charge_eq (requests : List Zcash.Primitives.Blake2b256.Batch.Request) (seed : Nat) :
    requests.foldl (fun size r => size + ScriptBackend.blakeCost r) seed =
      seed + (requests.map ScriptBackend.blakeCost).sum := by
  induction requests generalizing seed with
  | nil => simp
  | cons r rs ih => simp [ih, Nat.add_assoc]

/-- Crossing the primitive's per-piece limit selects the native partitioner
before any one-shot JSON serialization. This holds anywhere in a frontier. -/
theorem saplingPartition_of_large {requests : List Zcash.Primitives.Blake2b256.Batch.Request}
    {r} (mem : r ∈ requests) (large : r.input.size > Zcash.Primitives.Blake2b256.Batch.maxInputBytes) :
    saplingPartition requests = true := by
  have charged : ScriptBackend.blakeCost r ≤ (requests.map ScriptBackend.blakeCost).sum :=
    ScriptBackend.mem_le_sum (List.mem_map_of_mem mem)
  simp only [ScriptBackend.blakeCost, Nat.not_le_of_lt large, ite_false] at charged
  unfold saplingPartition
  rw [charge_eq, decide_eq_true_eq]
  omega

/-- Allocation, retirement and truthful replies at each bounded physical
frame suffice for the actual native fallback. No whole-frontier delivery
or whole-message fit is a premise. -/
theorem blakeExchange_sapling_native {p : Providers} {trace requests}
    {w : ST.Internal.Void IO.RealWorld}
    (mode : p.localHash = false) (site : saplingDigestBatch requests = true)
    (wide : saplingPartition requests = true)
    (legal : ∀ r ∈ requests, ScriptBackend.BlakeFits r)
    {backend : ScriptBackend.Backend} {opened}
    (start : ScriptBackend.Backend.create p.note.path w = .ok backend opened)
    (provider : ScriptBackend.BlakeProvider backend) (ready : provider.idle opened)
    {live : ST.Internal.Void IO.RealWorld → Prop}
    (stop : ∀ u, provider.idle u → ∃ t, backend.stop u = .ok () t ∧ live t) :
    ∃ t, (blakeExchange p trace requests).run w = .ok (.ok (ConcreteBlake.exchange requests)) t ∧ live t := by
  obtain ⟨mid, ran, idle⟩ := ScriptBackend.blake_complete provider legal ready
  obtain ⟨t, retired, ht⟩ := stop mid idle
  have evaluated : streamOperation backend requests opened = .ok (.ok (ConcreteBlake.exchange requests)) mid := by
    unfold streamOperation
    change EST.tryCatch (EST.bind (backend.blake requests) _) _ opened = _
    simp [EST.tryCatch, EST.bind, ran, EST.pure]
  have finished : (tryFinally (streamOperation backend requests) backend.stop) opened =
      .ok (.ok (ConcreteBlake.exchange requests)) t := by
    change EST.bind (instMonadFinallyEIO._aux_1 (streamOperation backend requests) (fun _ => backend.stop))
      (fun result => EST.pure result.1) opened = _
    simp [EST.bind, instMonadFinallyEIO._aux_1, evaluated, retired, EST.pure]
  refine ⟨t, ?_, ht⟩
  simp only [blakeExchange, site, mode, wide, Bool.false_eq_true, ↓reduceIte]
  change EST.bind (ScriptBackend.Backend.create p.note.path)
    (fun actor => tryFinally (streamOperation actor requests) actor.stop) w = _
  unfold EST.bind
  rw [start]
  exact finished

open Zcash.Primitives.Blake2b256.Batch (Request maxInputBytes)
open Zcash.Runtime.SignatureDigest (OrdinaryFits OneShotDelivery requestInRange requestInRange_iff versionInScope)

theorem ordinaryFits_of_partition {requests : List Request} (ordinary : saplingPartition requests = false)
    (legal : ∀ r ∈ requests, ScriptBackend.BlakeFits r)
    (version : ∀ r ∈ requests, versionInScope r = true) : OrdinaryFits requests := by
  have abi : ∀ r ∈ requests, requestInRange r = true := by
    intro r mem
    obtain ⟨_, j, o, i, s, _⟩ := legal r mem
    exact (requestInRange_iff r).mpr ⟨j,o,i,s,version r mem⟩
  have small : ∀ r ∈ requests, r.input.size ≤ maxInputBytes := by
    intro r mem
    exact Nat.le_of_not_gt fun large =>
      Bool.noConfusion (ordinary.symm.trans (saplingPartition_of_large mem large))
  refine ⟨List.all_eq_true.mpr abi, small, ?_⟩
  have len := Zcash.Runtime.SignatureDigest.encoded_le requests abi
  have charge : (requests.map ScriptBackend.blakeCost).sum =
      (requests.map (fun r => 2 * r.input.size + 512)).sum := by
    congr 1
    apply List.map_congr_left
    intro r mem
    simp [ScriptBackend.blakeCost, small r mem]
  simp only [saplingPartition, charge_eq, charge, decide_eq_false_iff_not, Nat.not_lt] at ordinary
  have cap : ScriptBackend.maxFrame ≤ Zcash.Runtime.SignatureDigest.maxBatchBytes := by decide
  omega

/-- Before allocating any JSON, the aggregate payload and count bound the
same charge the dispatcher uses. -/
theorem saplingPartition_of_budget {requests : List Request} {bytes count : Nat}
    (width : (requests.map (fun r => r.input.size)).sum ≤ bytes) (length : requests.length ≤ count)
    (piece : bytes ≤ maxInputBytes) (budget : 3 + 2 * bytes + 512 * count ≤ ScriptBackend.maxFrame) :
    saplingPartition requests = false := by
  have small : ∀ r ∈ requests, r.input.size ≤ maxInputBytes := by
    intro r mem
    have bound : r.input.size ≤ (requests.map (fun x => x.input.size)).sum :=
      ScriptBackend.mem_le_sum (List.mem_map_of_mem mem)
    exact Nat.le_trans bound (Nat.le_trans width piece)
  have cost (rs : List Request) (small : ∀ r ∈ rs, r.input.size ≤ maxInputBytes) :
      (rs.map ScriptBackend.blakeCost).sum = 2 * (rs.map (fun r => r.input.size)).sum + 512 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        ScriptBackend.blakeCost, small r (by simp), ↓reduceIte]
      rw [ih (fun r mem => small r (by simp [mem]))]
      omega
  simp only [saplingPartition, charge_eq, cost requests small, decide_eq_false_iff_not, Nat.not_lt]
  omega

private def abiProbe (person : Zcash.Primitives.Blake2b256.Personalization) (version : Nat) : Request :=
  ⟨0, 0, .primitive, 0, person, .empty, some 3, some version⟩

-- Both counterexamples satisfy the pre-fix partition and storage predicates.
-- The real envelope refuses them before trying to open a process.
example (person : Zcash.Primitives.Blake2b256.Personalization) (w : ST.Internal.Void IO.RealWorld) :
    let r := abiProbe person 3
    saplingDigestBatch [r] = true ∧ saplingPartition [r] = false ∧ ScriptBackend.BlakeFits r ∧
      (Zcash.Runtime.SignatureDigest.envelope [r]).run w = .ok (.error .requestLimit) w := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change decide (3 + (if 0 ≤ maxInputBytes then 512 else ScriptBackend.maxFrame) > ScriptBackend.maxFrame) = false
    decide
  · change 0 < 2 ^ 64 ∧ 0 < 2 ^ 64 ∧ 0 < 2 ^ 64 ∧ 0 < 2 ^ 64 ∧
      (decide (3 < 2 ^ 64) = true) ∧ true = true
    decide
  · have guard : [abiProbe person 3].all requestInRange = false := rfl
    simp only [Zcash.Runtime.SignatureDigest.envelope, guard, Bool.not_false, ↓reduceIte]
    rfl

example (person : Zcash.Primitives.Blake2b256.Personalization) (w : ST.Internal.Void IO.RealWorld) :
    let r := abiProbe person 4
    saplingDigestBatch [r] = true ∧ saplingPartition [r] = false ∧ ScriptBackend.BlakeFits r ∧
      (Zcash.Runtime.SignatureDigest.envelope [r]).run w = .ok (.error .requestLimit) w := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change decide (3 + (if 0 ≤ maxInputBytes then 512 else ScriptBackend.maxFrame) > ScriptBackend.maxFrame) = false
    decide
  · change 0 < 2 ^ 64 ∧ 0 < 2 ^ 64 ∧ 0 < 2 ^ 64 ∧ 0 < 2 ^ 64 ∧
      (decide (3 < 2 ^ 64) = true) ∧ true = true
    decide
  · have guard : [abiProbe person 4].all requestInRange = false := rfl
    simp only [Zcash.Runtime.SignatureDigest.envelope, guard, Bool.not_false, ↓reduceIte]
    rfl

/-- Demand-local services for the two different native adapters. Ordinary
frontiers retain the one-shot primitive and its audit. Wide frontiers open
and retire an incremental provider whose contract is on physical frames. -/
structure SaplingNativeProvider (p : Providers) (trace : IO.Ref (List Lean.Json))
    (live : ST.Internal.Void IO.RealWorld → Prop) : Prop where
  ordinary : ∀ requests, requests ≠ [] → saplingDigestBatch requests = true →
    saplingPartition requests = false → OrdinaryFits requests →
    ∀ w, live w → OneShotDelivery p.blake trace requests (ConcreteBlake.exchange requests) live w
  incremental : ∀ w, live w → ∃ backend opened,
    ScriptBackend.Backend.create p.note.path w = .ok backend opened ∧
    ∃ provider : ScriptBackend.BlakeProvider backend, provider.idle opened ∧
      ∀ u, provider.idle u → ∃ t, backend.stop u = .ok () t ∧ live t

/-- Dispatch each reached frontier separately, without a prior assumption
that the tree stays on one adapter. -/
theorem SaplingNativeProvider.exchange {p trace live} (provider : SaplingNativeProvider p trace live)
    (mode : p.localHash = false) {requests} (site : saplingDigestBatch requests = true)
    (legal : ∀ r ∈ requests, ScriptBackend.BlakeFits r)
    (version : ∀ r ∈ requests, versionInScope r = true) {w} (ready : live w) :
    ∃ t, (blakeExchange p trace requests).run w = .ok (.ok (ConcreteBlake.exchange requests)) t ∧ live t := by
  cases wide : saplingPartition requests with
  | true =>
    obtain ⟨backend, opened, start, stream, idle, stop⟩ := provider.incremental w ready
    exact blakeExchange_sapling_native mode site wide legal start stream idle stop
  | false =>
    have nonempty : requests ≠ [] := by rintro rfl; cases site
    have fits := ordinaryFits_of_partition wide legal version
    obtain ⟨t, ran, idle⟩ := Zcash.Runtime.SignatureDigest.exchange_of_delivery nonempty fits
      (provider.ordinary requests nonempty site wide fits w ready)
    refine ⟨t, ?_, idle⟩
    simp only [blakeExchange, site, mode, wide, Bool.false_eq_true, ↓reduceIte]
    change EST.bind (Zcash.Runtime.SignatureDigest.exchange p.blake trace requests).run _ w = _
    simp only [EST.bind, ran]
    rfl

/-- Both returned values came from one sequential IO execution. -/
theorem returned_then {first : IO α} {next : α → IO β} {a b}
    (ran : Returned (do let x ← first; let y ← next x; pure (x,y)) (a,b)) :
    Returned first a ∧ Returned (next a) b := by
  obtain ⟨s,t,ran⟩ := ran
  obtain ⟨x,u,entered,ran⟩ := returned_bind ran
  obtain ⟨y,v,continued,done⟩ := returned_bind ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj done).1
  exact ⟨⟨s,u,entered⟩,⟨u,v,continued⟩⟩

theorem transport_bind {failure : Type} {x : ExceptT failure IO α} {f : α → ExceptT failure IO β} {b}
    (r : Returns (x >>= f) b) : ∃ a, Returns x a ∧ Returns (f a) b := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a,w,first,rest⟩ := returned_bind (x := x.run) r
  cases a with
  | error => cases rest
  | ok a => exact ⟨a,⟨s,w,first⟩,⟨w,t,rest⟩⟩

theorem pure_returns {failure : Type} {a b : α} : Returns (failure := failure) (pure a) b → a = b := by
  rintro ⟨_,_,r⟩
  exact Except.ok.inj (EST.Out.ok.inj r).1

/-- A backend decorator must use the selected checker, not replace the
authorizer with supplied positive proof receipts. -/
def JoinSplitProofAuthorizer (p : Providers) (backend : Backend Transport) : Prop :=
  ∀ scope receipts e, Returns (backend.authorize scope receipts) e →
    ∀ result, Returns (e.inspect (.ok result)) () →
      p.sproutGroth16.mode ≠ .native ∧ JoinSplitPlan.Groth16Verified scope

def PhgrProofAuthorizer (p : Providers) (backend : Backend Transport) : Prop :=
  ∀ scope receipts e, Returns (backend.authorize scope receipts) e →
    ∀ result, Returns (e.inspect (.ok result)) () →
      p.sproutPhgr.mode ≠ .native ∧ JoinSplitPlan.PhgrVerified scope

theorem withSproutGroth16_returned {p base scope supplied calls}
    (selected : p.proofRoute.enabled = true)
    (ran : Returns ((withSproutGroth16 p base).authorize scope supplied) calls) :
    ∃ rows original,
      p.proofRoute.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
        supplied = .ok rows ∧ Returns (base.authorize scope rows) original ∧
      calls = sealSproutProofSchedule rows original := by
  simp only [withSproutGroth16, selected, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨rows, made, issued⟩ := transport_bind ran
  obtain ⟨original, authorized, sealed⟩ := transport_bind issued
  obtain ⟨s,t,made⟩ := made
  have mapped := (EST.Out.ok.inj made).1
  change (p.proofRoute.normalize scope _ supplied).mapError _ = .ok rows at mapped
  refine ⟨rows, original, ?_, authorized, (pure_returns sealed).symm⟩
  cases normalized : p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) supplied with
  | error err => simp [normalized, Except.mapError] at mapped
  | ok checked => simpa [normalized, Except.mapError] using mapped

private theorem withProofSchedule_inspected {p base scope receipts e result}
    (selected : p.proofRoute.enabled = true)
    (ran : Returns ((withSproutGroth16 p base).authorize scope receipts) e)
    (inspected : Returns (e.inspect (.ok result)) ()) :
    ∃ rows, p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
      receipts = .ok rows ∧ rows.all (·.ok) = true := by
  obtain ⟨rows, _, checked, _, same⟩ := withSproutGroth16_returned selected ran
  refine ⟨rows, checked, ?_⟩
  by_cases valid : rows.all (·.ok) = true
  · exact valid
  · simp only [same, sealSproutProofSchedule, valid, ↓reduceIte] at inspected
    obtain ⟨_, _, impossible⟩ := inspected
    cases impossible

theorem withSproutGroth16_authorizer {p base} (selected : p.sproutGroth16.mode ≠ .native) :
    JoinSplitProofAuthorizer p (withSproutGroth16 p base) := by
  intro scope receipts e ran result inspected
  obtain ⟨_, checked, positive⟩ := withProofSchedule_inspected (p.proofRoute.enabled_of_groth16 selected) ran inspected
  exact ⟨selected, p.proofRoute.normalize_groth16Verified selected checked positive⟩

theorem withSproutPhgr_authorizer {p base} (selected : p.sproutPhgr.mode ≠ .native) :
    PhgrProofAuthorizer p (withSproutGroth16 p base) := by
  intro scope receipts e ran result inspected
  obtain ⟨_, checked, positive⟩ := withProofSchedule_inspected (p.proofRoute.enabled_of_phgr selected) ran inspected
  exact ⟨selected, p.proofRoute.normalize_phgrVerified selected checked positive⟩

theorem backend_sproutAuthorizer {p base} (selected : p.sproutGroth16.mode ≠ .native)
    (ran : Returned (backend p) base) : JoinSplitProofAuthorizer p base := by
  obtain ⟨s,t,ran⟩ := ran
  unfold backend at ran
  obtain ⟨core,_,_,ran⟩ := returned_bind (x := backendCore p) ran
  have same : withSproutGroth16 p core = base := (EST.Out.ok.inj ran).1
  exact same ▸ withSproutGroth16_authorizer selected

theorem backend_phgrAuthorizer {p base} (selected : p.sproutPhgr.mode ≠ .native)
    (ran : Returned (backend p) base) : PhgrProofAuthorizer p base := by
  obtain ⟨s,t,ran⟩ := ran
  unfold backend at ran
  obtain ⟨core,_,_,ran⟩ := returned_bind (x := backendCore p) ran
  have same : withSproutGroth16 p core = base := (EST.Out.ok.inj ran).1
  exact same ▸ withSproutPhgr_authorizer selected

theorem withEquihash_authorize_returned {base scope rows calls}
    (ran : Returns ((withEquihash base).authorize scope rows) calls) :
    Returns (base.authorize scope rows) calls := by
  cases gate : ConcreteEquihash.checkCandidate scope rows with
  | error e =>
    simp only [withEquihash, gate] at ran
    obtain ⟨_,_,bad⟩ := ran
    cases bad
  | ok unit =>
    cases unit
    simpa only [withEquihash, gate] using ran

theorem withEquihash_sproutAuthorizer {p base} (owned : JoinSplitProofAuthorizer p base) :
    JoinSplitProofAuthorizer p (withEquihash base) :=
  fun scope rows calls ran => owned scope rows calls (withEquihash_authorize_returned ran)

open JoinSplitPlan (Ed25519Deployment Ed25519Adapter signatureRevision)

/-- Only independently checked signature rows are asserted here. No
successful receipt of another job, including a Sprout proof, has to be
interpreted by a signature authority. -/
def JoinSplitSignatureAuthorizer (deployment : Ed25519Deployment) (backend : Backend Transport) : Prop :=
  ∀ scope receipts e, Returns (backend.authorize scope receipts) e →
    ∀ row ∈ e.receipts, ∀ observation, row.sproutSignature = some observation →
      deployment.supports scope.prepared.era = true ∧
        (deployment.adapter scope.prepared.era).Valid Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512
          ⟨signatureRevision scope.prepared.era, observation.publicKey, observation.signature, observation.sighash⟩

private theorem backendCore_signatureAuthorizer {p base mode}
    (selected : p.joinSplitSignatures = some mode) (issued : Returned (backendCore p) base) :
    JoinSplitSignatureAuthorizer mode.deployment base := by
  obtain ⟨_, _, issued⟩ := issued
  unfold backendCore at issued
  obtain ⟨_, _, _, continuation⟩ := returned_bind issued
  obtain ⟨_, _, _, returned⟩ := returned_bind continuation
  cases (EST.Out.ok.inj returned).1
  intro scope supplied calls returned row member observation seen
  obtain ⟨result, _, returned⟩ := transport_bind returned
  cases pure_returns returned
  obtain ⟨rows, made, enriched⟩ := result.property mode selected
  obtain ⟨original, listed, observed⟩ := enriched.signature member seen
  let jobs := externalJobs p.state (p.receiptMode.jobs scope)
  have normalized : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection supplied jobs = .ok rows := by
    change (JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection supplied jobs).mapError _ = .ok rows at made
    cases checked : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
        scope.commitments.projection supplied jobs with
    | error err => simp [checked, Except.mapError] at made
    | ok output => simpa [checked, Except.mapError] using made
  have verified := JoinSplitPlan.normalizeSignatures_verified normalized listed observed
  exact ⟨verified.1, (Ed25519Adapter.verify_eq_true_iff _ _).mp verified.2⟩

/-- The actual issued backend runs the configured Ed25519 gate, and Script
may only attach its own transcript to those already checked receipts. -/
theorem backend_signatureAuthorizer {p base mode}
    (selected : p.joinSplitSignatures = some mode)
    (issued : Returned (backend p) base) :
    JoinSplitSignatureAuthorizer mode.deployment base := by
  obtain ⟨s,t,issued⟩ := issued
  unfold backend at issued
  obtain ⟨core,u,concrete,returned⟩ := returned_bind (x := backendCore p) issued
  cases (EST.Out.ok.inj returned).1
  have owned := backendCore_signatureAuthorizer selected ⟨s,u,concrete⟩
  cases proof : p.proofRoute.enabled
  · simpa only [withSproutGroth16, proof, Bool.not_false, ↓reduceIte] using owned
  · intro scope supplied calls returned row member observation seen
    obtain ⟨rows, original, _, authorized, same⟩ := withSproutGroth16_returned proof returned
    have receipts : calls.receipts = original.receipts := by
      rw [same]
      unfold sealSproutProofSchedule
      split <;> rfl
    exact owned scope rows original authorized row (receipts ▸ member) observation seen

theorem withEquihash_signatureAuthorizer {deployment base} (owned : JoinSplitSignatureAuthorizer deployment base) :
    JoinSplitSignatureAuthorizer deployment (withEquihash base) :=
  fun scope rows calls ran => owned scope rows calls (withEquihash_authorize_returned ran)

/-- An inapplicable deployment returns before touching the backend or
running any checks on the candidate. -/
theorem attemptWith_unsupportedEra {p limit realize c x}
    (room : c.generation < limit) (unsupported : p.rejectsNextEra c.active.state = true) :
    attemptWith p limit realize c x = pure (.error .signatureDeployment) := by
  simp only [attemptWith, Nat.not_le_of_lt room, unsupported, ↓reduceIte]

/-- Read the issued backend and the named selector from the same attempt.
Neither a caught IO exception nor a failed entry guard creates a child. -/
theorem attemptWith_returned {p limit realize c x ok}
    (ran : Returned (attemptWith p limit realize c x) (.ok ok)) :
    ∃ original, Returned (backend p) original ∧
      Returns (selectedChecker p (realize original) c x) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold attemptWith at ran
  by_cases blocked : c.generation ≥ limit
  · simp only [blocked, ↓reduceIte] at ran
    cases ran
  · have applicable : p.rejectsNextEra c.active.state = false := by
      cases h : p.rejectsNextEra c.active.state
      · rfl
      · simp only [blocked, h, ↓reduceIte] at ran
        cases ran
    simp only [blocked, applicable, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨ret,_,ran,done⟩ := returned_bind ran
    have eq : ret = .error (.ok ok) ∨ ret = .ok (.ok ok) := by
      cases ret <;> cases (EST.Out.ok.inj done).1 <;> simp
    change EST.tryCatch _ _ s = _ at ran
    unfold EST.tryCatch at ran
    split at ran
    · rename_i result w entered
      cases ran
      obtain ⟨b,u,host,after⟩ := returned_bind entered
      obtain ⟨out,v,validate,done⟩ := returned_bind after
      cases out with
      | error => cases (EST.Out.ok.inj done).1; simp at eq
      | ok result =>
        cases result with
        | error => cases (EST.Out.ok.inj done).1; simp at eq
        | ok accepted =>
          have same : .error (.ok accepted) = ret := by
            dsimp only at done
            repeat' first
              | exact (EST.Out.ok.inj done).1
              | (obtain ⟨⟨⟩,_,_,last⟩ := returned_bind done; exact (EST.Out.ok.inj last).1)
              | split at done
          rcases eq with eq | eq
          · have owned := Except.ok.inj (Except.error.inj (same.trans eq))
            cases owned
            exact ⟨b,⟨s,u,host⟩,⟨u,v,validate⟩⟩
          · cases same.trans eq
    · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      simp at eq

theorem attemptWith_selectedLocal_returned {p limit realize c x ok}
    (selected : (p.actionMode != .native || p.localSapling.isSome) = true)
    (ran : Returned (attemptWith p limit realize c x) (.ok ok)) :
    ∃ original, Returned (backend p) original ∧
      Returns (validateLocalProofsM p.checkAction p.actionMode p.localSapling
        (realize original) p.script p.localSprout c x) (.ok ok) := by
  simpa only [selectedChecker, selected, ↓reduceIte] using attemptWith_returned ran

theorem attemptWith_local_returned {p limit realize c x ok} (localMode : p.actionMode ≠ .native)
    (ran : Returned (attemptWith p limit realize c x) (.ok ok)) :
    ∃ original, Returned (backend p) original ∧
      Returns (validateLocalProofsM p.checkAction p.actionMode p.localSapling
        (realize original) p.script p.localSprout c x) (.ok ok) :=
  attemptWith_selectedLocal_returned (by
    cases mode : p.actionMode with
    | native => exact False.elim (localMode mode)
    | localOnly | fullLocal | compare => rfl) ran

/-- Read the original preparation, the authorizer's actual exchange bundle,
the selected finisher and its successful postflight from the same return.
Both attached inventories are carried by the returned `Checked` value. -/
theorem validateLocalProofsM_returned {b check mode keys script localSprout c x} {ok : Checked c x}
    (ran : Returns (validateLocalProofsM check mode keys b script localSprout c x) (.ok ok)) :
    ∃ (scope : MixedBlockValidation.Prepared) (e : Exchanges Transport)
      (sprout : Option (MixedBlockValidation.SproutReady scope)) (token : Ironwood.Preauthorized check mode scope)
      (out : Ironwood.Finished check),
      Returns (prepareM b c x.source) (.ok scope) ∧
      (if localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout ∧
      Ironwood.preauthorize check mode scope = .ok token ∧
      Returns (b.authorize scope x.receipts) e ∧ script.check e.receipts = true ∧
      Returns (Ironwood.finishLocalProofsM check mode keys e.blake e.history e.note e.sapling
        b.job e.noteJob scope e.receipts sprout) (.ok out) ∧
      Returns (e.inspect (.ok out.result)) () ∧
      ∃ same : out.result = ok.result,
        ok.localAuthorization = same ▸ out.sapling ∧
        ok.localAction = same ▸ out.action.map (⟨check, ·⟩) := by
  unfold validateLocalProofsM at ran
  obtain ⟨prep,ready,ran⟩ := transport_bind ran
  cases prep with
  | error => cases pure_returns ran
  | ok scope =>
    dsimp only at ran
    split at ran
    · cases pure_returns ran
    · rename_i sprout sprouted
      split at ran
      · cases pure_returns ran
      · rename_i token preauthorized
        obtain ⟨e,auth,ran⟩ := transport_bind ran
        by_cases gate : script.check e.receipts = true
        · simp only [gate, ↓reduceIte] at ran
          obtain ⟨result,finished,ran⟩ := transport_bind ran
          cases result with
          | error err =>
            cases err with
            | sapling | action => cases pure_returns ran
            | validation =>
              obtain ⟨⟨⟩,_,ran⟩ := transport_bind ran
              cases pure_returns ran
          | ok out =>
            obtain ⟨⟨⟩,inspected,ran⟩ := transport_bind ran
            cases Except.ok.inj (pure_returns ran)
            rw [Ironwood.finishPreauthorizedM_eq token] at finished
            exact ⟨scope,e,sprout,token,out,ready,sprouted,preauthorized,auth,gate,finished,inspected,rfl,rfl,rfl⟩
        · simp only [gate] at ran
          cases pure_returns ran

end Zcash.Runtime.Historical.BranchProbe
