module

public import Zcash.Runtime.Historical.WorkerPreparation
import all Zcash.Runtime.Historical.WorkerPreparation
public import Zcash.Runtime.Historical.WorkerPreparationFrontiers
public import Zcash.Runtime.Historical.WorkerPreparationShaWire

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Commitments Zcash.Transaction.Digest.V5.Staged
open MixedBlockCommitments.Staged

/-- The selected physical transport limits. Calls and total hashed bytes
are separate additive demand and are not ordinary wire limits. -/
def Turn.Covered (t : Turn) : Prop :=
  t.traffic.wire ≤ 64 * 1024 * 1024 ∧
  t.traffic.blakeInput ≤ Blake2b256.Batch.maxInputBytes ∧ t.coordinates

def Schedule.Covered (s : Schedule α) : Prop := ∀ t ∈ s.turns, t.Covered

private theorem Schedule.covered_pure (a : α) : (pure a : Schedule α).Covered := by
  intro t hit
  cases hit

private theorem Schedule.covered_bind (s : Schedule α) (next : α → Schedule β)
    (first : s.Covered) (rest : (next s.value).Covered) : (s >>= next).Covered := by
  intro t hit
  rcases List.mem_append.mp hit with hl | hr
  · exact first t hl
  · exact rest t hr

private theorem sha_value (p : Interpreters) (b : Backend Transport) (qs) :
    (shaTurn p b qs).value = Sha256.Batch.ideal p.sha qs := rfl

private theorem blake_value (p : Interpreters) (b : Backend Transport) (qs) :
    (blakeTurn p b qs).value = Blake2b256.Batch.ideal p.blake qs := rfl

private theorem sum_const {α : Type} (items : List α) (f : α → Nat) (k : Nat)
    (h : ∀ a ∈ items, f a = k) : (items.map f).sum = k * items.length := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have head := h a (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    simp [head,tail,Nat.mul_succ,Nat.add_comm]

private theorem fold_max {α : Type} (items : List α) (size : α → Nat) {init cap : Nat}
    (lo : init ≤ cap) (hi : ∀ r ∈ items, size r ≤ cap) :
    items.foldl (fun n r => max n (size r)) init ≤ cap := by
  induction items generalizing init with
  | nil => exact lo
  | cons r rs ih =>
    exact ih (max_le lo (hi r (by simp))) (fun a ha => hi a (by simp [ha]))

variable (p : Interpreters) (b : Backend Transport)

private theorem sha_covered (qs : List Sha256.Batch.Request)
    (abi : ∀ r ∈ qs, r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧ LegacyIdentity.StageABI r.stage)
    (bytes : (qs.map (·.input.size)).sum ≤ 8388608) (width : qs.length ≤ 262144) :
    (shaTurn p b qs).Covered := by
  have enc := LegacyIdentity.encoded_le qs abi
  intro t hit
  have same := List.mem_singleton.mp hit
  subst t
  refine ⟨?_,Nat.zero_le _,abi⟩
  change shaWireBytes qs ≤ _
  unfold shaWireBytes
  split
  · omega
  · omega

private theorem blake_covered (qs : List Blake2b256.Batch.Request)
    (each : ∀ r ∈ qs, r.input.size ≤ Blake2b256.Batch.maxInputBytes ∧ SignatureDigest.requestInRange r = true ∧
      r.signingRequest = none)
    (small : 2 + 2 * InputBytes qs + 320 * qs.length ≤ 64 * 1024 * 1024) :
    (blakeTurn p b qs).Covered := by
  have abi := fun r mem => (each r mem).2.1
  have enc := Nat.le_trans (SignatureDigest.encoded_le_tight qs abi) small
  have mode : saplingDigestBatch qs = false := by
    cases qs with
    | nil => rfl
    | cons h t =>
      simp [saplingDigestBatch, (each h (by simp)).2.2]
  intro t hit
  have same := List.mem_singleton.mp hit
  subst t
  refine ⟨?_,fold_max qs _ (Nat.zero_le _) (fun r mem => (each r mem).1),?_⟩
  · change blakeWireBytes qs ≤ _
    unfold blakeWireBytes
    split
    · omega
    · exact enc
  · exact ⟨⟨List.all_eq_true.mpr abi,fun r h => (each r h).1,enc⟩, mode⟩

private theorem frontier_covered {scope} (abi : ScopeABI scope) {fuel w}
    (fits : w.Fits Blake2b256.Batch.maxInputBytes) (bytes : Work.payload w ≤ 31000000)
    (width : w.weight ≤ 32) :
    (runWorkM (blakeTurn p b) scope Blake2b256.Batch.maxInputBytes fuel w).Covered := by
  induction fuel generalizing w with
  | zero => cases w <;> exact Schedule.covered_pure _
  | succ fuel ih =>
    cases w with
    | done => exact Schedule.covered_pure _
    | hash st person a cs suffix =>
      let w := Work.hash st person a cs suffix
      let layer := w.layer scope
      have bounds : LayerExtent layer
          (fun out => out.Fits Blake2b256.Batch.maxInputBytes ∧ Work.payload out ≤ Work.payload w ∧
            out.weight ≤ w.weight) (Work.payload w) w.weight Blake2b256.Batch.maxInputBytes :=
        work_layer_extent scope abi w fits
      have all : layer.requests.all (fun r => decide (r.input.size ≤ Blake2b256.Batch.maxInputBytes)) = true :=
        List.all_eq_true.mpr (fun r mem => decide_eq_true (bounds.requests r mem).1)
      have check : Blake2b256.Batch.planWithin layer.requests = .ok layer.requests := by
        simp [Blake2b256.Batch.planWithin, layer, all]
      simp only [runWorkM]
      have check' : Blake2b256.Batch.planWithin (Work.layer scope (.hash st person a cs suffix)).requests =
          .ok layer.requests := check
      rw [check']
      cases first : layer.requests with
      | nil => exact Schedule.covered_pure _
      | cons q qs =>
        apply Schedule.covered_bind
        · apply blake_covered p b (q :: qs)
          · simpa only [first] using bounds.requests
          · have size := bounds.bytes
            have len := bounds.width
            rw [← first]
            exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2
              (Nat.le_trans size bytes)) 2) (Nat.mul_le_mul_left 320 (Nat.le_trans len width))) (by decide)
        · simp only [blake_value]
          split
          · exact Schedule.covered_pure _
          · split
            · rename_i remaining eq
              obtain ⟨after,payload,weight⟩ := bounds.fill _ _ _ eq
              exact ih after (Nat.le_trans payload bytes) (Nat.le_trans weight width)
            · exact Schedule.covered_pure _

private theorem digest_covered {scope} (abi : ScopeABI scope) {node} (extent : DigestEnvelope node) :
    (runM (blakeTurn p b) scope node).Covered :=
  frontier_covered p b abi extent.1 extent.2.1 extent.2.2

private theorem transactions_covered (rows : List MixedBlockProjection.PlannedTransaction) (ids) (i : Nat)
    (job : b.job < 2 ^ 64) (ord : i + rows.length < 2 ^ 64)
    (extent : ∀ r ∈ rows, OccurrenceEnvelope r) :
    (projectTransactionsM (blakeTurn p b) b.job i rows ids).Covered := by
  induction rows generalizing ids i with
  | nil => cases ids <;> exact Schedule.covered_pure _
  | cons r rs ih =>
    have first := extent r (by simp)
    have next (ids) := ih ids (i + 1) (by simp only [List.length_cons] at ord; omega)
      (fun r mem => extent r (by simp [mem]))
    have thisOrd : i < 2 ^ 64 := by omega
    cases r with
    | preV5 =>
      cases ids with
      | nil => exact Schedule.covered_pure _
      | cons =>
        simp only [projectTransactionsM]
        apply Schedule.covered_bind _ _ (next _)
        split <;> exact Schedule.covered_pure _
    | v5 | v6 =>
      have zero : 0 < 2 ^ 64 := by decide
      have abi : ScopeABI ⟨b.job,i,0,none,none⟩ := ⟨job,thisOrd,zero,rfl,Or.inl rfl⟩
      have abi6 : ScopeABI (Zcash.Transaction.Digest.V6.Staged.scope b.job i 0 none) :=
        ⟨job,thisOrd,zero,rfl,Or.inr rfl⟩
      simp only [projectTransactionsM]
      apply Schedule.covered_bind _ _ (digest_covered p b (by first | exact abi | exact abi6) first.1)
      split
      · exact Schedule.covered_pure _
      · apply Schedule.covered_bind _ _ (digest_covered p b (by first | exact abi | exact abi6) first.2.1)
        split
        · exact Schedule.covered_pure _
        · apply Schedule.covered_bind _ _ (next _)
          split <;> exact Schedule.covered_pure _

private theorem sha_single (job : b.job < 2 ^ 64) (stage : Sha256.Batch.Stage)
    (level : LegacyIdentity.StageABI stage) {input : ByteArray} (size : input.size ≤ 2000000) :
    (shaTurn p b [Sha256.Batch.request b.job stage 0 input]).Covered := by
  apply sha_covered p b
  · intro r found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨job,show 0 < 2 ^ 64 by decide, level⟩
  · simp [Sha256.Batch.request]; omega
  · simp

private theorem fingerprint_covered (plan : MixedBlockProjection.Plan)
    (size : (rawBytes plan).size ≤ maxRawBytes) (job : b.job < 2 ^ 64) :
    (fingerprintM (shaTurn p b) b.job plan).Covered := by
  unfold fingerprintM
  apply Schedule.covered_bind
  · unfold Sha256.Batch.runSingleDigestM
    split
    · apply Schedule.covered_bind _ _ (sha_single p b job .blockFingerprint trivial size)
      simp only [sha_value, Sha256.Batch.planAt,
        Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful p.sha _), List.map_cons, List.map_nil]
      exact Schedule.covered_pure _
    · exact Schedule.covered_pure _
  · split <;> exact Schedule.covered_pure _

private theorem header_covered (plan : MixedBlockProjection.Plan)
    (size : (headerBytes plan).size ≤ 2000000) (job : b.job < 2 ^ 64) :
    (headerM (shaTurn p b) b.job plan).Covered := by
  unfold headerM Sha256.Batch.runDoubleAtM
  apply Schedule.covered_bind
  · split
    · apply Schedule.covered_bind _ _ (sha_single p b job (.first .blockHeader) trivial size)
      simp only [sha_value, Sha256.Batch.planAt, headerBytes,
        Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful p.sha _), List.map_cons, List.map_nil]
      apply Schedule.covered_bind
      · let d : Sha256.Digest := p.sha (headerBytes plan)
        have sz : d.val.size ≤ 2000000 := by rw [d.property]; decide
        exact sha_single p b job (.second .blockHeader) trivial sz
      · split <;> exact Schedule.covered_pure _
    · exact Schedule.covered_pure _
  · split <;> exact Schedule.covered_pure _

private theorem legacy_counts (rows : List MixedBlockProjection.PlannedTransaction) (index : Nat) :
    (legacyInputs index rows).length ≤ rows.length ∧
      ∀ r ∈ legacyInputs index rows, r.1 < index + rows.length := by
  induction rows generalizing index with
  | nil => simp [legacyInputs]
  | cons r rs ih =>
    obtain ⟨len,ords⟩ := ih (index + 1)
    cases r with
    | preV5 =>
      simp only [legacyInputs, List.length_cons]
      refine ⟨by omega,?_⟩
      intro r hit
      rcases List.mem_cons.mp hit with rfl | rest
      · simp
      · have := ords r rest
        omega
    | v5 | v6 =>
      simp only [legacyInputs, List.length_cons]
      exact ⟨by omega,fun x hit => by have := ords x hit; omega⟩

private theorem sha_second_atoms (job : b.job < 2 ^ 64) (domain : Sha256.Batch.Domain)
    (stage : LegacyIdentity.StageABI (.second domain)) (ds : List Sha256.Digest)
    (width : ds.length ≤ 262144) :
    (shaTurn p b (Sha256.Batch.planSecond b.job domain ds)).Covered := by
  apply sha_covered p b
  · intro r mem
    obtain ⟨i,inside,rfl⟩ := List.mem_mapIdx.mp mem
    exact ⟨job,by change i < 2 ^ 64; omega,stage⟩
  · have eq := congrArg (fun xs : List ByteArray => (xs.map ByteArray.size).sum)
      (Sha256.Batch.planSecond_inputs b.job domain ds)
    simp only [List.map_map, Function.comp_def] at eq
    rw [eq, sum_const ds (·.val.size) 32 (fun d _ => d.property)]
    omega
  · simpa [Sha256.Batch.planSecond] using width

private theorem legacy_covered (plan : MixedBlockProjection.Plan)
    (size : ((legacyInputs 0 plan.transactions).map (fun r => r.2.size)).sum ≤ 2000000)
    (count : plan.transactions.length ≤ 262144) (job : b.job < 2 ^ 64) :
    (Sha256.Batch.runDoubleIndexedM (shaTurn p b) b.job .transactions
      (legacyInputs 0 plan.transactions)).Covered := by
  let inputs := legacyInputs 0 plan.transactions
  let first := Sha256.Batch.planIndexed b.job (.first .transactions) inputs
  obtain ⟨len,ords⟩ := legacy_counts plan.transactions 0
  have reqs : first.length ≤ 262144 := by
    change (inputs.map _).length ≤ _
    rw [List.length_map]
    exact Nat.le_trans len count
  have requestABI : ∀ r ∈ first, r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧ LegacyIdentity.StageABI r.stage := by
    intro r found
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp found
    have order := ords i hit
    exact ⟨job,by change i.1 < 2 ^ 64; omega,True.intro⟩
  unfold Sha256.Batch.runDoubleIndexedM
  split
  · apply Schedule.covered_bind
    · exact sha_covered p b first requestABI (by
        have eq := congrArg (fun xs : List ByteArray => (xs.map ByteArray.size).sum)
          (Sha256.Batch.planIndexed_inputs b.job (.first .transactions) inputs)
        simp only [List.map_map, Function.comp_def] at eq
        change ((Sha256.Batch.planIndexed b.job (.first .transactions) inputs).map (·.input.size)).sum ≤ _
        rw [eq]
        exact Nat.le_trans size (by decide))
        reqs
    · simp only [sha_value, Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful p.sha _)]
      let second := Sha256.Batch.planSecondIndexed .transactions first (first.map fun r => p.sha r.input)
      have bound : second.length ≤ 262144 := by
        simpa [second,Sha256.Batch.planSecondIndexed] using reqs
      have each (r) (hit : r ∈ second) : r.input.size = 32 ∧ r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧
          LegacyIdentity.StageABI r.stage := by
        obtain ⟨⟨input,digest⟩,mem,rfl⟩ := List.mem_map.mp hit
        have old := requestABI input (List.of_mem_zip mem).1
        exact ⟨digest.property,old.1,old.2.1,True.intro⟩
      have total : (second.map (·.input.size)).sum ≤ 8388608 := by
        rw [sum_const second (·.input.size) 32 (fun x mem => (each x mem).1)]
        omega
      split
      · apply Schedule.covered_bind _ _ (sha_covered p b second (fun r h => (each r h).2) total bound)
        split <;> exact Schedule.covered_pure _
      · exact Schedule.covered_pure _
  · exact Schedule.covered_pure _

private theorem parent_batch_covered (job : b.job < 2 ^ 64) (level : Nat) (levelBound : level < 2 ^ 64)
    (inputs : List ByteArray) (count : inputs.length ≤ 131072) (sizes : ∀ a ∈ inputs, a.size = 64) :
    (Sha256.Batch.runDoubleM (shaTurn p b) b.job (.merkle level) inputs).Covered := by
  let first := Sha256.Batch.plan b.job (.first (.merkle level)) inputs
  have shape := Sha256.Batch.plan_inputs b.job (.first (.merkle level)) inputs
  have len : first.length = inputs.length := List.length_mapIdx
  have bound : Sha256.Batch.planWithin b.job (.first (.merkle level)) inputs = .ok first := by
    have all : inputs.all (fun a => decide (a.size ≤ Sha256.Batch.maxInputBytes)) = true := by
      apply List.all_eq_true.mpr
      intro a mem
      rw [sizes a mem]
      decide
    simp [Sha256.Batch.planWithin, all, first]
  unfold Sha256.Batch.runDoubleM
  rw [bound]
  apply Schedule.covered_bind
  · apply sha_covered p b first
    · intro r hit
      obtain ⟨i,inside,rfl⟩ := List.mem_mapIdx.mp hit
      exact ⟨job,by change i < 2 ^ 64; omega,levelBound⟩
    · have eq := congrArg (fun xs : List ByteArray => (xs.map ByteArray.size).sum) shape
      simp only [List.map_map, Function.comp_def] at eq
      rw [eq, sum_const inputs ByteArray.size 64 sizes]
      omega
    · omega
  · simp only [sha_value, Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful p.sha _)]
    have secondLen : (first.map fun r => p.sha r.input).length ≤ 262144 := by
      rw [List.length_map,len]
      omega
    apply Schedule.covered_bind _ _ (sha_second_atoms p b job (.merkle level) levelBound _ secondLen)
    exact Schedule.covered_pure _

private theorem tree_covered (job : b.job < 2 ^ 64) (fuel level : Nat) (mutated : Bool)
    (nodes : List Zcash.Types.Hash32) (count : nodes.length ≤ 262144) (levelBound : level + fuel < 2 ^ 64) :
    (TransactionMerkle.reduceBatchesM (shaTurn p b) b.job fuel level mutated nodes).Covered := by
  induction fuel generalizing level mutated nodes with
  | zero => cases nodes with
    | nil => exact Schedule.covered_pure _
    | cons h t => cases t <;> exact Schedule.covered_pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x, _ | ⟨y,ys⟩⟩
    · exact Schedule.covered_pure _
    · exact Schedule.covered_pure _
    let nodes := x :: y :: ys
    change nodes.length ≤ 262144 at count
    have parents : (TransactionMerkle.parentInputs nodes).length ≤ 131072 := by
      rw [TransactionMerkle.parentInputs_length]
      omega
    have sz : ∀ input ∈ TransactionMerkle.parentInputs nodes, input.size = 64 :=
      fun input hit => TransactionMerkle.parentInputs_size _ hit
    simp only [TransactionMerkle.reduceBatchesM]
    apply Schedule.covered_bind _ _ (parent_batch_covered p b job _ (by omega) _ parents sz)
    have pureRound : (Sha256.Batch.runDoubleM (shaTurn p b) b.job (.merkle level)
        (TransactionMerkle.parentInputs nodes)).value = .ok (TransactionMerkle.round p.sha nodes) := by
      rw [(WorkerPreparation.parents p b _ _ _).1]
      exact Sha256.Batch.runDouble_truthful p.sha _ _ _ _ (fun input mem => by rw [sz input mem]; decide)
        (Sha256.Batch.ideal_truthful p.sha)
    have round' : (Sha256.Batch.runDoubleM (shaTurn p b) b.job (.merkle level)
        (TransactionMerkle.parentInputs (x :: y :: ys))).value = .ok (TransactionMerkle.round p.sha nodes) :=
      pureRound
    rw [round']
    apply ih
    · rw [TransactionMerkle.round_length]; omega
    · omega

private theorem auth_parent_shape (job level ordinal : Nat) (nodes : List Zcash.Types.Hash32) :
    (AuthorizationMerkle.parentRequests job level ordinal nodes).length = nodes.length / 2 ∧
      ∀ r ∈ AuthorizationMerkle.parentRequests job level ordinal nodes,
        r.input.size = 64 ∧ r.job = job ∧ r.occurrence = level ∧ r.index < ordinal + nodes.length / 2 ∧
          r.signingRequest = none ∧ r.version = none := by
  match nodes with
  | [] => simp [AuthorizationMerkle.parentRequests]
  | [_] => simp [AuthorizationMerkle.parentRequests]
  | x :: y :: ys =>
    obtain ⟨len,rest⟩ := auth_parent_shape job level (ordinal + 1) ys
    simp only [AuthorizationMerkle.parentRequests,List.length_cons,len]
    refine ⟨by omega,?_⟩
    intro r found
    rcases List.mem_cons.mp found with rfl | found
    · refine ⟨AuthorizationMerkle.parentInput_size _ _,rfl,rfl,?_,rfl,rfl⟩
      change ordinal < ordinal + (ys.length + 1 + 1) / 2
      omega
    · obtain ⟨i,j,o,k,s,v⟩ := rest r found
      exact ⟨i,j,o,by omega,s,v⟩
termination_by nodes.length

private theorem padded_covered (job : b.job < 2 ^ 64) (fuel level : Nat) (nodes : List Zcash.Types.Hash32)
    (count : nodes.length ≤ 262144) (levelBound : level + fuel < 2 ^ 64) :
    (AuthorizationMerkle.reducePaddedM (blakeTurn p b) b.job fuel level nodes).Covered := by
  induction fuel generalizing level nodes with
  | zero => cases nodes with
    | nil => exact Schedule.covered_pure _
    | cons h t => cases t <;> exact Schedule.covered_pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x, _ | ⟨y,ys⟩⟩
    · exact Schedule.covered_pure _
    · exact Schedule.covered_pure _
    let nodes := x :: y :: ys
    change nodes.length ≤ 262144 at count
    let requests := AuthorizationMerkle.parentRequests b.job level 0 nodes
    have ⟨len,shape⟩ := auth_parent_shape b.job level 0 nodes
    have width : requests.length ≤ 131072 := by
      change requests.length = nodes.length / 2 at len
      omega
    have each (r) (mem : r ∈ requests) :
        r.input.size ≤ Blake2b256.Batch.maxInputBytes ∧ SignatureDigest.requestInRange r = true ∧
          r.signingRequest = none := by
      obtain ⟨i,j,o,k,s,v⟩ := shape r mem
      refine ⟨by rw [i]; decide, (SignatureDigest.requestInRange_iff r).mpr ⟨?_,?_,?_,?_,?_⟩,s⟩
      · simpa only [j] using job
      · rw [o]; omega
      · omega
      · simp [s]
      · simp [SignatureDigest.versionInScope,s,v]
    have bytes : InputBytes requests = 64 * requests.length :=
      sum_const requests (·.input.size) 64 (fun r mem => (shape r mem).1)
    simp only [AuthorizationMerkle.reducePaddedM]
    apply Schedule.covered_bind _ _ (blake_covered p b requests each (by omega))
    have result : Blake2b256.Batch.check (AuthorizationMerkle.parentRequests b.job level 0 (x :: y :: ys))
        (blakeTurn p b requests).value = .ok (requests.map fun r => p.blake r.personalization r.input) :=
      Blake2b256.Batch.check_truthful (Blake2b256.Batch.ideal_truthful p.blake requests)
    rw [result]
    apply ih
    · simp only [List.length_map]
      exact Nat.le_trans width (by decide)
    · omega

private theorem authorization_covered (job : b.job < 2 ^ 64) (leaves : List Zcash.Types.Hash32) :
    (AuthorizationMerkle.reduceM (blakeTurn p b) b.job leaves MixedBlockCommitments.maxPaddedLeaves).Covered := by
  unfold AuthorizationMerkle.reduceM
  split
  · exact Schedule.covered_pure _
  · rename_i nonempty
    split
    · rename_i bounded
      apply padded_covered p b job
      · rw [(AuthorizationMerkle.padding_paddedLeaves leaves nonempty).width]
        exact bounded
      · exact Nat.lt_of_le_of_lt (by simpa only [Nat.zero_add] using bounded) (by decide)
    · exact Schedule.covered_pure _

private theorem scheduled_covered {x : Input} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨x.raw,0,x.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (envelope : PlanEnvelope plan) (job : b.job < 2 ^ 64) : (demand p b x).Covered := by
  have countBound : plan.view.transactions.length ≤ 262144 := by
    unfold MixedBlockCommitments.checkCount at count
    split at count
    · contradiction
    · split at count
      · contradiction
      · rename_i bound
        exact Nat.le_of_not_gt bound
  have ledgers : plan.transactions.length ≤ 262144 := envelope.length.symm ▸ countBound
  unfold demand decodeExactM
  rw [preflight_success planned count envelope.resource]
  apply Schedule.covered_bind _ _ (fingerprint_covered p b plan envelope.resource.1 job)
  split
  · exact Schedule.covered_pure _
  · rename_i fp _
    apply Schedule.covered_bind _ _ (header_covered p b plan envelope.headerBytes job)
    split
    · exact Schedule.covered_pure _
    · rename_i hash _
      apply Schedule.covered_bind _ _ (legacy_covered p b plan envelope.legacyBytes ledgers job)
      have ids : (Sha256.Batch.runDoubleIndexedM (shaTurn p b) b.job .transactions
          (legacyInputs 0 plan.transactions)).value = .ok (expectedLegacyIdentities p.sha 0 plan.transactions) := by
        rw [(WorkerPreparation.identities p b _ _ _).1, ← legacyInputs_hashes]
        exact Sha256.Batch.runDoubleIndexed_truthful p.sha _ _ _ _ envelope.resource.2.2.1
          (Sha256.Batch.ideal_truthful p.sha)
      rw [ids]
      apply Schedule.covered_bind _ _ (transactions_covered p b _ _ _ job (by omega) envelope.occurrence)
      have txs : (projectTransactionsM (blakeTurn p b) b.job 0 plan.transactions
          (expectedLegacyIdentities p.sha 0 plan.transactions)).value =
          .ok (MixedBlockProjection.projectTransactions p.sha p.blake 0 plan.transactions) := by
        rw [(WorkerPreparation.transactions p b _ _ _ _).1]
        exact projectTransactionsM_truthful p.blake _ (Blake2b256.Batch.ideal_truthful p.blake)
          _ _ _ envelope.resource.2.2.2 p.sha
      rw [txs]
      let projection := plan.project p.sha p.blake
      have source := MixedBlockProjection.planExact_project_source p.sha p.blake planned
      have tl : projection.transactionLeaves.length ≤ 262144 := source.transactionLeaves_length.symm ▸ countBound
      have levelBound : 0 + projection.transactionLeaves.length < 2 ^ 64 := by omega
      apply Schedule.covered_bind _ _ (tree_covered p b job _ 0 false _ tl levelBound)
      split
      · exact Schedule.covered_pure _
      · apply Schedule.covered_bind _ _ (authorization_covered p b job _)
        split <;> exact Schedule.covered_pure _

/-- The selected preparation turns fit the actual native request allowance
and the concrete local BLAKE input contract. Only the original block byte
limit and the issued job's ABI width supplement the independent pure source. -/
theorem demand_from_source {c : Controller} {x : Input} {scope : MixedBlockValidation.Prepared}
    (source : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.raw,0,x.raw.size⟩ x.receivedAt = .ok scope)
    (small : x.raw.size ≤ Zcash.Types.maxBlockBytes) (job : b.job < 2 ^ 64) :
    (demand p b x).Covered := by
  have front : MixedBlockValidation.nu8Preflight c.active.state = false := by
    cases eq : MixedBlockValidation.nu8Preflight c.active.state <;>
      simp [MixedBlockValidation.prepare,eq,bind,Except.bind] at source ⊢
  simp only [MixedBlockValidation.prepare,front,Bool.false_eq_true,↓reduceIte,bind,Except.bind] at source
  cases decoded : MixedBlockCommitments.decodeExact p.sha p.blake ⟨x.raw,0,x.raw.size⟩ with
  | error e => simp [decoded] at source
  | ok r =>
    cases planned : MixedBlockProjection.planExact ⟨x.raw,0,x.raw.size⟩ with
    | error e => simp [MixedBlockCommitments.decodeExact,planned,bind,Except.bind] at decoded
    | ok plan =>
      cases count : MixedBlockCommitments.checkCount plan.view.transactions.length with
      | error e => simp [MixedBlockCommitments.decodeExact,planned,count,bind,Except.bind] at decoded
      | ok =>
        obtain ⟨wire,framed⟩ := MixedBlockProjection.planExact_sound planned
        exact scheduled_covered p b planned count (plan_envelope p.blake wire framed small) job

/-- The independent preparation specification fixes a successful source
decoding plan and the allowances of its actual primitive schedule. Neither
staged nor pure worker success is an input to this theorem. -/
theorem scheduled_from_accepted {c : Controller} {x : Input} {scope : MixedBlockValidation.Prepared}
    (source : MixedBlockValidation.PreparedSource p.sha p.blake c.active.state
      ⟨x.raw,0,x.raw.size⟩ x.receivedAt scope) (job : b.job < 2 ^ 64) :
    ∃ plan result, MixedBlockProjection.planExact ⟨x.raw,0,x.raw.size⟩ = .ok plan ∧
      PlanEnvelope plan ∧ (demand p b x).value = .ok result ∧
      MixedBlockCommitments.Source p.sha p.blake ⟨x.raw,0,x.raw.size⟩ result ∧ (demand p b x).Covered := by
  obtain ⟨plan,txs,wire,framed,roles,same⟩ := source.commitments.projection
  have original : BlockProjection.originalBlockBytes plan.view = x.raw := by
    simpa [ByteArray.extract_zero_size] using BlockProjection.originalBlockBytes_eq wire
  have shape := source.admission.shape
  rw [same] at shape
  have small : x.raw.size ≤ Zcash.Types.maxBlockBytes := by
    have size := shape.1
    change (BlockProjection.originalBlockBytes plan.view).size ≤ _ at size
    rwa [original] at size
  have nonempty : plan.view.transactions.length ≠ 0 := by
    intro hn
    have len : plan.transactions.length = plan.view.transactions.length := by
      simpa using congrArg List.length framed
    have txLen := roles.length
    have eq : txs.length = 0 := by omega
    exact shape.2.1 (List.length_eq_zero_iff.mp eq)
  have length := block_occurrence_bound wire small
  have count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
    simp [MixedBlockCommitments.checkCount, nonempty, Nat.not_lt_of_ge length]
  have planned := MixedBlockProjection.planExact_complete wire framed
  have envelope := plan_envelope p.blake wire framed small
  obtain ⟨result,decoded,originalResult⟩ := MixedBlockCommitments.decodeExact_complete p.sha p.blake
    ⟨plan,wire,framed,Nat.zero_lt_of_ne_zero nonempty,length⟩
  have staged := (decodeExactM_truthful p.sha p.blake _ _ b.job planned count envelope.resource
    (Sha256.Batch.ideal_truthful p.sha) (Blake2b256.Batch.ideal_truthful p.blake) result).mpr decoded
  exact ⟨plan,result,planned,envelope,(WorkerPreparation.decode p b x).1.trans staged,originalResult,
    scheduled_covered p b planned count envelope job⟩

theorem demand_from_accepted {c : Controller} {x : Input} {scope : MixedBlockValidation.Prepared}
    (source : MixedBlockValidation.PreparedSource p.sha p.blake c.active.state
      ⟨x.raw,0,x.raw.size⟩ x.receivedAt scope) (job : b.job < 2 ^ 64) :
    (demand p b x).Covered := by
  obtain ⟨_,_,_,_,_,_,covered⟩ := scheduled_from_accepted p b (c := c) source job
  exact covered

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation
