module

-- Reuse the staged equations and their original private match proofs.
import all Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
import all Zcash.Validation.Historical.ScriptDigestProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinishProofs
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStaged
public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Primitives.Blake2b256.Batch.Proofs
public import Zcash.Primitives.Sha256.Batch.Proofs

/-! Historical staged IO correspondence, adapted from the NU8 historical
readback. Successful stages can be replayed against the interpreted
primitives: refused calls never acquire a meaning or feed a continuation. -/

@[expose] public section

namespace Zcash.Runtime.Historical.BranchStagedIO

open Zcash.Validation.Historical Zcash.Primitives
open Zcash.Runtime.Historical.BranchProbe (Returns transport_bind pure_returns)

variable {failure : Type} {hash : Blake2b256.Interpretation}

local notation "Transport" => ExceptT failure IO

/-- A transport or staged refusal cannot create a successful model result. -/
def Success (x : Transport (Except ε α)) (y : Except ε α) : Prop :=
  ∀ a, Returns x (.ok a) → y = .ok a

private theorem success_pure (a : Except ε α) : Success (failure := failure) (pure a) a :=
  fun _ h => pure_returns h

private theorem success_bind {x : Transport (Except ε α)} {p : Except ε α}
    {f : Except ε α → Transport (Except δ β)} {g : Except ε α → Except δ β}
    (first : Success x p) (next : ∀ a, Success (f (.ok a)) (g (.ok a)))
    (refused : ∀ e b, ¬ Returns (f (.error e)) (.ok b)) :
    Success (x >>= f) (show Id (Except δ β) from p >>= g) := by
  intro b r
  obtain ⟨a,ha,rest⟩ := transport_bind r
  cases a with
  | error e => exact False.elim (refused e b rest)
  | ok a =>
    have eq := first a ha
    subst p
    exact next a b rest

local macro "stage " h:term : tactic =>
  `(tactic| (apply success_bind $h; case refused => intro _ _ bad; cases pure_returns bad))

private theorem success_map {x : Transport (Except ε α)} {p : Except ε α}
    (first : Success x p) (f : α → β) (e : ε → δ) :
    Success (do let a ← x; pure ((a.map f).mapError e))
      (show Id (Except δ β) from do let a ← p; pure ((a.map f).mapError e)) := by
  intro b r
  obtain ⟨a,ha,rest⟩ := transport_bind r
  cases a with
  | error => cases pure_returns rest
  | ok a =>
    have eq := first a ha
    subst p
    exact pure_returns rest

private theorem value_bind {x : Transport α} {p : α} {f : α → Transport (Except ε β)} {g : α → Except ε β}
    (first : ∀ a, Returns x a → p = a) (next : ∀ a, Success (f a) (g a)) :
    Success (x >>= f) (show Id (Except ε β) from p >>= g) := by
  intro b r
  obtain ⟨a,ha,rest⟩ := transport_bind r
  cases first a ha
  exact next p b rest

/-- SHA responses refine the selected digest interpretation, with their
complete original request association. -/
def ShaReplies (sha : Sha256.Interpretation) (send : List Sha256.Batch.Request → Transport (List Sha256.Batch.Reply)) : Prop :=
  ∀ request reply, Returns (send request) reply → Sha256.Batch.ideal sha request = reply

/-- The historical Script replay comparator may refuse a changed batch by
returning no replies. Only a batch that passes association can feed a
continuation, so refusal does not require a fictitious digest. -/
def BlakeReplies (hash : Blake2b256.Interpretation) (send : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)) : Prop :=
  ∀ req reply d, Returns (send req) reply → Blake2b256.Batch.check req reply = .ok d →
    Blake2b256.Batch.check req ((Blake2b256.Batch.ideal hash) req) = .ok d

private theorem blake_bind {send} (law : BlakeReplies hash send)
    (req : List Blake2b256.Batch.Request) {f : List Blake2b256.Digest → Transport (Except ε α)}
    {g : List Blake2b256.Digest → Except ε α} {err : Blake2b256.Batch.Error → ε}
    (next : ∀ a, Success (f a) (g a)) :
    Success (do
      match Blake2b256.Batch.check req (← send req) with
      | .error e => pure (.error (err e))
      | .ok a => f a)
    (match Blake2b256.Batch.check req ((Blake2b256.Batch.ideal hash) req) with
      | .error e => .error (err e)
      | .ok a => g a) := by
  intro b r
  obtain ⟨reply,hr,rest⟩ := transport_bind r
  cases h : Blake2b256.Batch.check req reply with
  | error e => simp only [h] at rest; cases pure_returns rest
  | ok d => simpa only [law req reply d hr h] using next d b (by simpa only [h] using rest)

private theorem reply_step {x : Transport α} {p : α}
    {f : α → Transport (Except ε β)} {g : α → Except ε β}
    (next : ∀ r, Returns x r → Success (f r) (g p)) :
    Success (x >>= f) (show Id (Except ε β) from p >>= g) := by
  intro b run
  obtain ⟨r,returned,done⟩ := transport_bind run
  exact next r returned b done

namespace Sha

open Sha256.Batch

private theorem single {s sha} (law : ShaReplies (failure := failure) sha s) (j stage i input) :
    Success (runSingleDigestM s j stage i input) (runSingleDigestM (m := Id) (ideal sha) j stage i input) := by
  unfold runSingleDigestM
  split
  · apply value_bind (law _)
    intro rs
    split <;> exact success_pure _
  · exact success_pure _

private theorem doubleAt {s sha} (law : ShaReplies (failure := failure) sha s) (j domain i input) :
    Success (runDoubleAtM s j domain i input) (runDoubleAtM (m := Id) (ideal sha) j domain i input) := by
  unfold runDoubleAtM
  split
  · apply value_bind (law _)
    intro rs
    split
    · exact success_pure _
    · apply value_bind (law _)
      intro rs
      split <;> exact success_pure _
    · exact success_pure _
  · exact success_pure _

private theorem doubleIndexed {s sha} (law : ShaReplies (failure := failure) sha s) (j domain inputs) :
    Success (runDoubleIndexedM s j domain inputs) (runDoubleIndexedM (m := Id) (ideal sha) j domain inputs) := by
  unfold runDoubleIndexedM
  split
  · apply value_bind (law _)
    intro rs
    split
    · exact success_pure _
    · dsimp only
      split
      · apply value_bind (law _)
        intro rs
        split <;> exact success_pure _
      · exact success_pure _
  · exact success_pure _

private theorem double {s sha} (law : ShaReplies (failure := failure) sha s) (j domain inputs) :
    Success (runDoubleM s j domain inputs) (runDoubleM (m := Id) (ideal sha) j domain inputs) := by
  unfold runDoubleM
  split
  · exact success_pure _
  · apply value_bind (law _)
    intro rs
    split
    · exact success_pure _
    · apply value_bind (law _)
      intro rs
      exact success_pure _

end Sha

private theorem transactionMerkle {s sha} (law : ShaReplies (failure := failure) sha s) (j fuel level mutated nodes) :
    Success (Zcash.Commitments.TransactionMerkle.reduceBatchesM s j fuel level mutated nodes)
      (Zcash.Commitments.TransactionMerkle.reduceBatchesM (m := Id) (Sha256.Batch.ideal sha) j fuel level mutated nodes) := by
  induction fuel generalizing level mutated nodes with
  | zero => cases nodes with
    | nil => exact success_pure _
    | cons h tail => cases tail <;> exact success_pure _
  | succ fuel ih =>
    cases nodes with
    | nil => exact success_pure _
    | cons h tail =>
      cases tail with
      | nil => exact success_pure _
      | cons h2 rest =>
        simp only [Zcash.Commitments.TransactionMerkle.reduceBatchesM]
        stage (Sha.double law _ _ _)
        intro next
        exact ih _ _ _

private theorem authorizationMerklePadded {send} (law : BlakeReplies (failure := failure) hash send) (j fuel level nodes) :
    Success (Zcash.Commitments.AuthorizationMerkle.reducePaddedM send j fuel level nodes)
      (Zcash.Commitments.AuthorizationMerkle.reducePaddedM (m := Id) (Blake2b256.Batch.ideal hash) j fuel level nodes) := by
  induction fuel generalizing level nodes with
  | zero => cases nodes with
    | nil => exact success_pure _
    | cons h tail => cases tail <;> exact success_pure _
  | succ fuel ih =>
    cases nodes with
    | nil => exact success_pure _
    | cons h tail =>
      cases tail with
      | nil => exact success_pure _
      | cons h2 rest =>
        simp only [Zcash.Commitments.AuthorizationMerkle.reducePaddedM]
        exact blake_bind law _ (fun _ => ih _ _)

private theorem authorizationMerkle {send} (law : BlakeReplies (failure := failure) hash send) (j nodes max) :
    Success (Zcash.Commitments.AuthorizationMerkle.reduceM send j nodes max)
      (Zcash.Commitments.AuthorizationMerkle.reduceM (m := Id) (Blake2b256.Batch.ideal hash) j nodes max) := by
  unfold Zcash.Commitments.AuthorizationMerkle.reduceM
  split
  · exact success_pure _
  · split
    · exact authorizationMerklePadded law _ _ _ _
    · exact success_pure _

private theorem zipWork {send} (law : BlakeReplies (failure := failure) hash send) (scope limit fuel work) :
    Success (Zcash.Transaction.Digest.V5.Staged.runWorkM send scope limit fuel work)
      (Zcash.Transaction.Digest.V5.Staged.runWorkM (m := Id) (Blake2b256.Batch.ideal hash) scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> exact success_pure _
  | succ fuel ih =>
    cases work with
    | done => exact success_pure _
    | hash stage person leading children suffix =>
      simp only [Zcash.Transaction.Digest.V5.Staged.runWorkM]
      split
      · exact success_pure _
      · exact success_pure _
      · apply blake_bind law
        intro a
        split
        · exact ih _
        · exact success_pure _

private theorem zipRun {send} (law : BlakeReplies (failure := failure) hash send) (scope node limit) :
    Success (Zcash.Transaction.Digest.V5.Staged.runM send scope node limit)
      (Zcash.Transaction.Digest.V5.Staged.runM (m := Id) (Blake2b256.Batch.ideal hash) scope node limit) :=
  zipWork law _ _ _ _

namespace Commitments
open MixedBlockCommitments.Staged

private theorem project {send} (law : BlakeReplies (failure := failure) hash send) (j i txs ids) :
    Success (projectTransactionsM send j i txs ids)
      (projectTransactionsM (m := Id) (Blake2b256.Batch.ideal hash) j i txs ids) := by
  induction txs generalizing i ids with
  | nil => cases ids <;> exact success_pure _
  | cons tx txs ih =>
    cases tx with
    | preV5 view domain bounded =>
      cases ids with
      | nil => exact success_pure _
      | cons identity ids =>
        simp only [projectTransactionsM]
        stage (ih _ _)
        intro projected
        exact success_pure _
    | v5 view admission =>
      simp only [projectTransactionsM]
      stage (zipRun law _ _ _)
      intro identity
      stage (zipRun law _ _ _)
      intro auth
      stage (ih _ _)
      intro projected
      exact success_pure _
    | v6 view admission =>
      simp only [projectTransactionsM]
      stage (zipRun law _ _ _)
      intro identity
      stage (zipRun law _ _ _)
      intro auth
      stage (ih _ _)
      intro projected
      exact success_pure _

private theorem decode {send s sha} (blake : BlakeReplies (failure := failure) hash send) (sh : ShaReplies sha s) (j cur) :
    Success (decodeExactM s send j cur)
      (decodeExactM (m := Id) (Sha256.Batch.ideal sha) (Blake2b256.Batch.ideal hash) j cur) := by
  unfold decodeExactM
  split
  · exact success_pure _
  · rename_i plan _
    have fingerprint : Success (fingerprintM s j plan) (fingerprintM (m := Id) (Sha256.Batch.ideal sha) j plan) := by
      unfold fingerprintM
      stage (Sha.single sh _ _ _ _)
      intro digest
      exact success_pure _
    have header : Success (headerM s j plan) (headerM (m := Id) (Sha256.Batch.ideal sha) j plan) := by
      unfold headerM
      stage (Sha.doubleAt sh _ _ _ _)
      intro digest
      exact success_pure _
    stage fingerprint
    intro raw
    stage header
    intro hd
    stage (Sha.doubleIndexed sh _ _ _)
    intro identities
    stage (project blake _ _ _ _)
    intro txs
    dsimp only
    stage (transactionMerkle sh _ _ _ _ _)
    intro root
    stage (authorizationMerkle blake _ _ _)
    intro auth
    exact success_pure _

end Commitments

/-- Replay the preparation in the staged reference at the same original cursor
and allocation tag. The resource gate still precedes every batch. -/
theorem prepare {send s sha} (blake : BlakeReplies (failure := failure) hash send) (sh : ShaReplies sha s) (j before cur time) :
    Success (MixedBlockValidation.prepareExactM s send j before cur time)
      (MixedBlockValidation.prepareExactM (m := Id) (Sha256.Batch.ideal sha) (Blake2b256.Batch.ideal hash) j before cur time) := by
  unfold MixedBlockValidation.prepareExactM
  split
  · exact success_pure _
  · stage (Commitments.decode blake sh _ _)
    intro commitments
    exact success_pure _

private theorem headerCombine {send} (law : BlakeReplies (failure := failure) hash send) (j parent root) :
    Success (Zcash.Commitments.HistoryAuthorization.combineM send j parent root)
      (Zcash.Commitments.HistoryAuthorization.combineM (m := Id) (Blake2b256.Batch.ideal hash) j parent root) := by
  unfold Zcash.Commitments.HistoryAuthorization.combineM
  dsimp only
  apply reply_step
  intro r seen
  cases h : Blake2b256.Batch.check [Zcash.Commitments.HistoryAuthorization.request j parent root] r with
  | error e =>
    intro _ bad
    cases pure_returns bad
  | ok ds =>
    simp only [law _ _ _ seen h]
    cases ds with
    | nil => exact success_pure _
    | cons d rest => cases rest <;> exact success_pure _

private theorem checkHeader {send} (law : BlakeReplies (failure := failure) hash send) (j scope) :
    Success (MixedBlockValidation.checkHeaderM send j scope)
      (MixedBlockValidation.checkHeaderM (m := Id) (Blake2b256.Batch.ideal hash) j scope) := by
  unfold MixedBlockValidation.checkHeaderM
  split
  · split
    · exact success_pure _
    · stage (headerCombine law _ _ _)
      intro root
      dsimp only
      split <;> exact success_pure _
  · exact success_pure _

private theorem saplingOne {send} (law : BlakeReplies (failure := failure) hash send) (j proj r) :
    Success (SaplingAuthorization.checkOneM send j proj r)
      (SaplingAuthorization.checkOneM (m := Id) (Blake2b256.Batch.ideal hash) j proj r) := by
  unfold SaplingAuthorization.checkOneM
  simp only [Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq]
  split
  · exact success_pure _
  · split
    · exact success_pure _
    · split
      · exact success_pure _
      · stage (zipRun law _ _ _)
        intro digest
        exact success_pure _
  · exact success_pure _

private theorem saplingAuth {send} (law : BlakeReplies (failure := failure) hash send) (j proj rows) :
    Success (SaplingAuthorization.checkM send j proj rows)
      (SaplingAuthorization.checkM (m := Id) (Blake2b256.Batch.ideal hash) j proj rows) := by
  induction rows with
  | nil => exact success_pure _
  | cons row rest ih =>
    simp only [SaplingAuthorization.checkM]
    stage (saplingOne law _ _ _)
    intro _
    exact ih

private theorem scriptZip {send} (law : BlakeReplies (failure := failure) hash send) (j ti sig v ctx) :
    Success (Zcash.Transaction.SignatureDigest.ScriptZip.digestM send j ti sig v ctx)
      (Zcash.Transaction.SignatureDigest.ScriptZip.digestM (m := Id) (Blake2b256.Batch.ideal hash) j ti sig v ctx) := by
  open Zcash.Transaction.SignatureDigest ScriptZip in
  unfold digestM
  split
  · exact success_pure _
  · rename_i planned _
    unfold ScriptZip.runPlanM
    dsimp only
    generalize ScriptZip.componentRequests j ti sig v ctx planned = requests
    apply reply_step
    intro r seen
    cases h : Blake2b256.Batch.check requests r with
    | error e =>
      intro _ bad
      cases pure_returns bad
    | ok ds =>
      have eq : Blake2b256.Batch.check requests
          (Staged.exchangeNonemptyM (m := Id) (Blake2b256.Batch.ideal hash) requests) = .ok ds := by
        cases requests with
        | nil =>
          rw [← pure_returns seen] at h
          exact h
        | cons a rs => exact law _ _ _ seen h
      simp only [eq]
      split
      · exact success_pure _
      · apply reply_step
        intro r seen
        cases checked : Blake2b256.Batch.check _ r with
        | error e =>
          intro _ bad
          cases pure_returns bad
        | ok ds =>
          simp only [law _ _ _ seen checked]
          cases ds with
          | nil => exact success_pure _
          | cons d rest => cases rest <;> exact success_pure _

private theorem scriptMessage {send} (law : BlakeReplies (failure := failure) hash send) (j ti tx ps i ordinal trial) :
    Success (ScriptDigest.messageM send j ti tx ps i ordinal trial)
      (ScriptDigest.messageM (m := Id) (Blake2b256.Batch.ideal hash) j ti tx ps i ordinal trial) := by
  unfold ScriptDigest.messageM
  split
  · exact success_pure _
  · exact success_pure _
  · exact success_map (scriptZip law _ _ _ _ _) _ _
  · simp only [Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq]
    exact success_map (zipRun law _ _ _) _ _

private theorem scriptFrom {send} (law : BlakeReplies (failure := failure) hash send) (j ti tx ps i ordinal events signing) :
    Success (ScriptDigest.checkFromM send j ti tx ps i ordinal events signing)
      (ScriptDigest.checkFromM (m := Id) (Blake2b256.Batch.ideal hash) j ti tx ps i ordinal events signing) := by
  induction events generalizing ordinal signing with
  | nil => cases signing <;> exact success_pure _
  | cons event events ih =>
    cases event with
    | attempt | hash => exact ih _ _
    | verify =>
      simp only [ScriptDigest.checkFromM]
      stage (scriptMessage law _ _ _ _ _ _ _)
      intro demand
      dsimp only
      split
      · exact success_pure _
      · exact ih _ _

private theorem scriptMessages {send} (law : BlakeReplies (failure := failure) hash send) (j work) :
    Success (ScriptExecution.messagesM send j work)
      (ScriptExecution.messagesM (m := Id) (Blake2b256.Batch.ideal hash) j work) := by
  induction work with
  | nil => exact success_pure _
  | cons w work ih =>
    simp only [ScriptExecution.messagesM, ScriptDigest.checkM]
    stage (scriptFrom law _ _ _ _ _ _ _ _)
    intro _
    exact ih

private theorem scripts {send} (law : BlakeReplies (failure := failure) hash send) (j proj prep rows) :
    Success (ScriptExecution.checkM send j proj prep rows)
      (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal hash) j proj prep rows) := by
  unfold ScriptExecution.checkM
  split
  · stage (scriptMessages law _ _)
    intro u
    cases u
    exact success_pure _
  · exact success_pure _
  · exact scriptMessages law _ _

private theorem v4Plan {send} (law : BlakeReplies (failure := failure) hash send) (j g source spends outputs) :
    Success (SaplingV4.buildPlanM send j g source spends outputs)
      (SaplingV4.buildPlanM (m := Id) (Blake2b256.Batch.ideal hash) j g source spends outputs) := by
  unfold SaplingV4.buildPlanM
  split
  · exact success_pure _
  · have message : Success (SaplingV4.messageM send j source)
        (SaplingV4.messageM (m := Id) (Blake2b256.Batch.ideal hash) j source) := by
      unfold SaplingV4.messageM
      stage (scriptZip law _ _ _ _ _)
      intro _
      exact success_pure _
    stage message
    intro _
    exact success_pure _

private theorem v4One {send} (law : BlakeReplies (failure := failure) hash send) (j prep proj row) :
    Success (SaplingV4.checkOneM send j prep proj row)
      (SaplingV4.checkOneM (m := Id) (Blake2b256.Batch.ideal hash) j prep proj row) := by
  unfold SaplingV4.checkOneM
  split
  · exact success_pure _
  · exact success_pure _
  · stage (v4Plan law _ _ _ _ _)
    intro _
    exact success_pure _

private theorem v4Auth {send} (law : BlakeReplies (failure := failure) hash send) (j prep proj rows) :
    Success (SaplingV4.checkM send j prep proj rows)
      (SaplingV4.checkM (m := Id) (Blake2b256.Batch.ideal hash) j prep proj rows) := by
  induction rows with
  | nil => exact success_pure _
  | cons row rest ih =>
    simp only [SaplingV4.checkM]
    stage (v4One law _ _ _ _)
    intro _
    exact ih

namespace JoinSplit

open JoinSplitPlan Zcash.Transaction.SignatureDigest

private theorem personalized {send} (law : BlakeReplies (failure := failure) hash send) (j i ctx plan) :
    Success (Staged.runPlanM (contextError := Unit) send j i ctx plan)
      (Staged.runPlanM (m := Id) (contextError := Unit) (Blake2b256.Batch.ideal hash) j i ctx plan) := by
  unfold Staged.runPlanM
  dsimp only
  split
  · exact success_pure _
  · rename_i requests _
    apply reply_step
    intro r seen
    cases h : Blake2b256.Batch.check requests r with
    | error => intro _ bad; cases pure_returns bad
    | ok ds =>
      have eq : Blake2b256.Batch.check requests
          (Staged.exchangeNonemptyM (m := Id) (Blake2b256.Batch.ideal hash) requests) = .ok ds := by
        cases requests with
        | nil =>
          rw [← pure_returns seen] at h
          exact h
        | cons a rs => exact law _ _ _ seen h
      simp only [eq]
      split
      · exact success_pure _
      · split
        · exact success_pure _
        · rename_i requests _
          apply reply_step
          intro r seen
          cases checked : Blake2b256.Batch.check requests r with
          | error => intro _ bad; cases pure_returns bad
          | ok ds =>
            simp only [law _ _ _ seen checked]
            cases ds with
            | nil => exact success_pure _
            | cons d rest => cases rest <;> exact success_pure _

private theorem signing {send} (law : BlakeReplies (failure := failure) hash send) (j era target) :
    Success (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send j era target)
      (signingMessageM (m := Id) MixedBlockValidation.joinSplitSha (Blake2b256.Batch.ideal hash) j era target) := by
  unfold signingMessageM
  split
  · exact success_pure _
  · have localSha : ShaReplies (failure := failure) Sha256.hash (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) :=
      fun _ _ h => pure_returns h
    unfold signingShaM
    stage (Sha.single localSha _ _ _ _)
    intro _
    stage (Sha.single localSha _ _ _ _)
    intro _
    exact success_pure _
  · apply success_bind (personalized law _ _ _ _)
    · intro _
      exact success_pure _
    · intro e _ bad
      cases e <;> cases pure_returns bad

private theorem hSig {send} (law : BlakeReplies (failure := failure) hash send) (j i k bytes) :
    Success (hSigM send j i k bytes) (hSigM (m := Id) (Blake2b256.Batch.ideal hash) j i k bytes) := by
  unfold hSigM
  dsimp only
  split
  · exact success_pure _
  · rename_i requests _
    apply reply_step
    intro r seen
    cases checked : Blake2b256.Batch.check requests r with
    | error => intro _ bad; cases pure_returns bad
    | ok ds =>
      simp only [law _ _ _ seen checked]
      cases ds with
      | nil => exact success_pure _
      | cons d rest => cases rest <;> exact success_pure _

private theorem collect {f : α → Transport (Except JoinSplitPlan.Error β)}
    {g : α → Id (Except JoinSplitPlan.Error β)} (rows : List α)
    (pointwise : ∀ a, Success (f a) (g a)) :
    Success (collectM f rows) (collectM (m := Id) g rows) := by
  induction rows with
  | nil => exact success_pure _
  | cons x xs ih =>
    simp only [collectM]
    stage (pointwise x)
    intro _
    stage ih
    intro _
    exact success_pure _

private theorem transaction {send} (law : BlakeReplies (failure := failure) hash send) (j prep target) :
    Success (buildTransactionM prep
      (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send j prep.era)
      (hSigM send j) target)
      (buildTransactionM (m := Id) prep
        (signingMessageM MixedBlockValidation.joinSplitSha (Blake2b256.Batch.ideal hash) j prep.era)
        (hSigM (Blake2b256.Batch.ideal hash) j) target) := by
  unfold buildTransactionM
  dsimp only
  stage (signing law _ _ _)
  intro _
  apply success_bind
  · apply collect
    intro pair
    stage (hSig law _ _ _ _)
    intro _
    exact success_pure _
  · intro _
    exact success_pure _
  · intro _ _ bad
    cases pure_returns bad

private theorem checked {send} (law : BlakeReplies (failure := failure) hash send) (j prep proj rows) :
    Success (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send j prep proj rows)
      (JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha (Blake2b256.Batch.ideal hash) j prep proj rows) := by
  unfold JoinSplitPlan.checkM
  apply success_bind
  · unfold planM buildM
    split
    · exact success_pure _
    · exact collect _ (transaction law _ _)
  · intro _
    exact success_pure _
  · intro _ _ bad
    cases pure_returns bad

end JoinSplit

open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Blake2b256.Batch (Request Reply)

def historyExchange (hash : Blake2b256.Interpretation) (_ : HashCall) (q : Request) :
    Except HistoryStaged.Error (List Reply) := .ok (Blake2b256.Batch.ideal hash [q])

/-- The only acceptable successful history replies are those to the exact
primitive hash call; the transport can also refuse the request. -/
def HistoryReplies (hash : Blake2b256.Interpretation) (send : HashCall → Request → Transport (Except HistoryStaged.Error (List Reply))) : Prop :=
  ∀ c q r, Returns (send c q) (.ok r) → (historyExchange hash) c q = .ok r

private theorem historyLoop {send} (law : HistoryReplies (failure := failure) hash send) (j phase fuel)
    (p : Zcash.Commitments.History.Plan α) :
    Success (HistoryStaged.runLoop send j phase fuel p)
      (HistoryStaged.runLoop (m := Id) (historyExchange hash) j phase fuel p) := by
  induction fuel generalizing p with
  | zero => cases p <;> exact success_pure _
  | succ fuel ih =>
    cases p with
    | done | fail => exact success_pure _
    | hash call resume =>
      simp only [HistoryStaged.runLoop]
      split
      · exact success_pure _
      · rename_i req _
        stage (law call req)
        intro replies
        simp only [show ∀ (r : List Reply), (Except.ok r >>= HistoryStaged.checkReply req) =
          HistoryStaged.checkReply req r from fun _ => rfl]
        split
        · exact success_pure _
        · exact ih _

private theorem treeRounds {io : Nat → Zcash.Pools.Orchard.NoteTree.Call α ρ d → Transport (Except ε α)}
    {model : Nat → Zcash.Pools.Orchard.NoteTree.Call α ρ d → Except ε α}
    (law : ∀ i c, Success (io i c) (model i c)) (e fuel round)
    (program : Zcash.Pools.Orchard.NoteTree.Plan α ρ d β) :
    Success (TreeRounds.run e io fuel round program) (TreeRounds.run (m := Id) e model fuel round program) := by
  induction fuel generalizing round program with
  | zero => cases program <;> exact success_pure _
  | succ fuel ih =>
    cases program with
    | done => exact success_pure _
    | call c resume =>
      simp only [TreeRounds.run]
      stage (law round c)
      intro node
      exact ih _ _

/-- These laws constrain an associated, successfully decoded tree reply.
A transport or association refusal cannot feed a tree continuation. -/
def NoteReplies (tree : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (send : NoteTreeStaged.Request → Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))) : Prop :=
  ∀ q replies n, Returns (send q) (.ok replies) → NoteTreeStaged.checkReply q replies = .ok n →
    ∀ r ∈ replies, r.echo = q → r.result = tree Zcash.Pools.Orchard.NoteTree.domain
      (Zcash.Pools.Orchard.NoteTree.sourceMessage (Zcash.Pools.Orchard.NoteTree.layer q.call.level) q.call.left q.call.right)

def SaplingReplies (tree : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (send : SaplingTreeStaged.Request → Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))) : Prop :=
  ∀ q replies n, Returns (send q) (.ok replies) → SaplingTreeStaged.checkReply q replies = .ok n →
    ∀ r ∈ replies, r.echo = q → r.result = Zcash.Pools.Sapling.NoteTree.combine tree q.call.level q.call.left q.call.right

private theorem noteRun {α : Type} {send tree} (law : NoteReplies (failure := failure) tree send)
    (ctx) (program : NoteTreeStaged.Program α) :
    Success (NoteTreeStaged.run send ctx program)
      (NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange tree) ctx program) := by
  unfold NoteTreeStaged.run
  apply treeRounds
  intro i call
  unfold NoteTreeStaged.resolve
  split
  · exact success_pure _
  · rename_i request _
    apply reply_step
    intro reply observed n done
    have after := pure_returns done
    cases reply with
    | error => cases after
    | ok replies =>
      cases replies with
      | nil => cases after
      | cons r rs =>
        cases rs with
        | cons => cases after
        | nil =>
          by_cases echo : r.echo = request
          · have meaning := law request [r] n observed after r (by simp) echo
            simpa [pure, Except.bind, NoteTreeStaged.checkReply, NoteTreeStaged.idealExchange, echo, meaning] using after
          · simp [NoteTreeStaged.checkReply, Except.bind, echo] at after

private theorem saplingRun {α : Type} {send tree} (law : SaplingReplies (failure := failure) tree send)
    (ctx) (program : SaplingTreeStaged.Program α) :
    Success (SaplingTreeStaged.run send ctx program)
      (SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange tree) ctx program) := by
  unfold SaplingTreeStaged.run
  apply treeRounds
  intro i call
  unfold SaplingTreeStaged.resolve
  split
  · exact success_pure _
  · rename_i request _
    apply reply_step
    intro reply observed n done
    have after := pure_returns done
    cases reply with
    | error => cases after
    | ok replies =>
      cases replies with
      | nil => cases after
      | cons r rs =>
        cases rs with
        | cons => cases after
        | nil =>
          by_cases echo : r.echo = request
          · have meaning := law request [r] n observed after r (by simp) echo
            simpa [pure, Except.bind, SaplingTreeStaged.checkReply, SaplingTreeStaged.idealExchange, echo, meaning] using after
          · simp [SaplingTreeStaged.checkReply, Except.bind, echo] at after

private theorem mapStage {x : Transport (Except ε α)} {p : Except ε α}
    {f : Except ε α → Except δ β}
    (refused : ∀ e b, f (.error e) ≠ .ok b) (h : Success x p) :
    Success (Functor.map f x) (f p) := by
  intro a r
  obtain ⟨value,observed,done⟩ := transport_bind (x := x)
    (f := fun b => pure (f b)) r
  cases value with
  | error reason => exact (refused reason a (pure_returns done)).elim
  | ok v =>
    rw [h v observed]
    exact pure_returns done

private theorem map_error {x : Transport (Except ε α)} {p : Except ε α}
    (h : Success x p) (e : ε → δ) :
    Success (Functor.map (·.mapError e) x)
      (Functor.map (f := Id) (Except.mapError e) p) :=
  mapStage (f := Except.mapError e) (by intro _ _ eq; cases eq) h

private theorem liftedStage {x : Transport (Except ε α)} {p : Except ε α}
    {f : α → ExceptT ε Transport β} {g : α → ExceptT ε Id β}
    (head : Success x p) (tail : ∀ a, Success (f a).run (g a).run) :
    Success ((ExceptT.mk x >>= f).run) ((ExceptT.mk p >>= g).run) := by
  apply success_bind head
  · exact tail
  · intro _ _ bad
    cases pure_returns bad

private theorem liftedDone (a : α) : Success
    ((pure a : ExceptT ε Transport α).run) ((pure a : ExceptT ε Id α).run) :=
  success_pure _

private theorem liftedValue {p : Except ε α}
    {f : α → ExceptT ε Transport β} {g : α → ExceptT ε Id β}
    (tail : ∀ a, Success (f a).run (g a).run) :
    Success ((ExceptT.mk (pure p) >>= f).run) ((ExceptT.mk p >>= g).run) :=
  liftedStage (success_pure p) tail

private theorem finishBound {send history note sapling hash sinsemilla tree}
    (blake : BlakeReplies (failure := failure) hash send)
    (historyLaw : HistoryReplies hash history) (action : NoteReplies sinsemilla note) (pedersen : SaplingReplies tree sapling)
    (mode : MixedBlockValidation.ReceiptMode) (j n scope rows) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    Success (MixedBlockValidation.finishBoundM mode send history note sapling j n scope rows sprout)
      (MixedBlockValidation.finishBoundM (m := Id) mode (Blake2b256.Batch.ideal hash) (historyExchange hash)
        (NoteTreeStaged.idealExchange sinsemilla) (SaplingTreeStaged.idealExchange tree) j n scope rows sprout) := by
  unfold MixedBlockValidation.finishBoundM
  apply liftedStage (checkHeader blake _ _)
  intro checked
  apply liftedStage (map_error (saplingRun pedersen _ _) _)
  intro tree
  apply liftedValue
  intro computed
  apply liftedValue
  intro notes
  have modern : Success (MixedBlockValidation.checkModernForM mode send j scope rows)
      (MixedBlockValidation.checkModernForM (m := Id) mode (Blake2b256.Batch.ideal hash) j scope rows) := by
    unfold MixedBlockValidation.checkModernForM
    split
    · exact success_pure _
    · exact saplingAuth blake _ _ _
  apply liftedStage (map_error modern _)
  intro _
  apply liftedStage (map_error (scripts blake _ _ _ _) _)
  intro _
  have legacy : Success (MixedBlockValidation.checkV4ForM mode send j scope rows)
      (MixedBlockValidation.checkV4ForM (m := Id) mode (Blake2b256.Batch.ideal hash) j scope rows) := by
    unfold MixedBlockValidation.checkV4ForM
    split
    · exact success_pure _
    · exact v4Auth blake _ _ _ _
  apply liftedStage (map_error legacy _)
  intro _
  apply liftedStage (map_error (JoinSplit.checked blake _ _ _ _) _)
  intro _
  apply liftedStage (map_error (noteRun action _ _) _)
  intro built
  apply liftedValue
  intro modern
  apply liftedValue
  intro compared
  apply liftedValue
  intro completed
  apply liftedValue
  intro parent
  apply liftedStage (map_error (historyLoop historyLaw _ _ _ _) _)
  intro next
  apply liftedStage (map_error (historyLoop historyLaw _ _ _ _) _)
  intro installed
  apply liftedValue
  intro after
  exact liftedDone _

/-- Staged completion for an explicit receipt schedule and checked Sprout
selection, without changing which upstream roles authorized that schedule. -/
theorem finishFor {send history note sapling hash sinsemilla tree}
    (blake : BlakeReplies (failure := failure) hash send) (historyLaw : HistoryReplies hash history)
    (action : NoteReplies sinsemilla note) (pedersen : SaplingReplies tree sapling) (mode j n scope rows)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    Success (MixedBlockValidation.finishForM mode send history note sapling j n scope rows sprout)
      (MixedBlockValidation.finishForM mode (m := Id) (Blake2b256.Batch.ideal hash) (historyExchange hash)
        (NoteTreeStaged.idealExchange sinsemilla) (SaplingTreeStaged.idealExchange tree) j n scope rows sprout) := by
  unfold MixedBlockValidation.finishForM
  exact mapStage (f := (·.map Subtype.val)) (by intro _ _ eq; cases eq)
    (finishBound blake historyLaw action pedersen mode j n scope rows sprout)

/-- The ordinary native staged finisher uses the same canonical primitive
interpretations as the selected local modes. -/
theorem finishNative {send history note sapling hash sinsemilla tree}
    (blake : BlakeReplies (failure := failure) hash send) (historyLaw : HistoryReplies hash history)
    (action : NoteReplies sinsemilla note) (pedersen : SaplingReplies tree sapling) (j n scope rows) :
    Success (MixedBlockValidation.finishM send history note sapling j n scope rows)
      (MixedBlockValidation.finishM (m := Id) (Blake2b256.Batch.ideal hash) (historyExchange hash)
        (NoteTreeStaged.idealExchange sinsemilla) (SaplingTreeStaged.idealExchange tree) j n scope rows) := by
  unfold MixedBlockValidation.finishM MixedBlockValidation.finishForM
  exact mapStage (f := (·.map Subtype.val)) (by intro _ _ eq; cases eq)
    (finishBound blake historyLaw action pedersen .native j n scope rows none)

/-- Refine the Sapling-only staged finisher used when the worker does not
select an Action policy. The local authorization is the one returned by
that finisher; only the hash and tree replies require transport laws. -/
theorem finishSapling {send history note sapling hash sinsemilla tree keys j n scope rows sprout accepted}
    (blake : BlakeReplies (failure := failure) hash send) (historyLaw : HistoryReplies hash history)
    (action : NoteReplies sinsemilla note) (pedersen : SaplingReplies tree sapling)
    (ran : Returns (SaplingGroth16.finishLocalM keys send history note sapling j n scope rows sprout) (.ok accepted)) :
    MixedBlockValidation.finishFor .localOnly hash sinsemilla tree scope rows sprout = .ok accepted.result ∧
      SaplingGroth16.checkLocal keys accepted.result.checked.scope = .ok accepted.authorization := by
  have refined : Success (SaplingGroth16.finishLocalM keys send history note sapling j n scope rows sprout)
      (SaplingGroth16.finishLocalM (m := Id) keys (Blake2b256.Batch.ideal hash) (historyExchange hash)
        (NoteTreeStaged.idealExchange sinsemilla) (SaplingTreeStaged.idealExchange tree) j n scope rows sprout) := by
    unfold SaplingGroth16.finishLocalM
    cases checked : SaplingGroth16.checkLocal keys scope with
    | error => exact success_pure _
    | ok inventory =>
      cases guard : SaplingGroth16.sproutGuard scope rows sprout with
      | error => exact success_pure _
      | ok passed =>
        cases passed
        apply mapStage (f := SaplingGroth16.attach inventory)
        · intro _ _ eq; cases eq
        exact finishBound blake historyLaw action pedersen .localOnly j n scope rows sprout
  have truthful : ∀ call q r, historyExchange hash call q = .ok r → Blake2b256.Batch.Truthful hash [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  exact SaplingGroth16.finishLocal_shared (SaplingGroth16.finishLocalM_success_truthful keys hash
    (Blake2b256.Batch.ideal hash) (Blake2b256.Batch.ideal_truthful _) (historyExchange hash) truthful
    _ (fun _ _ ok r member _ => by cases Except.ok.inj ok; cases List.mem_singleton.mp member; rfl)
    _ (fun _ _ ok r member _ => by cases Except.ok.inj ok; cases List.mem_singleton.mp member; rfl)
    j n scope rows accepted (refined _ ran))

/-- A successful IO finisher has the same output, including both local
inventories, under the canonical interpreted exchanges. Only per-primitive
reply laws are used here; the local decisions and completion are executed
by the original staged program. -/
theorem finishLocalProofs {send history note sapling hash sinsemilla tree}
    (blake : BlakeReplies (failure := failure) hash send) (historyLaw : HistoryReplies hash history)
    (action : NoteReplies sinsemilla note) (pedersen : SaplingReplies tree sapling)
    (check mode keys j n scope rows) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    Success (Ironwood.finishLocalProofsM check mode keys send history note sapling j n scope rows sprout)
      (Ironwood.finishLocalProofsM (m := Id) check mode keys (Blake2b256.Batch.ideal hash) (historyExchange hash)
        (NoteTreeStaged.idealExchange sinsemilla) (SaplingTreeStaged.idealExchange tree) j n scope rows sprout) := by
  unfold Ironwood.finishLocalProofsM Ironwood.finishWithActionM
  cases s : Ironwood.checkSapling keys scope with
  | error => exact success_pure _
  | ok sapling =>
    cases a : Ironwood.checkAction check mode scope with
    | error => exact success_pure _
    | ok inventory =>
      dsimp only
      cases guard : Ironwood.sproutGuard (mode.receiptMode keys.isSome) scope rows sprout with
      | error => exact success_pure _
      | ok u =>
        cases u
        apply mapStage (f := Ironwood.complete mode sapling inventory)
        · intro _ _ eq; cases eq
        exact finishBound blake historyLaw action pedersen _ j n scope rows sprout

end Zcash.Runtime.Historical.BranchStagedIO
