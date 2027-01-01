module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinish
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStaged
public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Validation.Historical.ConcretePedersen
public import Zcash.Validation.Historical.ConcreteSinsemilla

@[expose] public section
namespace Zcash.Runtime.NU8HistoricalStagedIO

open Zcash.Experimental.NU8.Acceptance (Returned returned_bind)
open Zcash.Chain.Historical Zcash.Runtime.Historical Zcash.Validation.Historical Zcash.Primitives

abbrev Transport := BranchProbe.Transport

def Returns (x : Transport α) (a : α) : Prop := Returned x.run (.ok a)

/-- A transport or staged refusal cannot create a successful model result. -/
def Success (x : Transport (Except ε α)) (y : Except ε α) : Prop :=
  ∀ a, Returns x (.ok a) → y = .ok a

private theorem transport_bind {x : Transport α} {f : α → Transport β} {b}
    (r : Returns (x >>= f) b) : ∃ a, Returns x a ∧ Returns (f a) b := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a,w,first,rest⟩ := returned_bind (x := x.run) r
  cases a with
  | error => cases rest
  | ok a => exact ⟨a,⟨s,w,first⟩,⟨w,t,rest⟩⟩

private theorem pure_returns {a b : α} : Returns (pure a) b → a = b := by
  rintro ⟨_,_,r⟩
  exact Except.ok.inj (EST.Out.ok.inj r).1

private theorem success_pure (a : Except ε α) : Success (pure a) a :=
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
def BlakeReplies (send : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)) : Prop :=
  ∀ req reply d, Returns (send req) reply → Blake2b256.Batch.check req reply = .ok d →
    Blake2b256.Batch.check req (ConcreteBlake.exchange req) = .ok d

private theorem blake_bind {send} (law : BlakeReplies send)
    (req : List Blake2b256.Batch.Request) {f : List Blake2b256.Digest → Transport (Except ε α)}
    {g : List Blake2b256.Digest → Except ε α} {err : Blake2b256.Batch.Error → ε}
    (next : ∀ a, Success (f a) (g a)) :
    Success (do
      match Blake2b256.Batch.check req (← send req) with
      | .error e => pure (.error (err e))
      | .ok a => f a)
    (match Blake2b256.Batch.check req (ConcreteBlake.exchange req) with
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

private theorem single {s sha} (law : ShaReplies sha s) (j stage i input) :
    Success (runSingleDigestM s j stage i input) (runSingleDigestM (m := Id) (ideal sha) j stage i input) := by
  unfold runSingleDigestM
  split
  · apply value_bind (law _)
    intro rs
    split <;> exact success_pure _
  · exact success_pure _

private theorem doubleAt {s sha} (law : ShaReplies sha s) (j domain i input) :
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

private theorem doubleIndexed {s sha} (law : ShaReplies sha s) (j domain inputs) :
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

private theorem double {s sha} (law : ShaReplies sha s) (j domain inputs) :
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

private theorem transactionMerkle {s sha} (law : ShaReplies sha s) (j fuel level mutated nodes) :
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

private theorem authorizationMerklePadded {send} (law : BlakeReplies send) (j fuel level nodes) :
    Success (Zcash.Commitments.AuthorizationMerkle.reducePaddedM send j fuel level nodes)
      (Zcash.Commitments.AuthorizationMerkle.reducePaddedM (m := Id) ConcreteBlake.exchange j fuel level nodes) := by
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

private theorem authorizationMerkle {send} (law : BlakeReplies send) (j nodes max) :
    Success (Zcash.Commitments.AuthorizationMerkle.reduceM send j nodes max)
      (Zcash.Commitments.AuthorizationMerkle.reduceM (m := Id) ConcreteBlake.exchange j nodes max) := by
  unfold Zcash.Commitments.AuthorizationMerkle.reduceM
  split
  · exact success_pure _
  · split
    · exact authorizationMerklePadded law _ _ _ _
    · exact success_pure _

private theorem zipWork {send} (law : BlakeReplies send) (scope limit fuel work) :
    Success (Zcash.Transaction.Digest.V5.Staged.runWorkM send scope limit fuel work)
      (Zcash.Transaction.Digest.V5.Staged.runWorkM (m := Id) ConcreteBlake.exchange scope limit fuel work) := by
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

private theorem zipRun {send} (law : BlakeReplies send) (scope node limit) :
    Success (Zcash.Transaction.Digest.V5.Staged.runM send scope node limit)
      (Zcash.Transaction.Digest.V5.Staged.runM (m := Id) ConcreteBlake.exchange scope node limit) :=
  zipWork law _ _ _ _

namespace Commitments
open MixedBlockCommitments.Staged

private theorem project {send} (law : BlakeReplies send) (j i txs ids) :
    Success (projectTransactionsM send j i txs ids)
      (projectTransactionsM (m := Id) ConcreteBlake.exchange j i txs ids) := by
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

private theorem decode {send s sha} (blake : BlakeReplies send) (sh : ShaReplies sha s) (j cur) :
    Success (decodeExactM s send j cur)
      (decodeExactM (m := Id) (Sha256.Batch.ideal sha) ConcreteBlake.exchange j cur) := by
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
theorem prepare {send s sha} (blake : BlakeReplies send) (sh : ShaReplies sha s) (j before cur time) :
    Success (MixedBlockValidation.prepareExactM s send j before cur time)
      (ConcreteBlake.prepareExactM (m := Id) (Sha256.Batch.ideal sha) j before cur time) := by
  unfold ConcreteBlake.prepareExactM MixedBlockValidation.prepareExactM
  split
  · exact success_pure _
  · stage (Commitments.decode blake sh _ _)
    intro commitments
    exact success_pure _

private theorem headerCombine {send} (law : BlakeReplies send) (j parent root) :
    Success (Zcash.Commitments.HistoryAuthorization.combineM send j parent root)
      (Zcash.Commitments.HistoryAuthorization.combineM (m := Id) ConcreteBlake.exchange j parent root) := by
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

private theorem checkHeader {send} (law : BlakeReplies send) (j scope) :
    Success (MixedBlockValidation.checkHeaderM send j scope)
      (MixedBlockValidation.checkHeaderM (m := Id) ConcreteBlake.exchange j scope) := by
  unfold MixedBlockValidation.checkHeaderM
  split
  · split
    · exact success_pure _
    · stage (headerCombine law _ _ _)
      intro root
      dsimp only
      split <;> exact success_pure _
  · exact success_pure _

private theorem saplingOne {send} (law : BlakeReplies send) (j proj r) :
    Success (SaplingAuthorization.checkOneM send j proj r)
      (SaplingAuthorization.checkOneM (m := Id) ConcreteBlake.exchange j proj r) := by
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

private theorem saplingAuth {send} (law : BlakeReplies send) (j proj rows) :
    Success (SaplingAuthorization.checkM send j proj rows)
      (SaplingAuthorization.checkM (m := Id) ConcreteBlake.exchange j proj rows) := by
  induction rows with
  | nil => exact success_pure _
  | cons row rest ih =>
    simp only [SaplingAuthorization.checkM]
    stage (saplingOne law _ _ _)
    intro _
    exact ih

private theorem scriptZip {send} (law : BlakeReplies send) (j ti sig v ctx) :
    Success (Zcash.Transaction.SignatureDigest.ScriptZip.digestM send j ti sig v ctx)
      (Zcash.Transaction.SignatureDigest.ScriptZip.digestM (m := Id) ConcreteBlake.exchange j ti sig v ctx) := by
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
          (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange requests) = .ok ds := by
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

private theorem scriptMessage {send} (law : BlakeReplies send) (j ti tx ps i ordinal trial) :
    Success (ScriptDigest.messageM send j ti tx ps i ordinal trial)
      (ScriptDigest.messageM (m := Id) ConcreteBlake.exchange j ti tx ps i ordinal trial) := by
  unfold ScriptDigest.messageM
  split
  · exact success_pure _
  · exact success_pure _
  · exact success_map (scriptZip law _ _ _ _ _) _ _
  · simp only [Zcash.Transaction.Digest.V5.Staged.runSelectedM_eq]
    exact success_map (zipRun law _ _ _) _ _

private theorem scriptFrom {send} (law : BlakeReplies send) (j ti tx ps i ordinal events signing) :
    Success (ScriptDigest.checkFromM send j ti tx ps i ordinal events signing)
      (ScriptDigest.checkFromM (m := Id) ConcreteBlake.exchange j ti tx ps i ordinal events signing) := by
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

private theorem scriptMessages {send} (law : BlakeReplies send) (j work) :
    Success (ScriptExecution.messagesM send j work)
      (ScriptExecution.messagesM (m := Id) ConcreteBlake.exchange j work) := by
  induction work with
  | nil => exact success_pure _
  | cons w work ih =>
    simp only [ScriptExecution.messagesM, ScriptDigest.checkM]
    stage (scriptFrom law _ _ _ _ _ _ _ _)
    intro _
    exact ih

private theorem scripts {send} (law : BlakeReplies send) (j proj prep rows) :
    Success (ScriptExecution.checkM send j proj prep rows)
      (ScriptExecution.checkM (m := Id) ConcreteBlake.exchange j proj prep rows) := by
  unfold ScriptExecution.checkM
  split
  · stage (scriptMessages law _ _)
    intro u
    cases u
    exact success_pure _
  · exact success_pure _
  · exact scriptMessages law _ _

private theorem v4Plan {send} (law : BlakeReplies send) (j g source spends outputs) :
    Success (SaplingV4.buildPlanM send j g source spends outputs)
      (SaplingV4.buildPlanM (m := Id) ConcreteBlake.exchange j g source spends outputs) := by
  unfold SaplingV4.buildPlanM
  split
  · exact success_pure _
  · have message : Success (SaplingV4.messageM send j source)
        (SaplingV4.messageM (m := Id) ConcreteBlake.exchange j source) := by
      unfold SaplingV4.messageM
      stage (scriptZip law _ _ _ _ _)
      intro _
      exact success_pure _
    stage message
    intro _
    exact success_pure _

private theorem v4One {send} (law : BlakeReplies send) (j prep proj row) :
    Success (SaplingV4.checkOneM send j prep proj row)
      (SaplingV4.checkOneM (m := Id) ConcreteBlake.exchange j prep proj row) := by
  unfold SaplingV4.checkOneM
  split
  · exact success_pure _
  · exact success_pure _
  · stage (v4Plan law _ _ _ _ _)
    intro _
    exact success_pure _

private theorem v4Auth {send} (law : BlakeReplies send) (j prep proj rows) :
    Success (SaplingV4.checkM send j prep proj rows)
      (SaplingV4.checkM (m := Id) ConcreteBlake.exchange j prep proj rows) := by
  induction rows with
  | nil => exact success_pure _
  | cons row rest ih =>
    simp only [SaplingV4.checkM]
    stage (v4One law _ _ _ _)
    intro _
    exact ih

namespace JoinSplit

open JoinSplitPlan Zcash.Transaction.SignatureDigest

private theorem personalized {send} (law : BlakeReplies send) (j i ctx plan) :
    Success (Staged.runPlanM (contextError := Unit) send j i ctx plan)
      (Staged.runPlanM (m := Id) (contextError := Unit) ConcreteBlake.exchange j i ctx plan) := by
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
          (Staged.exchangeNonemptyM (m := Id) ConcreteBlake.exchange requests) = .ok ds := by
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

private theorem signing {send} (law : BlakeReplies send) (j era target) :
    Success (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send j era target)
      (signingMessageM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange j era target) := by
  unfold signingMessageM
  split
  · exact success_pure _
  · have localSha : ShaReplies Sha256.hash (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) :=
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

private theorem hSig {send} (law : BlakeReplies send) (j i k bytes) :
    Success (hSigM send j i k bytes) (hSigM (m := Id) ConcreteBlake.exchange j i k bytes) := by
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

private theorem transaction {send} (law : BlakeReplies send) (j prep target) :
    Success (buildTransactionM prep
      (signingMessageM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send j prep.era)
      (hSigM send j) target)
      (buildTransactionM (m := Id) prep
        (signingMessageM MixedBlockValidation.joinSplitSha ConcreteBlake.exchange j prep.era)
        (hSigM ConcreteBlake.exchange j) target) := by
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

private theorem checked {send} (law : BlakeReplies send) (j prep proj rows) :
    Success (JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs)) send j prep proj rows)
      (JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha ConcreteBlake.exchange j prep proj rows) := by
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

/-- The only acceptable successful history replies are those to the exact
primitive hash call; the transport can also refuse the request. -/
def HistoryReplies (send : HashCall → Request → Transport (Except HistoryStaged.Error (List Reply))) : Prop :=
  ∀ c q r, Returns (send c q) (.ok r) → ConcreteBlake.historyExchange c q = .ok r

private theorem historyLoop {send} (law : HistoryReplies send) (j phase fuel)
    (p : Zcash.Commitments.History.Plan α) :
    Success (HistoryStaged.runLoop send j phase fuel p)
      (HistoryStaged.runLoop (m := Id) ConcreteBlake.historyExchange j phase fuel p) := by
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

private theorem noteRun {α : Type} {send} (law : ∀ q r, Returns (send q) r → ConcreteSinsemilla.exchange q = r)
    (ctx) (program : NoteTreeStaged.Program α) :
    Success (NoteTreeStaged.run send ctx program)
      (NoteTreeStaged.run (m := Id) ConcreteSinsemilla.exchange ctx program) := by
  unfold NoteTreeStaged.run
  apply treeRounds
  intro i call
  unfold NoteTreeStaged.resolve
  split
  · exact success_pure _
  · apply value_bind (law _)
    intro _
    exact success_pure _

private theorem saplingRun {α : Type} {send} (law : ∀ q r, Returns (send q) r → ConcretePedersen.exchange q = r)
    (ctx) (program : SaplingTreeStaged.Program α) :
    Success (SaplingTreeStaged.run send ctx program)
      (SaplingTreeStaged.run (m := Id) ConcretePedersen.exchange ctx program) := by
  unfold SaplingTreeStaged.run
  apply treeRounds
  intro i call
  unfold SaplingTreeStaged.resolve
  split
  · exact success_pure _
  · apply value_bind (law _)
    intro _
    exact success_pure _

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

private theorem finishBound {send history note sapling} (blake : BlakeReplies send) (hash : HistoryReplies history)
    (action : ∀ q r, Returns (note q) r → ConcreteSinsemilla.exchange q = r)
    (pedersen : ∀ q r, Returns (sapling q) r → ConcretePedersen.exchange q = r)
    (mode : MixedBlockValidation.ReceiptMode) (j n scope rows) :
    Success (MixedBlockValidation.finishBoundM mode send history note sapling j n scope rows none)
      (MixedBlockValidation.finishBoundM (m := Id) mode ConcreteBlake.exchange ConcreteBlake.historyExchange
        ConcreteSinsemilla.exchange ConcretePedersen.exchange j n scope rows none) := by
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
      (MixedBlockValidation.checkModernForM (m := Id) mode ConcreteBlake.exchange j scope rows) := by
    unfold MixedBlockValidation.checkModernForM
    split
    · exact success_pure _
    · exact saplingAuth blake _ _ _
  apply liftedStage (map_error modern _)
  intro _
  apply liftedStage (map_error (scripts blake _ _ _ _) _)
  intro _
  have legacy : Success (MixedBlockValidation.checkV4ForM mode send j scope rows)
      (MixedBlockValidation.checkV4ForM (m := Id) mode ConcreteBlake.exchange j scope rows) := by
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
  apply liftedStage (map_error (historyLoop hash _ _ _ _) _)
  intro next
  apply liftedStage (map_error (historyLoop hash _ _ _ _) _)
  intro installed
  apply liftedValue
  intro after
  exact liftedDone _

/-- The same digest, tree and history stages construct the exact accepted
result. Attached receipt authorizations and final inspection remain outside
the primitive-by-primitive correspondence. -/
theorem finish {send history note sapling} (blake : BlakeReplies send) (hash : HistoryReplies history)
    (action : ∀ q r, Returns (note q) r → ConcreteSinsemilla.exchange q = r)
    (pedersen : ∀ q r, Returns (sapling q) r → ConcretePedersen.exchange q = r)
    (j n scope rows) :
    Success (MixedBlockValidation.finishM send history note sapling j n scope rows)
      (ConcreteBlake.finishM (m := Id) ConcreteSinsemilla.exchange ConcretePedersen.exchange j n scope rows) := by
  unfold ConcreteBlake.finishM MixedBlockValidation.finishM MixedBlockValidation.finishForM
  apply mapStage (f := fun r => r.map Subtype.val)
  · intro _ _ eq
    cases eq
  exact finishBound blake hash action pedersen .native j n scope rows

/-- The selected inventory is attached only after the same mode-indexed
completion and original local checks succeed. No Sapling receipt is added. -/
theorem finishLocal {send history note sapling} (blake : BlakeReplies send) (hash : HistoryReplies history)
    (action : ∀ q r, Returns (note q) r → ConcreteSinsemilla.exchange q = r)
    (pedersen : ∀ q r, Returns (sapling q) r → ConcretePedersen.exchange q = r)
    (keys j n scope rows) :
    Success (SaplingGroth16.finishLocalM keys send history note sapling j n scope rows)
      (SaplingGroth16.finishLocalM (m := Id) keys ConcreteBlake.exchange ConcreteBlake.historyExchange
        ConcreteSinsemilla.exchange ConcretePedersen.exchange j n scope rows) := by
  unfold SaplingGroth16.finishLocalM
  cases checked : SaplingGroth16.checkLocal keys scope with
  | error e => exact success_pure _
  | ok inventory =>
    simp only [SaplingGroth16.sproutGuard, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    apply mapStage (f := SaplingGroth16.attach inventory)
    · intro _ _ eq; cases eq
    exact finishBound blake hash action pedersen .localOnly j n scope rows

end Zcash.Runtime.NU8HistoricalStagedIO
