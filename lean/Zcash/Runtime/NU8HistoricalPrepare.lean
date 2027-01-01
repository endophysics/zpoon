module

public import Zcash.Runtime.NU8HistoricalAttemptTrees
public import Zcash.Runtime.NU8HistoricalPrepareInputs
public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Experimental.NU8.Acceptance.SourceHistory
public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Chain.Historical.BranchExec
import all Init.System.ST

@[expose] public section
namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Runtime.Historical Zcash.Validation.Historical Zcash.Primitives
open Zcash.Chain.Historical
open Zcash.Commitments Zcash.Transaction.Digest.V5
open MixedBlockCommitments.Staged

namespace HistoricalPrepare

/-- The ideal result determines the next batch. Only a primitive leaf
adds a delivery obligation: a pure computation consumes no IO world. -/
structure Schedule (α : Type) where
  value : α
  needs : World → (World → Prop) → Prop

instance : Monad Schedule where
  pure a := ⟨a, fun s post => post s⟩
  bind x f := ⟨(f x.value).value, fun s post => x.needs s (fun t => (f x.value).needs t post)⟩

def turn (act : BranchProbe.Transport α) (expected : α) : Schedule α :=
  ⟨expected, fun s post => HistoricalAt post s act expected⟩

variable (m : Meaning) (b : Branch.Backend BranchProbe.Transport)

def sha (req : List Sha256.Batch.Request) := turn (b.sha req) (Sha256.Batch.ideal m.sha req)
def blake (req : List Blake2b256.Batch.Request) :=
  turn (b.blake req) (Blake2b256.Batch.ideal Blake2b256.Model.hash req)

/-- A concrete prepare callback consumes neither an external turn nor a
serialized frame. The statement covers every batch, including duplicates. -/
structure Direct : Prop where
  sha : ∀ req, b.sha req = pure (Sha256.Batch.ideal m.sha req)
  blake : ∀ req, b.blake req = pure (Blake2b256.Batch.ideal Blake2b256.Model.hash req)

theorem Direct.ofBackend {m : Meaning} {b} {p : BranchProbe.Providers} {mode start allocated}
    (sha : m.sha = Sha256.Model.hash) (selected : p.execution.isSome = true)
    (concrete : p.localHash = true) (host : BranchProbe.backend p mode start = .ok b allocated) :
    Direct m b := by
  unfold BranchProbe.backend at host
  obtain ⟨_,_,_,host⟩ := BranchProbe.returned_bind host
  obtain ⟨_,_,_,done⟩ := BranchProbe.returned_bind host
  cases (EST.Out.ok.inj done).1
  constructor
  · intro req
    rw [sha, (Sha256.Batch.localExchange_iff req _).mpr (Sha256.Batch.ideal_truthful _ _)]
    simp only [selected, ↓reduceIte, HashBackend.shaExchange]
  · intro req
    rw [← ConcreteBlake.hash_model]
    exact BranchProbe.blakeExchange_concrete concrete

/-- Logical relation for the real, demand and pure interpreters. A local
implementation discharges the whole demand tree by composition, rather than
assuming delivery for the decoder's reached batches. -/
structure Tracks (act : BranchProbe.Transport α) (p : Schedule α) (expected : Id α)
    (ready : Prop := False) : Prop where
  value : p.value = expected
  run : ∀ s post, p.needs s post → HistoricalAt post s act expected
  direct : ready → ∀ s (post : World → Prop), post s → p.needs s post

theorem Tracks.pure {ready : Prop} (a : α) : Tracks (pure a) (pure a) (pure a) ready :=
  ⟨rfl,fun _ _ h => HistoricalAt.pure h a,fun _ _ _ h => h⟩

theorem Tracks.turn {ready : Prop} (act : BranchProbe.Transport α) (expected : α)
    (available : ready → act = Pure.pure expected) :
    Tracks act (HistoricalPrepare.turn act expected) expected ready :=
  ⟨rfl,fun _ _ h => h,fun direct _ _ h => by
    change HistoricalAt _ _ act expected
    rw [available direct]
    exact HistoricalAt.pure h _⟩

theorem Tracks.bind {ready : Prop} {act : BranchProbe.Transport α} {plan : Schedule α} {value : Id α}
    {f : α → BranchProbe.Transport β} {g : α → Schedule β} {k : α → Id β}
    (first : Tracks act plan value ready) (rest : ∀ a, Tracks (f a) (g a) (k a) ready) :
    Tracks (act >>= f) (plan >>= g) (value >>= k) ready := by
  obtain ⟨rfl,delivery,direct⟩ := first
  refine ⟨(rest plan.value).value,?_,?_⟩
  · intro s post needs
    obtain ⟨_,u,run,rfl,tail⟩ := delivery s (fun u => (g plan.value).needs u post) needs
    obtain ⟨_,t,result,final⟩ := (rest plan.value).run u post tail
    exact ⟨_,t,bind_run run result,final⟩
  · intro h s post hs
    exact direct h s (fun u => (g plan.value).needs u post) ((rest plan.value).direct h s post hs)

private theorem sha_turn (r) : Tracks (b.sha r) (sha m b r) (Sha256.Batch.ideal m.sha r) (Direct m b) :=
  Tracks.turn _ _ (fun h => h.sha r)

private theorem blake_turn (r) : Tracks (b.blake r) (blake b r)
    (Blake2b256.Batch.ideal Blake2b256.Model.hash r) (Direct m b) :=
  Tracks.turn _ _ (fun h => h.blake r)

private theorem fingerprint (job plan) :
    Tracks (fingerprintM b.sha job plan) (fingerprintM (sha m b) job plan)
      (fingerprintM (m := Id) (Sha256.Batch.ideal m.sha) job plan) (Direct m b) := by
  unfold fingerprintM Sha256.Batch.runSingleDigestM
  repeat' first | exact Tracks.pure _ | exact sha_turn m b _ | apply Tracks.bind | (intro a) | split

private theorem header (job plan) :
    Tracks (headerM b.sha job plan) (headerM (sha m b) job plan)
      (headerM (m := Id) (Sha256.Batch.ideal m.sha) job plan) (Direct m b) := by
  unfold headerM Sha256.Batch.runDoubleAtM
  repeat' first | exact Tracks.pure _ | exact sha_turn m b _ | apply Tracks.bind | (intro a) | split

private theorem identities (job domain inputs) :
    Tracks (Sha256.Batch.runDoubleIndexedM b.sha job domain inputs) (Sha256.Batch.runDoubleIndexedM (sha m b) job domain inputs)
      (Sha256.Batch.runDoubleIndexedM (m := Id) (Sha256.Batch.ideal m.sha) job domain inputs) (Direct m b) := by
  unfold Sha256.Batch.runDoubleIndexedM
  repeat' first | exact Tracks.pure _ | exact sha_turn m b _ | apply Tracks.bind | (intro a) | split | dsimp only

private theorem parents (job domain inputs) :
    Tracks (Sha256.Batch.runDoubleM b.sha job domain inputs) (Sha256.Batch.runDoubleM (sha m b) job domain inputs)
      (Sha256.Batch.runDoubleM (m := Id) (Sha256.Batch.ideal m.sha) job domain inputs) (Direct m b) := by
  unfold Sha256.Batch.runDoubleM
  repeat' first | exact Tracks.pure _ | exact sha_turn m b _ | apply Tracks.bind | (intro a) | split

private theorem tree (job fuel level mutated nodes) :
    Tracks (TransactionMerkle.reduceBatchesM b.sha job fuel level mutated nodes)
      (TransactionMerkle.reduceBatchesM (sha m b) job fuel level mutated nodes)
      (TransactionMerkle.reduceBatchesM (m := Id) (Sha256.Batch.ideal m.sha) job fuel level mutated nodes) (Direct m b) := by
  induction fuel generalizing level mutated nodes with
  | zero => cases nodes with
    | nil => exact Tracks.pure _
    | cons h t => cases t <;> exact Tracks.pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact Tracks.pure _
    · exact Tracks.pure _
    simp only [TransactionMerkle.reduceBatchesM]
    apply Tracks.bind (parents m b _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih _ _ _

private theorem padded (job fuel level nodes) :
    Tracks (AuthorizationMerkle.reducePaddedM b.blake job fuel level nodes)
      (AuthorizationMerkle.reducePaddedM (blake b) job fuel level nodes)
      (AuthorizationMerkle.reducePaddedM (m := Id) (Blake2b256.Batch.ideal Blake2b256.Model.hash) job fuel level nodes)
      (Direct m b) := by
  induction fuel generalizing level nodes with
  | zero => cases nodes with
    | nil => exact Tracks.pure _
    | cons h t => cases t <;> exact Tracks.pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact Tracks.pure _
    · exact Tracks.pure _
    simp only [AuthorizationMerkle.reducePaddedM]
    apply Tracks.bind (blake_turn m b _)
    intro rs
    split
    · exact Tracks.pure _
    · exact ih _ _

private theorem authorization (job leaves n) :
    Tracks (AuthorizationMerkle.reduceM b.blake job leaves n)
      (AuthorizationMerkle.reduceM (blake b) job leaves n)
      (AuthorizationMerkle.reduceM (m := Id) (Blake2b256.Batch.ideal Blake2b256.Model.hash) job leaves n)
      (Direct m b) := by
  unfold AuthorizationMerkle.reduceM
  repeat' first | exact Tracks.pure _ | exact padded m b _ _ _ _ | split

theorem frontier (send : List Blake2b256.Batch.Request → BranchProbe.Transport (List Blake2b256.Batch.Reply))
    (ideal : List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply)
    {ready : Prop} (available : ready → ∀ r, send r = pure (ideal r)) (scope limit fuel work) :
    Tracks (Staged.runWorkM send scope limit fuel work)
      (Staged.runWorkM (fun r => turn (send r) (ideal r)) scope limit fuel work)
      (Staged.runWorkM (m := Id) ideal scope limit fuel work) ready := by
  induction fuel generalizing work with
  | zero => cases work <;> exact Tracks.pure _
  | succ fuel ih =>
    cases work with
    | done => exact Tracks.pure _
    | hash =>
      simp only [Staged.runWorkM]
      repeat' first
        | exact Tracks.pure _
        | exact Tracks.turn _ _ (fun h => available h _)
        | exact ih _
        | apply Tracks.bind
        | intro a
        | split

private theorem transactions (job i txs ids) :
    Tracks (projectTransactionsM b.blake job i txs ids) (projectTransactionsM (blake b) job i txs ids)
      (projectTransactionsM (m := Id) (Blake2b256.Batch.ideal Blake2b256.Model.hash) job i txs ids) (Direct m b) := by
  induction txs generalizing i ids with
  | nil => cases ids <;> exact Tracks.pure _
  | cons tx rest ih =>
    cases tx with
    | preV5 =>
      cases ids with
      | nil => exact Tracks.pure _
      | cons =>
        simp only [projectTransactionsM]
        apply Tracks.bind (ih _ _)
        rintro (_|_) <;> exact Tracks.pure _
    | v5 | v6 =>
      simp only [projectTransactionsM, Staged.runM]
      repeat' first
        | exact Tracks.pure _
        | exact ih _ _
        | exact frontier b.blake (Blake2b256.Batch.ideal Blake2b256.Model.hash) (Direct.blake (m := m)) _ _ _ _
        | apply Tracks.bind
        | intro a
        | split

private theorem decode (cursor) :
    Tracks (decodeExactM b.sha b.blake b.job cursor) (decodeExactM (sha m b) (blake b) b.job cursor)
      (decodeExactM (m := Id) (Sha256.Batch.ideal m.sha) (Blake2b256.Batch.ideal Blake2b256.Model.hash)
        b.job cursor) (Direct m b) := by
  unfold decodeExactM
  split
  · exact Tracks.pure _
  apply Tracks.bind (fingerprint m b _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (header m b _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (identities m b _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (transactions m b _ _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (tree m b _ _ _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (authorization m b _ _ _)
  rintro (_|_) <;> exact Tracks.pure _

end HistoricalPrepare
open HistoricalPrepare

/-- Only reached SHA/BLAKE batches need service, in execution order. The
ordinary preflight limits on the original plan are independent of delivery. -/
structure HistoricalPrepareService (m : Meaning) (b : Branch.Backend BranchProbe.Transport)
    (c : Branch.Controller) (x : Branch.Candidate) (s : World) (live : World → Prop)
    (scope : MixedBlockValidation.Prepared) : Prop where
  inputs : HistoricalPrepare.Inputs m.sha c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope
  bounds : ∀ plan, MixedBlockProjection.planExact ⟨x.source.raw,0,x.source.raw.size⟩ = .ok plan → ResourceBound plan
  turns : live s → (decodeExactM (sha m b) (blake b) b.job ⟨x.source.raw,0,x.source.raw.size⟩).needs s live

theorem HistoricalPrepareService.ofLocal {m : Meaning} {b} {c : Branch.Controller}
    {x : Branch.Candidate} {s live scope}
    (source : HistoricalPrepare.Inputs m.sha c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope)
    (bounds : ∀ plan, MixedBlockProjection.planExact ⟨x.source.raw,0,x.source.raw.size⟩ = .ok plan → ResourceBound plan)
    (direct : Direct m b) : HistoricalPrepareService m b c x s live scope :=
  ⟨source, bounds, (HistoricalPrepare.decode m b _).direct direct s live⟩

theorem HistoricalPrepareService.source {m b c x s live scope}
    (h : HistoricalPrepareService m b c x s live scope) :
    MixedBlockValidation.prepare m.sha Blake2b256.Model.hash c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok scope :=
  h.inputs.prepare

theorem HistoricalPrepareService.run {m b c x s live scope}
    (h : HistoricalPrepareService m b c x s live scope) (hs : live s) :
    HistoricalAt live s (Branch.prepareM b c x.source) (.ok scope) := by
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨x.source.raw,0,x.source.raw.size⟩
  have prep := h.source
  have front : MixedBlockValidation.nu8Preflight c.active.state = false := by
    cases eq : MixedBlockValidation.nu8Preflight c.active.state <;>
      simp [MixedBlockValidation.prepare,eq,bind,Except.bind] at prep ⊢
  simp only [MixedBlockValidation.prepare,front,Bool.false_eq_true,↓reduceIte,bind,Except.bind] at prep
  generalize decoded : MixedBlockCommitments.decodeExact m.sha Blake2b256.Model.hash ⟨x.source.raw,0,x.source.raw.size⟩ = result at prep
  cases result with
  | error e => contradiction
  | ok commitments =>
    have checked : MixedBlockValidation.prepareFromResult c.active.state commitments x.source.receivedAt =
        .ok scope := prep
    change MixedBlockCommitments.decodeExact m.sha Blake2b256.Model.hash cursor = .ok commitments at decoded
    have planCount : ∃ plan, MixedBlockProjection.planExact cursor = .ok plan ∧
        MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
      cases planned : MixedBlockProjection.planExact cursor with
      | error e => simp [MixedBlockCommitments.decodeExact,planned,bind,Except.bind] at decoded
      | ok plan =>
        cases count : MixedBlockCommitments.checkCount plan.view.transactions.length with
        | error e => simp [MixedBlockCommitments.decodeExact,planned,count,bind,Except.bind] at decoded
        | ok => exact ⟨_,rfl,count⟩
    obtain ⟨plan,planned,count⟩ := planCount
    have staged := (decodeExactM_truthful m.sha Blake2b256.Model.hash _ _ b.job planned count
      (h.bounds _ planned) (Sha256.Batch.ideal_truthful m.sha)
      (Blake2b256.Batch.ideal_truthful Blake2b256.Model.hash) commitments).mpr decoded
    have delivered := (HistoricalPrepare.decode m b cursor).2 s live (h.turns hs)
    rw [staged] at delivered
    simp only [Branch.prepareM,MixedBlockValidation.prepareExactM,front,Bool.false_eq_true,↓reduceIte]
    apply delivered.bind
    intro t _ ht
    exact checked ▸ HistoricalAt.pure ht _

end Zcash.Runtime.NU8Capacity
