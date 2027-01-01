module

public import Zcash.Runtime.Historical.BranchStagedIO
public import Zcash.Runtime.Historical.WorkerWorld
public import Zcash.Runtime.Historical.WorkerPreparationEnvelope
public import Zcash.Runtime.Historical.WorkerPreparationShaWire
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
public import Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Commitments Zcash.Transaction.Digest.V5
open MixedBlockCommitments.Staged
open WorkerReplay (World)

/-- Work counts and peak physical request width are different units. Zero
wire bytes mean that the empty batch does not enter the native exchange. -/
structure Traffic where
  calls : Nat := 0
  bytes : Nat := 0
  width : Nat := 0
  wire : Nat := 0
  blakeInput : Nat := 0

def Traffic.serial (a b : Traffic) : Traffic :=
  ⟨a.calls + b.calls, a.bytes + b.bytes, max a.width b.width, max a.wire b.wire,
    max a.blakeInput b.blakeInput⟩

def Traffic.Fits (need capacity : Traffic) : Prop :=
  need.calls ≤ capacity.calls ∧ need.bytes ≤ capacity.bytes ∧ need.width ≤ capacity.width ∧
    need.wire ≤ capacity.wire ∧ need.blakeInput ≤ capacity.blakeInput

theorem Traffic.Fits.tail {first rest capacity : Traffic} (h : (first.serial rest).Fits capacity) :
    rest.Fits capacity :=
  ⟨(Nat.le_add_left ..).trans h.1, (Nat.le_add_left ..).trans h.2.1,
    (Nat.le_max_right ..).trans h.2.2.1, (Nat.le_max_right ..).trans h.2.2.2.1,
    (Nat.le_max_right ..).trans h.2.2.2.2⟩

/-- Each primitive records its own wire-domain check and its exact expected
result. Neither a different input nor an arbitrary repeat is demanded. -/
structure Turn where
  traffic : Traffic
  coordinates : Prop
  run : World → World → Prop

def Turn.total : List Turn → Traffic
  | [] => {}
  | next :: rest => next.traffic.serial (total rest)

def Turn.deliver : List Turn → World → (World → Prop) → Prop
  | [], s, post => post s
  | next :: rest, s, post => ∃ t, next.run s t ∧ deliver rest t post

private theorem deliver_append (first rest : List Turn) (s : World) (post : World → Prop) :
    Turn.deliver (first ++ rest) s post ↔ Turn.deliver first s (fun t => Turn.deliver rest t post) := by
  induction first generalizing s with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append, Turn.deliver, ih]

/-- Expected answers select the primitive schedule along the original source
path, rather than all branches of the effectful decoder. -/
structure Schedule (α : Type) where
  value : α
  turns : List Turn

instance : Monad Schedule where
  pure a := ⟨a, []⟩
  bind x f := ⟨(f x.value).value, x.turns ++ (f x.value).turns⟩

def Schedule.traffic (schedule : Schedule α) : Traffic := Turn.total schedule.turns

def Schedule.needs (schedule : Schedule α) : World → (World → Prop) → Prop :=
  Turn.deliver schedule.turns

abbrev TransportAt (act : Transport α) (expected : α) (s : World)
    (post : World → Prop) :=
  ∃ t, act.run s = .ok (.ok expected) t ∧ post t

def turn (act : Transport α) (expected : α) (traffic : Traffic) (coordinates : Prop) : Schedule α :=
  ⟨expected, [⟨traffic, coordinates, fun s t => act.run s = .ok (.ok expected) t⟩]⟩

@[no_expose] def shaWireBytes (req : List Sha256.Batch.Request) : Nat :=
  if req.isEmpty then 0 else (LegacyIdentity.encodeBatch (LegacyIdentity.batchJson req)).utf8ByteSize

@[no_expose] def blakeWireBytes (req : List Blake2b256.Batch.Request) : Nat :=
  if req.isEmpty then 0 else (SignatureDigest.encodeBatch (SignatureDigest.batchJson req)).utf8ByteSize

@[no_expose] def blakeCoordinates (req : List Blake2b256.Batch.Request) : Prop :=
  req.all SignatureDigest.requestInRange = true

def shaTurn (p : Interpreters) (b : Backend Transport) (req : List Sha256.Batch.Request) :=
  turn (b.sha req) (Sha256.Batch.ideal p.sha req)
    ⟨1, req.foldl (fun n r => n + r.input.size) 0, req.length, shaWireBytes req, 0⟩
    (∀ r ∈ req, r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧ LegacyIdentity.StageABI r.stage)

def blakeTurn (p : Interpreters) (b : Backend Transport) (req : List Blake2b256.Batch.Request) :=
  turn (b.blake req) (Blake2b256.Batch.ideal p.blake req)
    ⟨1, req.foldl (fun n r => n + r.input.size) 0, req.length, blakeWireBytes req,
      req.foldl (fun n r => max n r.input.size) 0⟩
    (SignatureDigest.OrdinaryFits req ∧ saplingDigestBatch req = false)

/-- The pure interpretation, primitive demand and live implementation have
the same control flow. World preservation is threaded through each turn. -/
def Tracks (act : Transport α) (p : Schedule α) (expected : Id α) : Prop :=
  p.value = expected ∧ ∀ s post, p.needs s post → TransportAt act expected s post

theorem Tracks.pure (a : α) : Tracks (pure a) (pure a) (pure a) :=
  ⟨rfl, fun s _ h => ⟨s,rfl,h⟩⟩

theorem Tracks.turn (act : Transport α) (expected : α) (traffic : Traffic) (coordinates : Prop) :
    Tracks act (WorkerPreparation.turn act expected traffic coordinates) expected := ⟨rfl, fun _ _ h => h⟩

theorem Tracks.bind {act : Transport α} {plan : Schedule α} {value : Id α}
    {f : α → Transport β} {g : α → Schedule β} {k : α → Id β}
    (first : Tracks act plan value) (rest : ∀ a, Tracks (f a) (g a) (k a)) :
    Tracks (act >>= f) (plan >>= g) (value >>= k) := by
  obtain ⟨rfl,delivery⟩ := first
  refine ⟨(rest plan.value).1,?_⟩
  intro s post needs
  obtain ⟨u,run,tail⟩ := delivery s (fun u => (g plan.value).needs u post)
    ((deliver_append plan.turns (g plan.value).turns s post).mp needs)
  obtain ⟨t,result,final⟩ := (rest plan.value).2 u post tail
  refine ⟨t,?_,final⟩
  change EST.bind act.run (ExceptT.bindCont f) s = _
  simp only [EST.bind, run, ExceptT.bindCont]
  exact result

variable (p : Interpreters) (b : Backend Transport)

private theorem sha_track (r) : Tracks (b.sha r) (shaTurn p b r) (Sha256.Batch.ideal p.sha r) :=
  Tracks.turn _ _ _ _

private theorem blake_track (r) : Tracks (b.blake r) (blakeTurn p b r) (Blake2b256.Batch.ideal p.blake r) :=
  Tracks.turn _ _ _ _

private theorem fingerprint (job plan) :
    Tracks (fingerprintM b.sha job plan) (fingerprintM (shaTurn p b) job plan)
      (fingerprintM (m := Id) (Sha256.Batch.ideal p.sha) job plan) := by
  unfold fingerprintM Sha256.Batch.runSingleDigestM
  repeat' first | exact Tracks.pure _ | exact sha_track p b _ | apply Tracks.bind | intro a | split

private theorem header (job plan) :
    Tracks (headerM b.sha job plan) (headerM (shaTurn p b) job plan)
      (headerM (m := Id) (Sha256.Batch.ideal p.sha) job plan) := by
  unfold headerM Sha256.Batch.runDoubleAtM
  repeat' first | exact Tracks.pure _ | exact sha_track p b _ | apply Tracks.bind | intro a | split

private theorem identities (job domain inputs) :
    Tracks (Sha256.Batch.runDoubleIndexedM b.sha job domain inputs)
      (Sha256.Batch.runDoubleIndexedM (shaTurn p b) job domain inputs)
      (Sha256.Batch.runDoubleIndexedM (m := Id) (Sha256.Batch.ideal p.sha) job domain inputs) := by
  unfold Sha256.Batch.runDoubleIndexedM
  repeat' first | exact Tracks.pure _ | exact sha_track p b _ | apply Tracks.bind | intro a | split | dsimp only

private theorem parents (job domain inputs) :
    Tracks (Sha256.Batch.runDoubleM b.sha job domain inputs) (Sha256.Batch.runDoubleM (shaTurn p b) job domain inputs)
      (Sha256.Batch.runDoubleM (m := Id) (Sha256.Batch.ideal p.sha) job domain inputs) := by
  unfold Sha256.Batch.runDoubleM
  repeat' first | exact Tracks.pure _ | exact sha_track p b _ | apply Tracks.bind | intro a | split

private theorem tree (job fuel level mutated nodes) :
    Tracks (TransactionMerkle.reduceBatchesM b.sha job fuel level mutated nodes)
      (TransactionMerkle.reduceBatchesM (shaTurn p b) job fuel level mutated nodes)
      (TransactionMerkle.reduceBatchesM (m := Id) (Sha256.Batch.ideal p.sha) job fuel level mutated nodes) := by
  induction fuel generalizing level mutated nodes with
  | zero => cases nodes with
    | nil => exact Tracks.pure _
    | cons h t => cases t <;> exact Tracks.pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact Tracks.pure _
    · exact Tracks.pure _
    simp only [TransactionMerkle.reduceBatchesM]
    apply Tracks.bind (parents p b _ _ _)
    rintro (_|_)
    · exact Tracks.pure _
    · exact ih _ _ _

private theorem padded (job fuel level nodes) :
    Tracks (AuthorizationMerkle.reducePaddedM b.blake job fuel level nodes)
      (AuthorizationMerkle.reducePaddedM (blakeTurn p b) job fuel level nodes)
      (AuthorizationMerkle.reducePaddedM (m := Id) (Blake2b256.Batch.ideal p.blake) job fuel level nodes) := by
  induction fuel generalizing level nodes with
  | zero => cases nodes with
    | nil => exact Tracks.pure _
    | cons h t => cases t <;> exact Tracks.pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact Tracks.pure _
    · exact Tracks.pure _
    simp only [AuthorizationMerkle.reducePaddedM]
    apply Tracks.bind (blake_track p b _)
    intro rs
    split
    · exact Tracks.pure _
    · exact ih _ _

private theorem authorization (job leaves n) :
    Tracks (AuthorizationMerkle.reduceM b.blake job leaves n)
      (AuthorizationMerkle.reduceM (blakeTurn p b) job leaves n)
      (AuthorizationMerkle.reduceM (m := Id) (Blake2b256.Batch.ideal p.blake) job leaves n) := by
  unfold AuthorizationMerkle.reduceM
  repeat' first | exact Tracks.pure _ | exact padded p b _ _ _ _ | split

private theorem frontier (scope limit fuel work) :
    Tracks (Staged.runWorkM b.blake scope limit fuel work)
      (Staged.runWorkM (blakeTurn p b) scope limit fuel work)
      (Staged.runWorkM (m := Id) (Blake2b256.Batch.ideal p.blake) scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> exact Tracks.pure _
  | succ fuel ih =>
    cases work with
    | done => exact Tracks.pure _
    | hash =>
      simp only [Staged.runWorkM]
      repeat' first | exact Tracks.pure _ | exact blake_track p b _ | exact ih _ | apply Tracks.bind | intro a | split

private theorem transactions (job i txs ids) :
    Tracks (projectTransactionsM b.blake job i txs ids) (projectTransactionsM (blakeTurn p b) job i txs ids)
      (projectTransactionsM (m := Id) (Blake2b256.Batch.ideal p.blake) job i txs ids) := by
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
      repeat' first | exact Tracks.pure _ | exact ih _ _ | exact frontier p b _ _ _ _ |
        apply Tracks.bind | intro a | split

def demand (input : Input) : Schedule (Except Error MixedBlockCommitments.Result) :=
  decodeExactM (shaTurn p b) (blakeTurn p b) b.job ⟨input.raw,0,input.raw.size⟩

private theorem decode (input : Input) :
    Tracks (decodeExactM b.sha b.blake b.job ⟨input.raw,0,input.raw.size⟩) (demand p b input)
      (decodeExactM (m := Id) (Sha256.Batch.ideal p.sha) (Blake2b256.Batch.ideal p.blake)
        b.job ⟨input.raw,0,input.raw.size⟩) := by
  unfold demand decodeExactM
  split
  · exact Tracks.pure _
  apply Tracks.bind (fingerprint p b _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (header p b _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (identities p b _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (transactions p b _ _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (tree p b _ _ _ _ _)
  rintro (_|_)
  · exact Tracks.pure _
  apply Tracks.bind (authorization p b _ _ _)
  rintro (_|_) <;> exact Tracks.pure _

/-- An accepted source within the original block byte limit needs only
primitive deliveries at its reached turns. The staged resource checks
follow from the original frame and parsed transaction fields. -/
theorem prepare_at {p b c x scope s post}
    (source : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.raw,0,x.raw.size⟩ x.receivedAt = .ok scope)
    (small : x.raw.size ≤ Zcash.Types.maxBlockBytes)
    (turns : (demand p b x).needs s post) : TransportAt (prepareM b c x) (.ok scope) s post := by
  have front : MixedBlockValidation.nu8Preflight c.active.state = false := by
    cases eq : MixedBlockValidation.nu8Preflight c.active.state <;>
      simp [MixedBlockValidation.prepare,eq,bind,Except.bind] at source ⊢
  simp only [MixedBlockValidation.prepare,front,Bool.false_eq_true,↓reduceIte,bind,Except.bind] at source
  generalize decoded : MixedBlockCommitments.decodeExact p.sha p.blake ⟨x.raw,0,x.raw.size⟩ = result at source
  cases result with
  | error e => contradiction
  | ok commitments =>
    have checked : MixedBlockValidation.prepareFromResult c.active.state commitments x.receivedAt = .ok scope := source
    have planCount : ∃ plan, MixedBlockProjection.planExact ⟨x.raw,0,x.raw.size⟩ = .ok plan ∧
        MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
      cases planned : MixedBlockProjection.planExact ⟨x.raw,0,x.raw.size⟩ with
      | error e => simp [MixedBlockCommitments.decodeExact,planned,bind,Except.bind] at decoded
      | ok plan =>
        cases count : MixedBlockCommitments.checkCount plan.view.transactions.length with
        | error e => simp [MixedBlockCommitments.decodeExact,planned,count,bind,Except.bind] at decoded
        | ok => exact ⟨_,rfl,count⟩
    obtain ⟨plan,planned,count⟩ := planCount
    obtain ⟨wire,framed⟩ := MixedBlockProjection.planExact_sound planned
    have envelope := plan_envelope p.blake wire framed small
    have staged := (decodeExactM_truthful p.sha p.blake _ _ b.job planned count envelope.resource
      (Sha256.Batch.ideal_truthful p.sha) (Blake2b256.Batch.ideal_truthful p.blake) commitments).mpr decoded
    obtain ⟨t,ran,alive⟩ := (decode p b x).2 s post turns
    rw [staged] at ran
    refine ⟨t,?_,alive⟩
    simp only [prepareM,MixedBlockValidation.prepareExactM,front,Bool.false_eq_true,↓reduceIte]
    change decodeExactM b.sha b.blake b.job ⟨x.raw,0,x.raw.size⟩ s = _ at ran
    change EST.bind _ _ s = _
    simp only [EST.bind, ran, ExceptT.bindCont, checked]
    rfl

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation
