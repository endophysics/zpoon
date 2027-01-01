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

/-- A completion turn records its primitive operation and its own wire-domain
check. Preparation represents its hash requests directly in `PrepTurn`. -/
structure Turn where
  traffic : Traffic
  coordinates : Prop
  run : World → World → Prop

/-- Each preparation turn retains the exact request vector, independent of
how it is delivered. Only native delivery has a physical request frame. -/
inductive PrepTurn where
  | sha (requests : List Sha256.Batch.Request)
  | blake (requests : List Blake2b256.Batch.Request)

@[no_expose] def shaWireBytes (req : List Sha256.Batch.Request) : Nat :=
  if req.isEmpty then 0 else (LegacyIdentity.encodeBatch (LegacyIdentity.batchJson req)).utf8ByteSize

@[no_expose] def blakeWireBytes (req : List Blake2b256.Batch.Request) : Nat :=
  if req.isEmpty then 0 else (SignatureDigest.encodeBatch (SignatureDigest.batchJson req)).utf8ByteSize

def PrepTurn.traffic (localHash : Bool) : PrepTurn → Traffic
  | .sha req =>
    ⟨1, req.foldl (fun n r => n + r.input.size) 0, req.length,
      if localHash then 0 else shaWireBytes req, 0⟩
  | .blake req =>
    ⟨1, req.foldl (fun n r => n + r.input.size) 0, req.length,
      if localHash then 0 else blakeWireBytes req, req.foldl (fun n r => max n r.input.size) 0⟩

def PrepTurn.nativeCoordinates : PrepTurn → Prop
  | .sha req => ∀ r ∈ req, r.job < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧ LegacyIdentity.StageABI r.stage
  | .blake req => SignatureDigest.OrdinaryFits req ∧ saplingDigestBatch req = false

def PrepTurn.total (localHash : Bool) : List PrepTurn → Traffic
  | [] => {}
  | next :: rest => (next.traffic localHash).serial (total localHash rest)

def PrepTurn.run (p : Interpreters) (b : Backend Transport) (step : PrepTurn) (s t : World) : Prop :=
  match step with
  | .sha req => (b.sha req).run s = .ok (.ok (Sha256.Batch.ideal p.sha req)) t
  | .blake req => (b.blake req).run s = .ok (.ok (Blake2b256.Batch.ideal p.blake req)) t

def deliver (run : τ → World → World → Prop) : List τ → World → (World → Prop) → Prop
  | [], s, post => post s
  | next :: rest, s, post => ∃ t, run next s t ∧ deliver run rest t post

private theorem deliver_append (run : τ → World → World → Prop)
    (first rest : List τ) (s : World) (post : World → Prop) :
    deliver run (first ++ rest) s post ↔ deliver run first s (fun t => deliver run rest t post) := by
  induction first generalizing s with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append, deliver, ih]

/-- Expected answers select the primitive schedule along the original source
path, rather than all branches of the effectful decoder. -/
structure ScheduleOf (τ α : Type) where
  value : α
  turns : List τ

instance : Monad (ScheduleOf τ) where
  pure a := ⟨a, []⟩
  bind x f :=
    let next := f x.value
    ⟨next.value, x.turns ++ next.turns⟩

abbrev Schedule := ScheduleOf Turn

def ScheduleOf.needs (schedule : Schedule α) : World → (World → Prop) → Prop :=
  deliver Turn.run schedule.turns

abbrev PrepSchedule := ScheduleOf PrepTurn

def ScheduleOf.traffic (schedule : PrepSchedule α) (localHash : Bool) : Traffic :=
  PrepTurn.total localHash schedule.turns

def PrepSchedule.needs (schedule : PrepSchedule α) (p : Interpreters) (b : Backend Transport) :
    World → (World → Prop) → Prop :=
  deliver (PrepTurn.run p b) schedule.turns

abbrev TransportAt (act : Transport α) (expected : α) (s : World)
    (post : World → Prop) :=
  ∃ t, act.run s = .ok (.ok expected) t ∧ post t

def turn (act : Transport α) (expected : α) (traffic : Traffic) (coordinates : Prop) : Schedule α :=
  ⟨expected, [⟨traffic, coordinates, fun s t => act.run s = .ok (.ok expected) t⟩]⟩

@[no_expose] def blakeCoordinates (req : List Blake2b256.Batch.Request) : Prop :=
  req.all SignatureDigest.requestInRange = true

def shaTurn (p : Interpreters) (req : List Sha256.Batch.Request) : PrepSchedule (List Sha256.Batch.Reply) :=
  ⟨Sha256.Batch.ideal p.sha req, [.sha req]⟩

def blakeTurn (p : Interpreters) (req : List Blake2b256.Batch.Request) : PrepSchedule (List Blake2b256.Batch.Reply) :=
  ⟨Blake2b256.Batch.ideal p.blake req, [.blake req]⟩

/-- Each selected local digest turn returns in the entering IO world, even
for request tags or sizes that have no native wire representation. -/
structure LocalDigests (p : Interpreters) (b : Backend Transport) : Prop where
  sha : ∀ req s, (b.sha req).run s = .ok (.ok (Sha256.Batch.ideal p.sha req)) s
  blake : ∀ req s, (b.blake req).run s = .ok (.ok (Blake2b256.Batch.ideal p.blake req)) s

theorem LocalDigests.deliver {p b} (localDigests : LocalDigests p b)
    {turns : List PrepTurn} {s : World} {post : World → Prop} (ready : post s) :
    deliver (PrepTurn.run p b) turns s post := by
  induction turns with
  | nil => exact ready
  | cons t _ ih =>
    refine ⟨s, ?_, ih⟩
    cases t with
    | sha req => exact localDigests.sha req s
    | blake req => exact localDigests.blake req s

theorem PrepTurn.total_local (turns : List PrepTurn) :
    PrepTurn.total true turns = { PrepTurn.total false turns with wire := 0 } := by
  induction turns with
  | nil => rfl
  | cons t rest ih =>
    cases t <;> simp [PrepTurn.total, PrepTurn.traffic, Traffic.serial, ih]

/-- The pure interpretation, primitive demand and live implementation have
the same control flow. World preservation is threaded through each turn. -/
def TracksWith (run : τ → World → World → Prop)
    (act : Transport α) (plan : ScheduleOf τ α) (expected : Id α) : Prop :=
  plan.value = expected ∧ ∀ s post, deliver run plan.turns s post → TransportAt act expected s post

theorem TracksWith.pure {run : τ → World → World → Prop} (a : α) :
    TracksWith run (pure a) (pure a) (pure a) :=
  ⟨rfl, fun s _ h => ⟨s,rfl,h⟩⟩

theorem TracksWith.bind {run : τ → World → World → Prop}
    {act : Transport α} {plan : ScheduleOf τ α} {value : Id α}
    {f : α → Transport β} {g : α → ScheduleOf τ β} {k : α → Id β}
    (first : TracksWith run act plan value) (rest : ∀ a, TracksWith run (f a) (g a) (k a)) :
    TracksWith run (act >>= f) (plan >>= g) (value >>= k) := by
  obtain ⟨rfl,delivery⟩ := first
  refine ⟨(rest plan.value).1,?_⟩
  intro s post needs
  obtain ⟨u,entered,tail⟩ := delivery s (fun u => deliver run (g plan.value).turns u post)
    ((deliver_append run plan.turns (g plan.value).turns s post).mp needs)
  obtain ⟨t,result,final⟩ := (rest plan.value).2 u post tail
  refine ⟨t,?_,final⟩
  change EST.bind act.run (ExceptT.bindCont f) s = _
  simp only [EST.bind, entered, ExceptT.bindCont]
  exact result

abbrev Tracks (act : Transport α) (plan : Schedule α) (expected : Id α) : Prop :=
  TracksWith Turn.run act plan expected

theorem Tracks.pure (a : α) : Tracks (pure a) (pure a) (pure a) :=
  TracksWith.pure a

theorem Tracks.turn (act : Transport α) (expected : α) (traffic : Traffic) (coordinates : Prop) :
    Tracks act (WorkerPreparation.turn act expected traffic coordinates) expected :=
  ⟨rfl, fun _ _ h => h⟩

theorem Tracks.bind {act : Transport α} {plan : Schedule α} {value : Id α}
    {f : α → Transport β} {g : α → Schedule β} {k : α → Id β}
    (first : Tracks act plan value) (rest : ∀ a, Tracks (f a) (g a) (k a)) :
    Tracks (act >>= f) (plan >>= g) (value >>= k) :=
  TracksWith.bind first rest

variable (p : Interpreters) (b : Backend Transport)

local notation "PrepTracks" => TracksWith (PrepTurn.run p b)

private theorem sha_track (r) : PrepTracks (b.sha r) (shaTurn p r) (Sha256.Batch.ideal p.sha r) :=
  ⟨rfl, fun _ _ h => h⟩

private theorem blake_track (r) : PrepTracks (b.blake r) (blakeTurn p r) (Blake2b256.Batch.ideal p.blake r) :=
  ⟨rfl, fun _ _ h => h⟩

private theorem fingerprint (job plan) :
    PrepTracks (fingerprintM b.sha job plan) (fingerprintM (shaTurn p) job plan)
      (fingerprintM (m := Id) (Sha256.Batch.ideal p.sha) job plan) := by
  unfold fingerprintM Sha256.Batch.runSingleDigestM
  repeat' first | exact TracksWith.pure _ | exact sha_track p b _ | apply TracksWith.bind | intro a | split

private theorem header (job plan) :
    PrepTracks (headerM b.sha job plan) (headerM (shaTurn p) job plan)
      (headerM (m := Id) (Sha256.Batch.ideal p.sha) job plan) := by
  unfold headerM Sha256.Batch.runDoubleAtM
  repeat' first | exact TracksWith.pure _ | exact sha_track p b _ | apply TracksWith.bind | intro a | split

private theorem identities (job domain inputs) :
    PrepTracks (Sha256.Batch.runDoubleIndexedM b.sha job domain inputs)
      (Sha256.Batch.runDoubleIndexedM (shaTurn p) job domain inputs)
      (Sha256.Batch.runDoubleIndexedM (m := Id) (Sha256.Batch.ideal p.sha) job domain inputs) := by
  unfold Sha256.Batch.runDoubleIndexedM
  repeat' first | exact TracksWith.pure _ | exact sha_track p b _ | apply TracksWith.bind | intro a | split | dsimp only

private theorem parents (job domain inputs) :
    PrepTracks (Sha256.Batch.runDoubleM b.sha job domain inputs) (Sha256.Batch.runDoubleM (shaTurn p) job domain inputs)
      (Sha256.Batch.runDoubleM (m := Id) (Sha256.Batch.ideal p.sha) job domain inputs) := by
  unfold Sha256.Batch.runDoubleM
  repeat' first | exact TracksWith.pure _ | exact sha_track p b _ | apply TracksWith.bind | intro a | split

private theorem tree (job fuel level mutated nodes) :
    PrepTracks (TransactionMerkle.reduceBatchesM b.sha job fuel level mutated nodes)
      (TransactionMerkle.reduceBatchesM (shaTurn p) job fuel level mutated nodes)
      (TransactionMerkle.reduceBatchesM (m := Id) (Sha256.Batch.ideal p.sha) job fuel level mutated nodes) := by
  induction fuel generalizing level mutated nodes with
  | zero => cases nodes with
    | nil => exact TracksWith.pure _
    | cons h t => cases t <;> exact TracksWith.pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact TracksWith.pure _
    · exact TracksWith.pure _
    simp only [TransactionMerkle.reduceBatchesM]
    apply TracksWith.bind (parents p b _ _ _)
    rintro (_|_)
    · exact TracksWith.pure _
    · exact ih _ _ _

private theorem padded (job fuel level nodes) :
    PrepTracks (AuthorizationMerkle.reducePaddedM b.blake job fuel level nodes)
      (AuthorizationMerkle.reducePaddedM (blakeTurn p) job fuel level nodes)
      (AuthorizationMerkle.reducePaddedM (m := Id) (Blake2b256.Batch.ideal p.blake) job fuel level nodes) := by
  induction fuel generalizing level nodes with
  | zero => cases nodes with
    | nil => exact TracksWith.pure _
    | cons h t => cases t <;> exact TracksWith.pure _
  | succ fuel ih =>
    rcases nodes with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · exact TracksWith.pure _
    · exact TracksWith.pure _
    simp only [AuthorizationMerkle.reducePaddedM]
    apply TracksWith.bind (blake_track p b _)
    intro rs
    split
    · exact TracksWith.pure _
    · exact ih _ _

private theorem authorization (job leaves n) :
    PrepTracks (AuthorizationMerkle.reduceM b.blake job leaves n)
      (AuthorizationMerkle.reduceM (blakeTurn p) job leaves n)
      (AuthorizationMerkle.reduceM (m := Id) (Blake2b256.Batch.ideal p.blake) job leaves n) := by
  unfold AuthorizationMerkle.reduceM
  repeat' first | exact TracksWith.pure _ | exact padded p b _ _ _ _ | split

private theorem frontier (scope limit fuel work) :
    PrepTracks (Staged.runWorkM b.blake scope limit fuel work)
      (Staged.runWorkM (blakeTurn p) scope limit fuel work)
      (Staged.runWorkM (m := Id) (Blake2b256.Batch.ideal p.blake) scope limit fuel work) := by
  induction fuel generalizing work with
  | zero => cases work <;> exact TracksWith.pure _
  | succ fuel ih =>
    cases work with
    | done => exact TracksWith.pure _
    | hash =>
      simp only [Staged.runWorkM]
      repeat' first | exact TracksWith.pure _ | exact blake_track p b _ | exact ih _ | apply TracksWith.bind | intro a | split

private theorem transactions (job i txs ids) :
    PrepTracks (projectTransactionsM b.blake job i txs ids) (projectTransactionsM (blakeTurn p) job i txs ids)
      (projectTransactionsM (m := Id) (Blake2b256.Batch.ideal p.blake) job i txs ids) := by
  induction txs generalizing i ids with
  | nil => cases ids <;> exact TracksWith.pure _
  | cons tx rest ih =>
    cases tx with
    | preV5 =>
      cases ids with
      | nil => exact TracksWith.pure _
      | cons =>
        simp only [projectTransactionsM]
        apply TracksWith.bind (ih _ _)
        rintro (_|_) <;> exact TracksWith.pure _
    | v5 | v6 =>
      simp only [projectTransactionsM, Staged.runM]
      repeat' first | exact TracksWith.pure _ | exact ih _ _ | exact frontier p b _ _ _ _ |
        apply TracksWith.bind | intro a | split

def demand (input : Input) : PrepSchedule (Except Error MixedBlockCommitments.Result) :=
  decodeExactM (shaTurn p) (blakeTurn p) b.job ⟨input.raw,0,input.raw.size⟩

private theorem decode (input : Input) :
    PrepTracks (decodeExactM b.sha b.blake b.job ⟨input.raw,0,input.raw.size⟩) (demand p b input)
      (decodeExactM (m := Id) (Sha256.Batch.ideal p.sha) (Blake2b256.Batch.ideal p.blake)
        b.job ⟨input.raw,0,input.raw.size⟩) := by
  unfold demand decodeExactM
  split
  · exact TracksWith.pure _
  apply TracksWith.bind (fingerprint p b _ _)
  rintro (_|_)
  · exact TracksWith.pure _
  apply TracksWith.bind (header p b _ _)
  rintro (_|_)
  · exact TracksWith.pure _
  apply TracksWith.bind (identities p b _ _ _)
  rintro (_|_)
  · exact TracksWith.pure _
  apply TracksWith.bind (transactions p b _ _ _ _)
  rintro (_|_)
  · exact TracksWith.pure _
  apply TracksWith.bind (tree p b _ _ _ _ _)
  rintro (_|_)
  · exact TracksWith.pure _
  apply TracksWith.bind (authorization p b _ _ _)
  rintro (_|_) <;> exact TracksWith.pure _

/-- An accepted source within the original block byte limit needs only
primitive deliveries at its reached turns. The staged resource checks
follow from the original frame and parsed transaction fields. -/
theorem prepare_at {p b c x scope s post}
    (source : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.raw,0,x.raw.size⟩ x.receivedAt = .ok scope)
    (small : x.raw.size ≤ Zcash.Types.maxBlockBytes)
    (turns : PrepSchedule.needs (demand p b x) p b s post) :
    TransportAt (prepareM b c x) (.ok scope) s post := by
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

/-- The issued local backend realizes the original preparation in place.
No provider cursor, transport quota, or request-coordinate premise is used. -/
theorem prepare_at_local {p b c x scope s}
    (source : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.raw,0,x.raw.size⟩ x.receivedAt = .ok scope)
    (small : x.raw.size ≤ Zcash.Types.maxBlockBytes)
    (localDigests : LocalDigests p b) :
    (prepareM b c x).run s = .ok (.ok (.ok scope)) s := by
  obtain ⟨t, ran, rfl⟩ := prepare_at (c := c) (x := x) source small
    (s := s) (post := (· = s)) (localDigests.deliver rfl)
  exact ran

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation
