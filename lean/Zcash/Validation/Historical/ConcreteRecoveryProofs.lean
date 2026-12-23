module

public import Zcash.Validation.Historical.ConcreteRecovery
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Pools.Sapling.Recovery.ConcreteProofs
public import Zcash.Pools.Orchard.Recovery.ConcreteProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- A successful opt-in finalization has passed the concrete replay and the
unchanged source-bound finisher on the very same scope and receipts. -/
theorem finishConcreteRecovery_checked {blake sinsemilla pedersen scope receipts result}
    (h : finishConcreteRecovery blake sinsemilla pedersen scope receipts = .ok result) :
    checkConcreteRecovery scope receipts = .ok () ∧
      finish blake sinsemilla pedersen scope receipts = .ok result := by
  cases checked : checkConcreteRecovery scope receipts with
  | error e => simp [finishConcreteRecovery, checked] at h
  | ok u =>
    cases u
    exact ⟨rfl, by simpa [finishConcreteRecovery, checked] using h⟩

/-- The actual staged opt-in refines the pure concrete-recovery finisher.
Only the existing hash, history and tree exchange meanings are required; the
recovery hash outputs are checked by the local preflight. -/
theorem finishMConcreteRecovery_success_truthful
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ requests, Truthful blake requests (exchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (accepted : finishMConcreteRecovery (m := Id) exchange historyExchange noteExchange saplingExchange
      job noteJob scope receipts = .ok result) :
    finishConcreteRecovery blake sinsemilla pedersen scope receipts = .ok result := by
  cases checked : checkConcreteRecovery scope receipts with
  | error e => simp [finishMConcreteRecovery, checked] at accepted
  | ok u =>
    cases u
    have staged : finishM (m := Id) exchange historyExchange noteExchange saplingExchange
        job noteJob scope receipts = .ok result := by
      simpa [finishMConcreteRecovery, checked] using accepted
    have pureResult := finishM_success_truthful blake exchange truth historyExchange historyTruth
      noteExchange noteTruth saplingExchange saplingTruth job noteJob scope receipts result staged
    simpa [finishConcreteRecovery, checked] using pureResult

/-- Each original output is paired in order with a replayed note whose
non-hash primitive meanings establish the independent recovery relation. -/
inductive SaplingConcreteRows (p : Zcash.Pools.Sapling.Recovery.Primitives)
    (v : ActionAuthorization.TxView) :
    List Zcash.Pools.Sapling.WireV5.Output.View →
    List Zcash.Pools.Sapling.Recovery.Trace → Prop
  | nil : SaplingConcreteRows p v [] []
  | cons (a as t ts n)
      (replay : Zcash.Pools.Sapling.Recovery.checkConcrete (a.materialize v.bytes) t.calls = .ok n)
      (related : Zcash.Pools.Sapling.Recovery.Related
        (Zcash.Pools.Sapling.Recovery.concretePrimitives p) (a.materialize v.bytes) n)
      (tail : SaplingConcreteRows p v as ts) : SaplingConcreteRows p v (a :: as) (t :: ts)

inductive IronwoodConcreteRows (p : Zcash.Pools.Orchard.Recovery.Primitives)
    (raw : ByteArray) :
    List Zcash.Pools.Orchard.WireV5.Action.View →
    List Zcash.Pools.Orchard.Recovery.Trace → Prop
  | nil : IronwoodConcreteRows p raw [] []
  | cons (a as t ts n)
      (replay : Zcash.Pools.Orchard.Recovery.checkConcrete (a.materialize raw) t.calls = .ok n)
      (related : Zcash.Pools.Orchard.Recovery.Related
        (Zcash.Pools.Orchard.Recovery.concretePrimitives p) (a.materialize raw) n)
      (tail : IronwoodConcreteRows p raw as ts) : IronwoodConcreteRows p raw (a :: as) (t :: ts)

private theorem saplingRows_sound {p v as ts}
    (truth : ∀ t ∈ ts, Zcash.Pools.Sapling.Recovery.NonHashTruthful p t.calls)
    (ok : saplingRows v as ts = .ok ()) : SaplingConcreteRows p v as ts := by
  induction as generalizing ts with
  | nil =>
    cases ts with
    | nil => exact .nil
    | cons t ts => simp [saplingRows] at ok
  | cons a as ih =>
    cases ts with
    | nil => simp [saplingRows] at ok
    | cons t ts =>
      cases ran : Zcash.Pools.Sapling.Recovery.checkConcrete (a.materialize v.bytes) t.calls with
      | error e => simp [saplingRows, ran, Except.mapError, Except.bind] at ok
      | ok n =>
        have tail : saplingRows v as ts = .ok () := by
          simpa [saplingRows, ran, Except.mapError, Except.bind] using ok
        exact .cons a as t ts n ran
          (Zcash.Pools.Sapling.Recovery.checkConcrete_sound (truth t (by simp)) ran)
          (ih (fun u mem => truth u (List.mem_cons_of_mem _ mem)) tail)

private theorem ironwoodRows_sound {p raw as ts}
    (truth : ∀ t ∈ ts, Zcash.Pools.Orchard.Recovery.NonHashTruthful p t.calls)
    (ok : ironwoodRows raw as ts = .ok ()) : IronwoodConcreteRows p raw as ts := by
  induction as generalizing ts with
  | nil =>
    cases ts with
    | nil => exact .nil
    | cons t ts => simp [ironwoodRows] at ok
  | cons a as ih =>
    cases ts with
    | nil => simp [ironwoodRows] at ok
    | cons t ts =>
      cases ran : Zcash.Pools.Orchard.Recovery.checkConcrete (a.materialize raw) t.calls with
      | error e => simp [ironwoodRows, ran, Except.mapError, Except.bind] at ok
      | ok n =>
        have tail : ironwoodRows raw as ts = .ok () := by
          simpa [ironwoodRows, ran, Except.mapError, Except.bind] using ok
        exact .cons a as t ts n ran
          (Zcash.Pools.Orchard.Recovery.checkConcrete_sound (truth t (by simp)) ran)
          (ih (fun u mem => truth u (List.mem_cons_of_mem _ mem)) tail)

/-- Success of the actual finisher yields the ordered Sapling relation under
only non-hash meanings for the selected receipt. -/
theorem finishConcreteRecovery_sapling {blake sinsemilla pedersen scope receipts result v r p}
    (h : finishConcreteRecovery blake sinsemilla pedersen scope receipts = .ok result)
    (selected : SaplingRecovery.selected scope.commitments.projection = some v)
    (response : SaplingRecovery.responses receipts = [r])
    (truth : ∀ t ∈ r.saplingRecovery, Zcash.Pools.Sapling.Recovery.NonHashTruthful p t.calls) :
    SaplingConcreteRows p v (SaplingAuthorization.componentOf v).outputs r.saplingRecovery := by
  have pre := (finishConcreteRecovery_checked h).1
  cases checked : saplingRows v (SaplingAuthorization.componentOf v).outputs r.saplingRecovery with
  | error e => simp [checkConcreteRecovery, saplingConcreteCheck, selected, response, checked,
      Except.bind] at pre
  | ok u =>
    cases u
    exact saplingRows_sound truth checked

/-- The same result for every original Ironwood action in the selected receipt. -/
theorem finishConcreteRecovery_ironwood {blake sinsemilla pedersen scope receipts result v r p}
    (h : finishConcreteRecovery blake sinsemilla pedersen scope receipts = .ok result)
    (selected : IronwoodRecovery.selected scope.commitments.projection = some v)
    (response : IronwoodRecovery.responses receipts = [r])
    (truth : ∀ t ∈ r.ironwoodRecovery, Zcash.Pools.Orchard.Recovery.NonHashTruthful p t.calls) :
    IronwoodConcreteRows p v.bytes v.ironwood.actions r.ironwoodRecovery := by
  have pre := (finishConcreteRecovery_checked h).1
  cases first : saplingConcreteCheck scope receipts with
  | error e => simp [checkConcreteRecovery, first, Except.bind] at pre
  | ok u =>
    cases u
    have rows : ironwoodRows v.bytes v.ironwood.actions r.ironwoodRecovery = .ok () := by
      simpa [checkConcreteRecovery, first, ironwoodConcreteCheck, selected, response, Except.bind] using pre
    exact ironwoodRows_sound truth rows


end Zcash.Validation.Historical.MixedBlockValidation
