module

import all Init.System.ST
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptBackendCapacity
public import Zcash.Runtime.Historical.ScriptBackendCapacity

public section

namespace Zcash.Runtime.Historical.ScriptBackend

open Lean Zcash.Primitives.Blake2b256 Zcash.Validation.Historical

/-- One successful invocation of the actual transport, after frame parsing and
ordered request-echo checking. No BLAKE digest interpretation is built in. -/
def BlakeFrameDelivered (backend : Backend) (frame : List Wire) (results : Array Json)
    (before after : ST.Internal.Void IO.RealWorld) : Prop :=
  exchange backend frame before = .ok results after

/-- Availability and truth at the native frame boundary. `active` tracks the
original identity and personalization and the bytes absorbed by that one
hash state; it is not a predicate on the outcome of an entire exchange.
An idle session can send ordinary requests or start a stream at offset zero.
Continued pieces use the same request and append bytes to its state. -/
structure BlakeProvider (backend : Backend) where
  idle : ST.Internal.Void IO.RealWorld → Prop
  active : ST.Internal.Void IO.RealWorld → Batch.Request → ByteArray → Prop
  ordinary : ∀ (requests : List Batch.Request) {w}, idle w →
    (∀ r ∈ requests, BlakeFits r ∧ r.input.size ≤ Batch.maxInputBytes) →
    FrameFits (requests.map fun r => blakeWire r r.input) →
    ∃ (results : List Json) (t : ST.Internal.Void IO.RealWorld),
      BlakeFrameDelivered backend (requests.map fun r => blakeWire r r.input) results.toArray w t ∧
      results.mapM (decodeResult 32) = .ok
        (requests.map fun r => (hash r.personalization r.input).val) ∧ idle t
  piece : ∀ (r : Batch.Request) (offset : Nat) (absorbed bytes : ByteArray) (last : Bool) {w},
    BlakeFits r → absorbed.size = offset → 0 < bytes.size → bytes.size ≤ streamChunkBytes →
    offset + bytes.size < 2 ^ 64 →
    FrameFits [blakeWire r bytes (some (offset, last))] →
    (if offset = 0 then idle w else active w r absorbed) →
    ∃ (rows : Array Json) (t : ST.Internal.Void IO.RealWorld),
      BlakeFrameDelivered backend [blakeWire r bytes (some (offset, last))] rows w t ∧
      if last then
        ∃ encoded, rows = #[encoded] ∧
          decodeResult 32 encoded = .ok (hash r.personalization (absorbed ++ bytes)).val ∧ idle t
      else rows = #[.null] ∧ active t r (absorbed ++ bytes)

private theorem bind_ok {α β} {action : IO α} {next : α → IO β}
    {w t u a b} (first : action w = .ok a t) (rest : next a t = .ok b u) :
    (action >>= next) w = .ok b u := by
  change EST.bind action next w = _
  simp [EST.bind, first, rest]

private theorem try_ok {α} {action : IO α} {recover : IO.Error → IO α}
    {w t a} (ran : action w = .ok a t) : (try action catch e => recover e) w = .ok a t := by
  change EST.tryCatch action recover w = _
  simp [EST.tryCatch, ran]

private theorem result_ok {backend : Backend} {value : Json} {bytes : ByteArray} {w}
    (decoded : decodeResult 32 value = .ok bytes) :
    resultBytes backend value 32 w = .ok bytes w := by
  unfold resultBytes
  rw [decoded]
  rfl

private theorem stream_complete {backend : Backend} (provider : BlakeProvider backend)
    (r : Batch.Request) (legal : BlakeFits r) (offset : Nat) (live : offset < r.input.size)
    (w : ST.Internal.Void IO.RealWorld)
    (ready : if offset = 0 then provider.idle w else provider.active w r (r.input.extract 0 offset)) :
    ∃ t, streamBlake backend r offset w = .ok ⟨r, (hash r.personalization r.input).val⟩ t ∧
      provider.idle t := by
  obtain ⟨nonempty, chunk, advance, _, frame⟩ := stream_piece_fits legal live
  have le : streamEnd r offset ≤ r.input.size := Nat.min_le_right ..
  have prefixSize : (r.input.extract 0 offset).size = offset := by
    rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_lt live), Nat.sub_zero]
  have prefixAppend : r.input.extract 0 offset ++ r.input.extract offset (streamEnd r offset) =
      r.input.extract 0 (streamEnd r offset) :=
    (ByteArray.extract_eq_extract_append_extract (k := streamEnd r offset) offset
      (Nat.zero_le _) (by omega)).symm
  obtain ⟨rows, mid, step, truthful⟩ := provider.piece r offset (r.input.extract 0 offset)
    (r.input.extract offset (streamEnd r offset)) (decide (streamEnd r offset = r.input.size))
    legal prefixSize nonempty chunk (by have bound := legal.1; omega) frame ready
  change exchange backend [streamWire r offset] w = .ok rows mid at step
  by_cases more : streamEnd r offset < r.input.size
  · have notLast : streamEnd r offset ≠ r.input.size := Nat.ne_of_lt more
    rw [decide_eq_false notLast] at truthful
    obtain ⟨rfl, active⟩ := truthful
    have pos : streamEnd r offset ≠ 0 := by omega
    obtain ⟨t, ran, idle⟩ := stream_complete provider r legal (streamEnd r offset) more mid (by
      simpa only [pos, ite_false, ← prefixAppend] using active)
    refine ⟨t, ?_, idle⟩
    rw [streamBlake]
    apply bind_ok step
    rw [dite_eq_left more]
    exact ran
  · have last : streamEnd r offset = r.input.size := by omega
    rw [decide_eq_true last] at truthful
    obtain ⟨encoded, rfl, digest, idle⟩ := truthful
    rw [prefixAppend, last, ByteArray.extract_zero_size] at digest
    refine ⟨mid, ?_, idle⟩
    rw [streamBlake]
    apply bind_ok step
    simp only [dite_eq_right more]
    apply bind_ok (result_ok (backend := backend) (value := encoded) digest)
    rfl
termination_by r.input.size - offset
decreasing_by omega

private theorem collect_complete {backend : Backend} (requests : List Batch.Request)
    (results : List Json) (acc : List Batch.Reply) (w : ST.Internal.Void IO.RealWorld)
    (truthful : results.mapM (decodeResult 32) = .ok
      (requests.map fun r => (hash r.personalization r.input).val)) :
    (forIn (requests.zip results) acc (fun (request, result) next => do
      let digest ← resultBytes backend result 32
      pure (.yield (⟨request, digest⟩ :: next))) : IO (List Batch.Reply)) w =
        .ok ((ConcreteBlake.exchange requests).reverse ++ acc) w := by
  induction requests generalizing results acc with
  | nil =>
    simp only [List.zip_nil_left, List.forIn_nil, ConcreteBlake.exchange, List.map_nil,
      List.reverse_nil, List.nil_append]
    rfl
  | cons r rs ih =>
    cases results with
    | nil =>
      change (Except.ok [] : Except String (List ByteArray)) = Except.ok (_ :: _) at truthful
      simp at truthful
    | cons json rows =>
      simp only [List.mapM_cons, List.map_cons] at truthful
      cases decoded : decodeResult 32 json with
      | error e => simp [decoded, bind, Except.bind] at truthful
      | ok digest =>
        cases rest : rows.mapM (decodeResult 32) with
        | error e => simp [decoded, rest, bind, Except.bind] at truthful
        | ok digests =>
          simp [decoded, rest, bind, Except.bind, pure, Except.pure] at truthful
          obtain ⟨rfl, rfl⟩ := truthful
          simp only [List.zip_cons_cons, List.forIn_cons, ConcreteBlake.exchange, List.map_cons,
            List.reverse_cons, List.append_assoc, List.singleton_append]
          have step :
              (do
                let digest ← resultBytes backend json 32
                pure (ForInStep.yield (⟨r, digest⟩ :: acc)) : IO (ForInStep (List Batch.Reply))) w =
              .ok (.yield (⟨r, (hash r.personalization r.input).val⟩ :: acc)) w :=
            bind_ok (result_ok decoded) rfl
          exact bind_ok step (ih rows _ rest)

private theorem batches_complete {backend : Backend} (provider : BlakeProvider backend)
    (requests : List Batch.Request) (legal : ∀ r ∈ requests, BlakeFits r)
    (acc : List Batch.Reply) (w : ST.Internal.Void IO.RealWorld) (ready : provider.idle w) :
    ∃ t, blakeBatches backend acc requests w = .ok (acc.reverse ++ ConcreteBlake.exchange requests) t ∧
      provider.idle t := by
  cases eq : requests with
  | nil =>
    refine ⟨w, ?_, ready⟩
    simp only [blakeBatches, ConcreteBlake.exchange, List.map_nil, List.append_nil]
    rfl
  | cons r rs =>
    have legalCons : ∀ q ∈ r :: rs, BlakeFits q := eq ▸ legal
    by_cases large : r.input.size > Batch.maxInputBytes
    · obtain ⟨mid, streamed, idle⟩ := stream_complete provider r (legalCons r (by simp)) 0
        (Nat.lt_of_le_of_lt (Nat.zero_le _) large) w (by simpa using ready)
      obtain ⟨t, ran, done⟩ := batches_complete provider rs (fun q mem => legalCons q (by simp [mem]))
        (⟨r, (hash r.personalization r.input).val⟩ :: acc) mid idle
      refine ⟨t, ?_, done⟩
      rw [blakeBatches, ite_eq_left large]
      apply bind_ok streamed
      simpa only [ConcreteBlake.exchange, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ran
    · let cut := takeBatch blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs
      let batch := r :: cut.1
      obtain ⟨ordered, frame⟩ := blake_batch_fits (Nat.le_of_not_gt large) legalCons
      change batch ++ cut.2 = r :: rs at ordered
      change FrameFits (batch.map fun q => blakeWire q q.input) at frame
      have budget : (cut.1.map blakeCost).sum ≤ maxFrame - 3 - blakeCost r :=
        (takeBatch_spec blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs).2.2
      have fits : ∀ q ∈ batch, BlakeFits q ∧ q.input.size ≤ Batch.maxInputBytes := by
        intro q mem
        refine ⟨legalCons q (ordered ▸ List.mem_append_left cut.2 mem), ?_⟩
        rcases List.mem_cons.mp mem with rfl | inFront
        · exact Nat.le_of_not_gt large
        · have cost := mem_le_sum (List.mem_map_of_mem (f := blakeCost) inFront)
          exact small_of_charge (by omega)
      obtain ⟨rows, mid, delivered, decoded, idle⟩ := provider.ordinary batch ready fits frame
      have tailLegal : ∀ q ∈ cut.2, BlakeFits q := fun q mem =>
        legalCons q (ordered ▸ List.mem_append_right batch mem)
      obtain ⟨t, ran, done⟩ := batches_complete provider cut.2 tailLegal
        ((ConcreteBlake.exchange batch).reverse ++ acc) mid idle
      refine ⟨t, ?_, done⟩
      rw [blakeBatches, ite_eq_right large]
      apply bind_ok delivered
      rw [List.toList_toArray]
      apply bind_ok (collect_complete batch rows acc mid decoded)
      simpa only [ConcreteBlake.exchange, List.reverse_append, List.reverse_reverse, List.append_assoc,
        ← List.map_append, ordered] using ran
termination_by requests.length
decreasing_by
  all_goals
    simp only [eq, List.length_cons]
    first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (takeBatch_remaining ..)

/-- The guarded native entry point completes with exactly the original
requests in order and their personalized digests. Only per-frame availability
and truth are assumed, not that any whole batch or stream has already run. -/
theorem blake_complete {backend : Backend} (provider : BlakeProvider backend)
    {requests : List Batch.Request} (fits : ∀ r ∈ requests, BlakeFits r)
    {w : ST.Internal.Void IO.RealWorld} (ready : provider.idle w) :
    ∃ t, backend.blake requests w = .ok (ConcreteBlake.exchange requests) t ∧ provider.idle t := by
  have guarded : requests.any (fun r => !decide (BlakeFits r)) = false := by
    simpa [List.any_eq_false] using fits
  obtain ⟨t, ran, idle⟩ := batches_complete provider requests fits [] w ready
  refine ⟨t, ?_, idle⟩
  unfold Backend.blake
  apply try_ok
  simpa [guarded, pure, EST.bind, EST.pure] using ran

end Zcash.Runtime.Historical.ScriptBackend
