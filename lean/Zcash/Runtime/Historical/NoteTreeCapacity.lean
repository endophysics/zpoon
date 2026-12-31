module

public import Zcash.Runtime.Historical.NoteTreeWireProofs
public import Zcash.Runtime.Historical.SaplingTree
public import Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.SaplingTree
import all Zcash.Runtime.Historical.NoteTreeWire
import all Init.System.IO
import all Init.System.ST
import all Lean.Data.Json.Basic
import Std.Data.TreeMap.Raw.Lemmas

public section

namespace Zcash.Runtime.Historical.NoteTree

open Lean Zcash.Validation.Historical

/-- The native input guard counts the LF. The Lean reader is configured for
`maxFrameBytes - 1` body bytes and separately consumes the terminating LF. -/
structure CanonicalSingletonFits (query : Wire.Query) : Prop where
  request : (Wire.requestLine [query]).utf8ByteSize ≤ maxFrameBytes
  reply (result : Wire.Result) : (Wire.replyBody [(query, result)]).utf8ByteSize ≤ maxFrameBytes - 1

/-- The native provider accepts up to sixteen independent calls. The reply
receives exactly one result per input occurrence, in the same order. The
worker uses singleton calls because each next compression can depend on the
preceding compression. -/
theorem batch_frame_capacity (queries : List Wire.Query) (results : List Wire.Result)
    (nonempty : queries ≠ []) (count : queries.length ≤ Wire.maxBatch)
    (aligned : queries.length = results.length) :
    (Wire.requestLine queries).utf8ByteSize ≤ maxFrameBytes ∧
      (Wire.replyBody (queries.zip results)).utf8ByteSize ≤ maxFrameBytes - 1 := by
  have length : (queries.zip results).length = queries.length := by simp [← aligned]
  have rows : queries.zip results ≠ [] := by
    have pos := List.length_pos_iff.mpr nonempty
    exact List.length_pos_iff.mp (length ▸ pos)
  have request := Wire.request_batch_width queries nonempty count
  have reply := Wire.reply_batch_width (queries.zip results) rows (length ▸ count)
  have lf : "\n".utf8ByteSize = 1 := by decide
  rw [Wire.replyLine, String.utf8ByteSize_append, lf] at reply
  have cap : maxFrameBytes = 16384 := rfl
  omega

theorem canonical_singleton_fits (query : Wire.Query) : CanonicalSingletonFits query where
  request := (batch_frame_capacity [query] [none] (by simp) (by change 1 ≤ 16; decide) rfl).1
  reply result := (batch_frame_capacity [query] [result] (by simp) (by change 1 ≤ 16; decide) rfl).2

theorem action_request_wire {context round call request}
    (checked : NoteTreeStaged.checkRequest context round call = .ok request) :
    ∃ query, requestWire request = .ok query ∧ query.job.val = request.context.job := by
  unfold NoteTreeStaged.checkRequest at checked
  split at checked
  · rename_i h
    cases checked
    obtain ⟨job, rd, pos⟩ := h
    change call.role.position < 4294967296 at pos
    simp [requestWire, job, rd, pos, jobBound, wordBound, Wire.jobBound, Wire.wordBound]
  · cases checked

theorem sapling_request_wire {context round call request}
    (checked : SaplingTreeStaged.checkRequest context round call = .ok request) :
    ∃ query, SaplingTree.requestWire request = .ok query ∧ query.job.val = request.context.job := by
  unfold SaplingTreeStaged.checkRequest at checked
  split at checked
  · rename_i h
    cases checked
    obtain ⟨job, rd, pos⟩ := h
    change call.role.position < 4294967296 at pos
    simp [SaplingTree.requestWire, job, rd, pos, Wire.jobBound, Wire.wordBound]
  · cases checked

theorem action_frame_capacity {context round call request}
    (checked : NoteTreeStaged.checkRequest context round call = .ok request) :
    ∃ query, requestWire request = .ok query ∧ CanonicalSingletonFits query := by
  obtain ⟨query, eq, _⟩ := action_request_wire checked
  exact ⟨query, eq, canonical_singleton_fits query⟩

theorem sapling_frame_capacity {context round call request}
    (checked : SaplingTreeStaged.checkRequest context round call = .ok request) :
    ∃ query, SaplingTree.requestWire request = .ok query ∧ CanonicalSingletonFits query := by
  obtain ⟨query, eq, _⟩ := sapling_request_wire checked
  exact ⟨query, eq, canonical_singleton_fits query⟩

/-- Every payload byte of the canonical result is below the actual reader
ceiling as it is appended. At exactly the final body size the LF takes the
finish branch, not the oversize branch. -/
theorem singleton_reader_capacity (query : Wire.Query) (result : Wire.Result) :
    (∀ used byte, used < (Wire.replyBody [(query, result)]).utf8ByteSize → byte ≠ 10 →
      Frames.classifyByte (maxFrameBytes - 1) used byte = .extend) ∧
    Frames.classifyByte (maxFrameBytes - 1) (Wire.replyBody [(query, result)]).utf8ByteSize 10 = .finish := by
  exact ⟨fun _ _ lt => Frames.classifyByte_payload (Nat.lt_of_lt_of_le lt (canonical_singleton_fits query |>.reply result)),
    Frames.classifyByte_lf _ _⟩

/-- Turn of the actual backend, with the owner and canonical delivery as
operational premises. Neither premise asserts fit or a successful decoder;
the request guard and the exact echo/result are discharged here. -/
theorem exchange_core_complete [Monad m] [LawfulMonad m] (query : Wire.Query) (result : Wire.Result)
    (active : m (Option Nat)) (transport : String → m (Except NoteTreeStaged.Error String))
    (owned : active = pure (some query.job.val))
    (delivered : transport (Wire.requestLine [query]) = pure (.ok (Wire.replyBody [(query, result)]))) :
    exchangeCore active transport query = pure (.ok #[Wire.replyRow query (Wire.resultJson result)]) := by
  have request := (canonical_singleton_fits query).request
  rw [Wire.singleton_request] at request delivered
  simp only [String.utf8ByteSize_append] at request
  rw [exchangeCore, owned]
  simp [Nat.not_lt_of_ge request, delivered, Except.bind, Wire.replyRow]

/-- Each actual byte of the supplied UTF-8 body takes the append branch;
the sole LF takes the finish branch and the UTF-8 conversion reads the same
body. This does not claim that a child produces or terminates the frame. -/
theorem singleton_reader_complete (query : Wire.Query) (result : Wire.Result) :
    let body := Wire.replyBody [(query, result)]
    (∀ i (inBody : i < body.utf8ByteSize),
      Frames.classifyByte (maxFrameBytes - 1) i body.toUTF8[i] = .extend) ∧
    Frames.classifyByte (maxFrameBytes - 1) body.utf8ByteSize 10 = .finish ∧
    String.fromUTF8? body.toUTF8 = some body := by
  let body := Wire.replyBody [(query, result)]
  change (∀ i (inBody : i < body.utf8ByteSize),
      Frames.classifyByte (maxFrameBytes - 1) i body.toUTF8[i] = .extend) ∧
    Frames.classifyByte (maxFrameBytes - 1) body.utf8ByteSize 10 = .finish ∧
    String.fromUTF8? body.toUTF8 = some body
  obtain ⟨step, finish⟩ := singleton_reader_capacity query result
  refine ⟨?_, finish, ?_⟩
  · intro i inBody
    apply step _ _ inBody
    have byte : body.toUTF8[i] ∈ body.toUTF8.data.toList :=
      Array.getElem_mem_toList (xs := body.toUTF8.data) inBody
    intro lf
    rw [lf] at byte
    exact Wire.reply_no_lf [(query, result)] byte
  · simp [String.fromUTF8?, body.isValidUTF8]

abbrev TreeWorld := ST.Internal.Void IO.RealWorld

private theorem io_bind_run (act : IO α) (next : α → IO β) (start : TreeWorld) :
    (act >>= next) start = EST.bind act next start := rfl

private theorem io_pure_run (value : α) (start : TreeWorld) :
    (pure value : IO α) start = .ok value start := rfl

/-- Exact active owner at the reached world of the backend's owner read. -/
def Backend.OwnerAt (backend : Backend) (job : Nat) (start after : TreeWorld) : Prop :=
  (backend.activeJob.get : IO (Option Nat)) start = .ok (some job) after

/-- Physical delivery by the selected process/session at the reached
transport world. No equation about the later dispatcher or decoder. -/
def Backend.DeliveredAt (backend : Backend) (query : Wire.Query) (result : Wire.Result)
    (start after : TreeWorld) : Prop :=
  transact backend (Wire.requestLine [query]) start = .ok (.ok (Wire.replyBody [(query, result)])) after

def TraceAt (trace : Option (IO.Ref (Array Json))) (query : Wire.Query) (result : Wire.Result)
    (start after : TreeWorld) : Prop :=
  recordTrace trace #[Wire.replyRow query (Wire.resultJson result)] start = .ok () after

theorem TraceAt.unrecorded (query : Wire.Query) (result : Wire.Result) (start : TreeWorld) :
    TraceAt none query result start start := by
  simp [TraceAt, recordTrace, io_pure_run]

/-- At the exact live worlds of the actual backend, the request guard,
canonical shape and same-row association don't need a provider premise.
In particular, no error branch retires the successful delivery. -/
theorem Backend.exchangeJson_complete {backend : Backend} {query : Wire.Query} {result : Wire.Result}
    {start afterOwner afterReply : TreeWorld}
    (owned : backend.OwnerAt query.job.val start afterOwner)
    (delivered : backend.DeliveredAt query result afterOwner afterReply) :
    backend.exchangeJson query start =
      .ok (.ok #[Wire.replyRow query (Wire.resultJson result)]) afterReply := by
  unfold Backend.OwnerAt at owned
  unfold Backend.DeliveredAt at delivered
  have fit := (canonical_singleton_fits query).request
  rw [Wire.singleton_request] at fit delivered
  simp only [String.utf8ByteSize_append] at fit
  simp [Backend.exchangeJson, exchangeCore, io_bind_run, io_pure_run, EST.bind, owned, delivered,
    Nat.not_lt_of_ge fit, Except.bind, Wire.replyRow]

theorem replyValue_canonical (query : Wire.Query) (value : Json) :
    replyValue #[Wire.replyRow query value] = .ok value := by
  have found :
      (Std.TreeMap.Raw.ofList [("request", query.json), ("result", value)])["result"]? = some value :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem (k := "result") (by decide)
      (by simp [List.pairwise_cons] <;> decide) (by simp)
  simp [replyValue, Wire.replyRow, Wire.replyObject, Json.mkObj, Json.getObjVal?, found,
    Except.mapError, pure, Except.pure]

/-- The selected Action backend actually accepts the turned reply and traces
the same rows, given the channel's numeric result and reached IO effects. -/
theorem Backend.action_exchange_complete {backend : Backend} {trace : Option (IO.Ref (Array Json))}
    {request : NoteTreeStaged.Request} {query : Wire.Query} {result : Wire.Result}
    {node : Option Zcash.Pools.Orchard.NoteTree.Node} {start afterOwner afterReply finish : TreeWorld}
    (encoded : requestWire request = .ok query)
    (owned : backend.OwnerAt query.job.val start afterOwner)
    (delivered : backend.DeliveredAt query result afterOwner afterReply)
    (decoded : parseResult (Wire.resultJson result) = .ok node)
    (observed : TraceAt trace query result afterReply finish) :
    backend.exchange trace request start = .ok (.ok [⟨request, node⟩]) finish := by
  have turned := backend.exchangeJson_complete owned delivered
  unfold TraceAt at observed
  simp [Backend.exchange, encoded, io_bind_run, io_pure_run, EST.bind, turned,
    replyValue_canonical, Except.bind, decoded, observed]

/-- The Sapling reader uses the same owned frame and checks its own field
representation, then records precisely the turn's associated rows. -/
theorem Backend.sapling_exchange_complete {backend : Backend} {trace : Option (IO.Ref (Array Json))}
    {request : SaplingTreeStaged.Request} {query : Wire.Query} {result : Wire.Result}
    {node : Zcash.Pools.Sapling.NoteTree.Node} {start afterOwner afterReply finish : TreeWorld}
    (encoded : SaplingTree.requestWire request = .ok query)
    (owned : backend.OwnerAt query.job.val start afterOwner)
    (delivered : backend.DeliveredAt query result afterOwner afterReply)
    (decoded : SaplingTree.parseResult (Wire.resultJson result) = .ok node)
    (observed : TraceAt trace query result afterReply finish) :
    SaplingTree.exchange backend trace request start = .ok (.ok [⟨request, node⟩]) finish := by
  have turned := backend.exchangeJson_complete owned delivered
  unfold TraceAt at observed
  simp [SaplingTree.exchange, encoded, io_bind_run, io_pure_run, EST.bind, turned,
    replyValue_canonical, Except.mapError, Except.bind, decoded, observed]

end Zcash.Runtime.Historical.NoteTree
