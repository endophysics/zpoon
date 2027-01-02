module

public import Zcash.Runtime.Historical.WorkerPublication
public import Zcash.Runtime.Historical.WorkerReplayProofs
public import Zcash.Runtime.Historical.SelectionProbe
public import Zcash.Chain.Historical.RegistryProofs
public import Zcash.Runtime.ReportRefinementMeasured
public import Zcash.Runtime.Historical.WorkerDocumentProofs
import all Zcash.Runtime.Historical.WorkerPublication
import all Zcash.Runtime.Historical.SelectionProbe
import all Zcash.Runtime.Historical.WorkerDocumentProofs
import all Zcash.Runtime.ReportDocumentProofs
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPublication

open WorkerReplay WorkerDocument Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection

private theorem io_bind_apply (act : IO α) (next : α → IO β) (s : WorkerReplay.World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem io_pure_apply (a : α) (s : WorkerReplay.World) :
    (pure a : IO α) s = .ok a s := rfl

/-- Charge the row's concrete fragment extent and the comma (when present)
at the acknowledged prefix. A successful spool append is a conclusion,
not a storage-provision premise. -/
theorem persistPublication_from_storage {spool failed body s u bytes}
    (healthy : (failed.get : IO Bool) s = .ok false u)
    (storage : MandatoryAppendAvailable spool body u bytes) :
    ∃ t, persistPublication spool failed body s = .ok true t := by
  obtain ⟨t,appended⟩ := mandatory_record_available storage
  refine ⟨t,?_⟩
  simp only [persistPublication, io_bind_apply, EST.bind, healthy, Bool.false_eq_true, ↓reduceIte,
    appended, io_pure_apply]

/-- The spool wrapper cannot fabricate or replace a positive checker result.
This only projects the *one actual nested invocation*; it does not rerun an
unwrapped replay in a different IO world. -/
theorem persistAttempt_readback {context spool failed check c input} {ok : Checked c input}
    (ran : Returned (persistAttempt context spool failed check c input) (.ok ok)) :
    Returned (check c input) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold persistAttempt at ran
  obtain ⟨answer,u,checked,tail⟩ := returned_bind ran
  obtain ⟨saved,_,_,done⟩ := returned_bind tail
  cases saved
  · simp only [Bool.false_eq_true, ↓reduceIte] at done
    obtain ⟨_,_,_,stop⟩ := returned_bind done
    cases stop
  · simp only [↓reduceIte, io_pure_apply] at done
    cases (EST.Out.ok.inj done).1
    exact ⟨s,u,checked⟩

/-- A mandatory payload stores the answer from this invocation before the
replay can enter another attempt. The premise is a *single* append/flush,
not a successful replay, collector or report. -/
theorem persistAttempt_at {context spool failed check c input s u v} {out : Except Failure (Checked c input)}
    (checked : check c input s = .ok out u)
    (recorded : persistPublication spool failed (attemptDocument context c input out) u = .ok true v) :
    persistAttempt context spool failed check c input s = .ok out v := by
  simp only [persistAttempt, io_bind_apply, EST.bind, checked, recorded, ↓reduceIte, io_pure_apply]

/-- A separator consumes one byte exactly when the acknowledged prefix is
nonempty. A charge never overwrites or cleans up an existing prefix. -/
def separatorBytes (priorBytes : Nat) : Nat := if priorBytes = 0 then 0 else 1

def charge (priorBytes bytes : Nat) : Nat := priorBytes + (separatorBytes priorBytes + bytes)

/-- Exactly one append at the actual acknowledged file cut. `space` limits
the accumulated prefix, not merely the temporary counter of this append. -/
structure RowPrimitives (spool : Attempts) (failed : IO.Ref Bool) (quota : Nat) (s : WorkerReplay.World)
    (priorBytes bytes : Nat) (cursor : WorkerReplay.World → Nat → Prop) : Prop where
  fits : charge priorBytes bytes ≤ quota
  host : ∃ t, (failed.get : IO Bool) s = .ok false t ∧
    MandatoryAppendPrimitives spool t priorBytes (separatorBytes priorBytes + bytes) cursor

theorem RowPrimitives.record {spool failed quota s priorBytes bytes cursor body}
    (space : RowPrimitives spool failed quota s priorBytes bytes cursor)
    (document : ∀ t, cursor t (separatorBytes priorBytes) →
      DocumentAppend body cursor t (separatorBytes priorBytes) bytes) :
    ∃ t, persistPublication spool failed body s = .ok true t := by
  obtain ⟨_, flag, physical⟩ := space.host
  exact persistPublication_from_storage flag (mandatoryAppendAvailable_of_primitives physical rfl document)

/-- Primitive operations at a single cut. The command's measured fold, not
the host contract, supplies its byte inequality. -/
def RowHost (spool : Attempts) (failed : IO.Ref Bool) (s : WorkerReplay.World)
    (priorBytes bytes : Nat) (cursor : WorkerReplay.World → Nat → Prop) : Prop :=
  ∃ t, (failed.get : IO Bool) s = .ok false t ∧
    MandatoryAppendPrimitives spool t priorBytes (separatorBytes priorBytes + bytes) cursor

/-- Ordered payload fragments, excluding the separators added by the spool.
In particular, growing scalar fields are measured in their actual row,
not at the original generation's width or at a fixed width per attempt. -/
structure CommandRows where
  attempts : List (List ByteArray)
  decision : List ByteArray

def rowCharge (priorBytes : Nat) (row : List ByteArray) : Nat :=
  charge priorBytes (fragmentBytes row)

def CommandRows.quota (rows : CommandRows) (initial : Nat) : Nat :=
  rowCharge (rows.attempts.foldl rowCharge initial) rows.decision

def CommandRows.spoolFragments (priorBytes : Nat) : List (List ByteArray) → List ByteArray
  | [] => []
  | row :: rest =>
    (if priorBytes = 0 then [] else [",".toUTF8]) ++ row ++ spoolFragments (rowCharge priorBytes row) rest

/-- Callback fragments of a fresh command spool, in file order. The
read-back may be paged differently but must contain these same bytes. -/
def CommandRows.fragments (rows : CommandRows) : List ByteArray :=
  CommandRows.spoolFragments 0 (rows.attempts ++ [rows.decision])

private theorem fragmentBytes_append (left right : List ByteArray) :
    fragmentBytes (left ++ right) = fragmentBytes left + fragmentBytes right := by
  induction left with
  | nil => simp [fragmentBytes]
  | cons h t ih => simp only [List.cons_append,fragmentBytes,ih,Nat.add_assoc]

private theorem spoolFragments_extent (rows : List (List ByteArray)) (initial : Nat) :
    initial + fragmentBytes (CommandRows.spoolFragments initial rows) = rows.foldl rowCharge initial := by
  induction rows generalizing initial with
  | nil => simp [CommandRows.spoolFragments,fragmentBytes]
  | cons row rest ih =>
    rw [List.foldl_cons, ← ih]
    have comma : fragmentBytes (if initial = 0 then [] else [",".toUTF8]) = separatorBytes initial := by
      by_cases h : initial = 0
      · simp [h, fragmentBytes, separatorBytes]
      · simpa only [h, ite_false, separatorBytes] using
          (show fragmentBytes [",".toUTF8] = 1 by decide)
    simp only [CommandRows.spoolFragments,fragmentBytes_append,comma,rowCharge,charge,Nat.add_assoc]

theorem CommandRows.fragments_extent (rows : CommandRows) : fragmentBytes rows.fragments = rows.quota 0 := by
  simpa only [CommandRows.fragments,CommandRows.quota,Nat.zero_add,List.foldl_append,List.foldl_cons,List.foldl_nil]
    using spoolFragments_extent (rows.attempts ++ [rows.decision]) 0

/-- A growing serialized field is charged byte-for-byte, also when a
generation or issued height crosses a decimal boundary. -/
theorem rowCharge_growth {priorBytes before after delta}
    (grew : fragmentBytes after = fragmentBytes before + delta) :
    rowCharge priorBytes after = rowCharge priorBytes before + delta := by
  simp only [rowCharge,charge,grew,Nat.add_assoc]

private theorem foldRowCharge_add (fs : List (List ByteArray)) (n delta : Nat) (positive : 0 < n) :
    fs.foldl rowCharge (n + delta) = fs.foldl rowCharge n + delta := by
  induction fs generalizing n with
  | nil => rfl
  | cons row rest ih =>
    have shift : rowCharge (n + delta) row = rowCharge n row + delta := by
      have n₀ : n ≠ 0 := by omega
      have sum₀ : n + delta ≠ 0 := by omega
      simp only [rowCharge,charge,separatorBytes,n₀,sum₀,ite_false]
      omega
    simpa only [List.foldl_cons, shift] using
      ih (rowCharge n row) (positive.trans_le (Nat.le_add_right _ _))

/-- When one measured attempt widens, its extra bytes survive all following
spool cuts, including the final decision. The old attempt must be nonempty
so both executions charge the same separators for the suffix. -/
theorem CommandRows.quota_attempt_growth {before after : List (List ByteArray)} {small big decision : List ByteArray}
    {initial delta : Nat} (grew : fragmentBytes big = fragmentBytes small + delta)
    (nonempty : 0 < fragmentBytes small) :
    (CommandRows.mk (before ++ big :: after) decision).quota initial =
      (CommandRows.mk (before ++ small :: after) decision).quota initial + delta := by
  let atRow := before.foldl rowCharge initial
  have positive : 0 < rowCharge atRow small := by unfold rowCharge charge; omega
  simp only [CommandRows.quota,List.foldl_append,List.foldl_cons]
  rw [rowCharge_growth grew]
  simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using
    foldRowCharge_add (after ++ [decision]) (rowCharge atRow small) delta positive

private theorem foldRowCharge_le (fs : List (List ByteArray)) (n : Nat) : n ≤ fs.foldl rowCharge n := by
  induction fs generalizing n with
  | nil => exact Nat.le_refl _
  | cons h t ih => exact (Nat.le_add_right n _).trans (ih (rowCharge n h))

theorem CommandRows.initial_le (rows : CommandRows) (initial : Nat) : initial ≤ rows.quota initial :=
  (foldRowCharge_le _ _).trans (Nat.le_add_right _ _)

/-- A command starts at one incumbent, one retained rewind, one issuance
counter and one acknowledged byte cut in one IO world. -/
structure ReplayOrigin where
  before : Controller
  keys : List Handle
  blocks : List Candidate
  job : Nat
  bytes : Nat
  world : WorkerReplay.World

def ReplayOrigin.selected (book : Book) (tip : Tip) (job bytes : Nat) (s : WorkerReplay.World) : ReplayOrigin :=
  ⟨book.current,handles book tip,replacement book tip,job,bytes,s⟩

def ReplayOrigin.limit (origin : ReplayOrigin) : Nat := origin.before.generation + origin.blocks.length

/-- The private cursor has not performed the empty replay's retirement. -/
def ReplayOrigin.terminal (origin : ReplayOrigin) (path : Path) : Controller := ⟨path,origin.limit⟩

/-- The only ways to reach a cut are to rewind the original incumbent or
to run, record and install the next occurrence at the preceding cut.
Consumed rows are the ordered prefix of the command's measured payloads. -/
inductive AttemptPrefix (origin : ReplayOrigin) (attempts : List (List ByteArray)) (checker : Checker IO)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) :
    List (List ByteArray) → ReplayState where
  | start {base} : rewind origin.before.generation origin.before.active origin.keys = .ok base →
      AttemptPrefix origin attempts checker context spool failed attempts ⟨base,origin.before.generation⟩
        origin.blocks origin.job origin.bytes origin.world
  | next {c x tail job bytes s reached t pending} {ok : Checked c x}
      (previous : AttemptPrefix origin attempts checker context spool failed (row :: pending)
        c (x :: tail) job bytes s)
      (ran : checker c x s = .ok (.ok ok) reached)
      (payload : (AttemptTrace.canonical context c x (.ok ok)).fragments = row)
      (saved : persistPublication spool failed (attemptDocument context c x (.ok ok)) reached = .ok true t) :
      AttemptPrefix origin attempts checker context spool failed pending (install ok) tail (job + 1)
        (rowCharge bytes row) t

theorem AttemptPrefix.remaining {origin attempts checker context spool failed pending c rest job bytes s}
    (cut : AttemptPrefix origin attempts checker context spool failed pending c rest job bytes s)
    (measured : attempts.length = origin.blocks.length) : pending.length = rest.length := by
  induction cut with
  | start => exact measured
  | next _ _ _ _ ih => simp only [List.length_cons] at ih; omega

theorem AttemptPrefix.position {origin attempts checker context spool failed pending c rest job bytes s}
    (cut : AttemptPrefix origin attempts checker context spool failed pending c rest job bytes s) :
    c.generation + rest.length = origin.limit ∧ job + rest.length = origin.job + origin.blocks.length := by
  induction cut with
  | start => exact ⟨rfl,rfl⟩
  | next _ _ _ _ ih =>
    change _ + 1 + _ = _ ∧ _ + 1 + _ = _
    simp only [List.length_cons] at ih
    exact ⟨by omega,by omega⟩

theorem AttemptPrefix.fold {origin attempts checker context spool failed pending c rest job bytes s}
    (cut : AttemptPrefix origin attempts checker context spool failed pending c rest job bytes s) :
    pending.foldl rowCharge bytes = attempts.foldl rowCharge origin.bytes := by
  induction cut with
  | start => rfl
  | next _ _ _ _ ih => exact ih

theorem AttemptPrefix.attempt_charge_le {origin} {rows : CommandRows} {checker context spool failed row pending c rest job bytes s}
    (cut : AttemptPrefix origin rows.attempts checker context spool failed (row :: pending) c rest job bytes s) :
    rowCharge bytes row ≤ rows.attempts.foldl rowCharge origin.bytes := by
  rw [← cut.fold, List.foldl_cons]
  exact foldRowCharge_le _ _

/-- A one-byte shortage at the mandatory decision need not prevent checking
the preceding blocks: a nonempty decision leaves all measured attempts
within that smaller allowance. -/
theorem AttemptPrefix.attempt_fits_short {origin} {rows : CommandRows} {checker context spool failed row pending c rest job bytes s}
    (cut : AttemptPrefix origin rows.attempts checker context spool failed (row :: pending) c rest job bytes s)
    (positive : 0 < fragmentBytes rows.decision) :
    rowCharge bytes row ≤ rows.quota origin.bytes - 1 := by
  have fits := cut.attempt_charge_le (rows := rows)
  unfold CommandRows.quota rowCharge charge
  unfold rowCharge charge at fits
  omega

theorem AttemptPrefix.terminal_charge {origin} {rows : CommandRows} {checker context spool failed c job bytes s}
    (cut : AttemptPrefix origin rows.attempts checker context spool failed [] c [] job bytes s) :
    rowCharge bytes rows.decision = rows.quota origin.bytes := by
  have prior := cut.fold
  exact congrArg (fun n => rowCharge n rows.decision) prior

/-- A nonempty command extent fits at equality and fails at its last cut
with a quota one byte smaller. This includes an empty replay with a
nonempty mandatory decision. -/
theorem AttemptPrefix.exact_and_short {origin} {rows : CommandRows} {checker context spool failed c job bytes s}
    (cut : AttemptPrefix origin rows.attempts checker context spool failed [] c [] job bytes s)
    (positive : 0 < fragmentBytes rows.decision) :
    rowCharge bytes rows.decision ≤ rows.quota origin.bytes ∧
    ¬ rowCharge bytes rows.decision ≤ rows.quota origin.bytes - 1 := by
  have last := cut.terminal_charge (rows := rows)
  have nonzero : 0 < rowCharge bytes rows.decision := by unfold rowCharge charge; omega
  omega

def AttemptReady (ready : ReplayState) (bound : Nat) (origin : ReplayOrigin) (rows : CommandRows)
    (checker : Checker IO) (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) : ReplayState :=
  fun c rest job bytes s =>
    Live ready bound (rows.quota origin.bytes) c rest job bytes s ∧
    ∃ pending, AttemptPrefix origin rows.attempts checker context spool failed pending c rest job bytes s

/-- Supply only the storage operations and exact field producers for a
checked answer from the reached cut. The provided row is the next one in
the finite measurement for this command. -/
def AttemptStorage (ready : ReplayState) (checked : Candidate → ReplayState)
    (origin : ReplayOrigin) (rows : CommandRows) (checker : Checker IO)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) : Prop :=
  ∀ c input tail s job bytes row pending (ok : Checked c input) (reached : WorkerReplay.World),
    AttemptPrefix origin rows.attempts checker context spool failed (row :: pending) c (input :: tail) job bytes s →
    ready c (input :: tail) job bytes s → checker c input s = .ok (.ok ok) reached →
    checked input c tail (job + 1) bytes reached →
    let trace := AttemptTrace.canonical context c input (.ok ok)
    ∃ cursor, trace.fragments = row ∧ RowHost spool failed reached bytes (attemptDocumentBytes trace) cursor ∧
      ∀ t, persistPublication spool failed (attemptDocument context c input (.ok ok)) reached = .ok true t →
        ready (install ok) tail (job + 1) (rowCharge bytes row) t

/-- Each entered edge charges its actual ordered callbacks once. The raw
checker cannot issue the next edge from its unchecked storage phase. -/
theorem CheckedDelivery.persisted {ready checked bound origin rows source observed checker context spool failed}
    (step : CheckedDelivery (Live ready bound (rows.quota origin.bytes))
      (fun input => Live (checked input) bound (rows.quota origin.bytes)) source observed origin.limit checker)
    (storage : AttemptStorage ready checked origin rows checker context spool failed)
    (measured : rows.attempts.length = origin.blocks.length) :
    EdgeDelivery (AttemptReady ready bound origin rows checker context spool failed) source observed origin.limit
      (persistAttempt context spool failed checker) := by
  intro c input tail after s job bytes reached initial _
  obtain ⟨live,pending,prior⟩ := initial
  cases pending with
  | nil => have := prior.remaining measured; simp at this
  | cons row pending =>
    have room : c.generation < origin.limit := by
      have position := prior.position.1
      simp only [List.length_cons] at position
      omega
    obtain ⟨ok,t,ran,checked,after,seen⟩ := step c input tail after s job bytes reached live room
    obtain ⟨cursor,payload,host,ack⟩ := storage c input tail s job bytes row pending ok t prior live.1 ran checked.1
    let trace := AttemptTrace.canonical context c input (.ok ok)
    have fits : rowCharge bytes row ≤ rows.quota origin.bytes :=
      (prior.attempt_charge_le (rows := rows)).trans (Nat.le_add_right _ _)
    have space : RowPrimitives spool failed (rows.quota origin.bytes) t bytes (attemptDocumentBytes trace) cursor :=
      ⟨by simpa only [attemptDocumentBytes,payload,rowCharge] using fits,host⟩
    obtain ⟨v,saved⟩ := space.record (fun w _ => attemptDocument_append (trace := trace) w)
    exact ⟨ok,v,_,persistAttempt_at ran saved,⟨⟨ack v saved,checked.2.1,fits⟩,
      pending,.next prior ran payload saved⟩,after,seen⟩

private theorem charge_le_fold (rows : List Nat) (initial : Nat) : initial ≤ rows.foldl charge initial := by
  induction rows generalizing initial with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    exact (Nat.le_add_right initial _).trans (ih (charge initial row))

/-- The spool can be provisioned for exactly the entered rows plus the
separate decision: every cut admits its next row, with the comma included
only at nonempty cuts. No further nonempty row fits at the end. -/
theorem exact_quota (initial : Nat) (attempts : List Nat) (decision : Nat) :
    let rows := attempts ++ [decision]
    let quota := rows.foldl charge initial
    (∀ before next after, rows = before ++ next :: after →
      charge (before.foldl charge initial) next ≤ quota) ∧
      (∀ more, 0 < more → ¬ charge quota more ≤ quota) := by
  dsimp only
  constructor
  · intro before next after cut
    rw [cut, List.foldl_append, List.foldl_cons]
    exact charge_le_fold after _
  · intro more positive
    unfold charge at *
    omega

/-- Two attempt rows plus a final decision, without a leading comma or any
room to append a fourth row. -/
theorem two_attempts_exact_quota (first second decision : Nat) (nonempty : 0 < first) :
    let quota := ([first, second] ++ [decision]).foldl charge 0
    quota = first + second + decision + 2 ∧
      charge (charge (charge 0 first) second) decision ≤ quota ∧
      ¬ charge quota 1 ≤ quota := by
  have twoNonzero : first + (1 + second) ≠ 0 := by omega
  have firstNonzero := Nat.ne_of_gt nonempty
  have noMore := (exact_quota 0 [first, second] decision).2 1 (by decide)
  refine ⟨?_, Nat.le_refl _, noMore⟩
  simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, charge, separatorBytes,
    Nat.zero_add, ite_true, firstNonzero, twoNonzero, ite_false]
  omega

/-- The final mandatory record cannot replace the book chosen by the replay.
Conversely a false acknowledgment does not authorize installation. -/
theorem sealSelected_readback {spool failed} {choose : IO α} {evidence : α → Option Document} {chosen : α} {saved}
    (ran : Returned (sealSelected spool failed choose evidence) (chosen,saved)) :
    Returned choose chosen ∧
      match evidence chosen with
      | none => Returned failed.get (!saved)
      | some row => Returned (persistPublication spool failed row) saved := by
  obtain ⟨s,t,ran⟩ := ran
  unfold sealSelected at ran
  obtain ⟨result,u,entry,tail⟩ := returned_bind ran
  cases row : evidence result with
  | none =>
    simp only [row] at tail
    obtain ⟨bad,v,read,done⟩ := returned_bind tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj done).1
    exact ⟨⟨s,u,entry⟩,by simpa only [row, Bool.not_not] using show Returned failed.get bad from ⟨u,v,read⟩⟩
  | some doc =>
    simp only [row] at tail
    obtain ⟨ok,v,wrote,done⟩ := returned_bind tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EST.Out.ok.inj done).1
    exact ⟨⟨s,u,entry⟩,by simpa only [row] using show Returned (persistPublication spool failed doc) ok from ⟨u,v,wrote⟩⟩

theorem sealSelected_at {spool failed} {choose : IO α} {evidence : α → Option Document} {chosen : α} {row s u v}
    (selected : choose s = .ok chosen u) (document : evidence chosen = some row)
    (sealed : persistPublication spool failed row u = .ok true v) :
    sealSelected spool failed choose evidence s = .ok (chosen,true) v := by
  simp only [sealSelected, io_bind_apply, EST.bind, selected, document, sealed, io_pure_apply]

/-- Once the selected result has been stored, the report sees the very same
object. A later sink exception is not evidence that the store did not run. -/
theorem installAndReport_after_install {state : IO.Ref α} {chosen : α} {deliver : α → IO β} {s u}
    (stored : (state.set chosen : IO Unit) s = .ok () u) :
    installAndReport state chosen deliver s = deliver chosen u := by
  simp only [installAndReport, io_bind_apply, EST.bind, stored]

/-- The post-install report extent is derived from its fragmented document,
and the sink receives only reached bounded frames. The state commit is not
conditional on delivery of a chunk or of the terminal marker. -/
theorem installedReport_from_storage {state : IO.Ref α} {chosen : α} {s u plan fragments sink ready budget}
    (stored : (state.set chosen : IO Unit) s = .ok () u)
    (writer : ReportReplayAvailable plan u fragments sink ready)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments))) :
    ∃ t, installAndReport state chosen (fun _ => emit sink plan.outcome plan.inputFrameBytes plan.document) s =
      .ok (traceExtent plan fragments) t := by
  rw [installAndReport_after_install stored]
  exact selectedReport_emit_derived writer host covered

/-- A final spool refusal never installs any prefix of the private suffix.
The generation still retires all issued observations. -/
theorem rollback_keeps (before proposed : Controller) :
    (rollback before proposed).active = before.active ∧ before.generation < (rollback before proposed).generation ∧
      proposed.generation ≤ (rollback before proposed).generation :=
  ⟨rfl, (Nat.lt_succ_self _).trans_le (Nat.le_max_left ..), Nat.le_max_right ..⟩

private theorem findTip_of_unique {book : Book} {tip : Tip}
    (known : tip ∈ book.tips)
    (unique : ∀ t ∈ book.tips, t.rank = tip.rank → t = tip) : findTip book tip.rank = some tip := by
  unfold findTip
  generalize hs : book.tips = tips at known unique ⊢
  clear hs
  induction tips with
  | nil => cases known
  | cons head tail ih =>
    simp only [List.find?_cons]
    by_cases rank : head.rank = tip.rank
    · have eq := unique head (by simp) rank
      simp [eq]
    · rw [show (head.rank == tip.rank) = false from beq_eq_false_iff_ne.mpr rank]
      apply ih
      · rcases List.mem_cons.mp known with equal | rest
        · exact False.elim (rank (congrArg Tip.rank equal).symm)
        · exact rest
      · exact fun t mem eq => unique t (List.mem_cons_of_mem _ mem) eq

/-- The actual command default consumes one allowance per replay occurrence.
Only uniqueness at the nominated rank is needed to look up that ticket. -/
theorem publishAllowance_default {book tip}
    (unique : ∀ t ∈ book.tips, t.rank = tip.rank → t = tip)
    (selected : nominate book = .ok tip) :
    SelectionProbe.publishAllowance book (ticket book tip) none = (replacement book tip).length := by
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination selected).1
  have known := (eligible_iff.mp best.1).1
  have found := findTip_of_unique known unique
  simp [SelectionProbe.publishAllowance, ticket, found, replacement]

/-- The selected command frame reads the owner and budget of the current
session. Physical line reading and JSON parsing precede this typed frame. -/
structure PublishCommand (run : SelectionProbe.Session) (frame : Lean.Json)
    (key : Ticket) (budget : Option Nat) : Prop where
  saved : run.saved = some key
  operation : frame.getObjValAs? String "op" = .ok "workPublish"
  generation : frame.getObjValAs? Nat "generation" = .ok run.book.current.generation
  revision : frame.getObjValAs? Nat "revision" = .ok run.book.revision
  observation : (frame.getObjValAs? Bool "observe").isOk = true
  allowance : (frame.getObjValAs? Nat "budget").toOption = budget
  owner : frame.getObjValAs? (List Nat) "owner" = .ok [key.generation,key.revision]
  shape : ∃ fields, frame.getObj? = .ok fields ∧ fields.size = 5 + (if budget.isSome then 1 else 0)

def publishTransition (key : Ticket) (result : Result) : SelectionProbe.Transition :=
  ⟨some ⟨result.book, none⟩, result.status, some key.rank, result.progress,
    result.status == .published, result.failure⟩

/-- This is the actual worker parser/dispatcher branch, not a reconstruction
of a reported winning rank. It calls the supplied publisher once. -/
theorem operate_publish {run frame key budget decode checker publish}
    (command : PublishCommand run frame key budget) :
    SelectionProbe.operate decode checker publish run.book.current (some run) frame =
      (do let chosen ← publish (run.book.current.generation + SelectionProbe.publishAllowance run.book key budget) run.book key
          pure (publishTransition key chosen)) := by
  obtain ⟨fields,object,count⟩ := command.shape
  have allowance := command.allowance
  simp only [Except.toOption] at allowance
  simp [SelectionProbe.operate, SelectionProbe.perform, publishTransition, command.saved, command.operation, command.generation,
    command.revision, command.observation, allowance, command.owner, object, count, Except.toOption]

/-- Projection from the actual sealed command, through its parser arm, to
the private selection result that the actor is allowed to install. -/
theorem sealed_publish_readback {run frame key budget decode checker publish spool failed evidence step}
    (command : PublishCommand run frame key budget)
    (sealed : Returned (sealSelected spool failed
      (SelectionProbe.operate decode checker publish run.book.current (some run) frame) evidence) (step,true))
    (published : step.status = .published) :
    ∃ result, Returned (publish (run.book.current.generation + SelectionProbe.publishAllowance run.book key budget)
      run.book key) result ∧ step = publishTransition key result ∧ result.status = .published := by
  obtain ⟨returned,_⟩ := sealSelected_readback sealed
  rw [operate_publish command] at returned
  obtain ⟨s,t,ran⟩ := returned
  obtain ⟨result,u,read,done⟩ := returned_bind ran
  have same := (EST.Out.ok.inj done).1
  cases same
  exact ⟨result,⟨s,u,read⟩,rfl,published⟩

set_option maxHeartbeats 600000 in
/-- At the selected default the operator need not supply a separate capacity
inequality. `publish_from_source` executes the spool-wrapped checker on the
runtime-selected original suffix and keeps the existing comparison book. -/
theorem chooseRetained_from_source {source ready observed providers realize context spool failed book tip final s job bytes}
    (selected : nominate book = .ok tip)
    (history : ∃ start edges, Suffix ⟨start, []⟩ edges book.current.active)
    (route : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      Itinerary source base.state (replacement book tip) final)
    (agrees : Zcash.Chain.Historical.Branch.ConsensusEq final tip.path.state)
    (deliver : EdgeDelivery ready source observed (book.current.generation + (replacement book tip).length)
      (persistAttempt context spool failed
        (attemptWith providers (book.current.generation + (replacement book tip).length) (replayBackend providers realize))))
    (initial : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      ready ⟨base,book.current.generation⟩ (replacement book tip) job bytes s) :
    At (chooseRetained providers realize (persistAttempt context spool failed)
      (book.current.generation + (replacement book tip).length) book (ticket book tip)) s
      (fun result t => (∃ nextBytes, ready ⟨result.book.current.active,
        book.current.generation + (replacement book tip).length⟩ [] (job + (replacement book tip).length) nextBytes t) ∧
        result.status = .published ∧ Matches result.book.current.active tip.path ∧
        result.progress = (replacement book tip).length ∧
        result.book.current.generation = book.current.generation + max (replacement book tip).length 1 ∧
        result.book.tips = book.tips ∧
        result.book.notices = book.notices ∧ result.book.revision = book.revision ∧
        ∃ base fresh, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
          Suffix base fresh result.book.current.active ∧
          fresh.map Edge.source = (replacement book tip).map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) :=
  by
    simpa only [chooseRetained] using
      publish_from_source selected history route agrees deliver initial

/-- Unlike attempts, the decision is provisioned at the exhausted suffix,
after the actual selected book is available for its own serializer. -/
def DecisionStorage (ready : ReplayState) (origin : ReplayOrigin) (rows : CommandRows)
    (spool : Attempts) (failed : IO.Ref Bool) (choose : IO Result) (evidence : Result → Option Document) : Prop :=
  ∀ result reached priorBytes row, choose origin.world = .ok result reached →
    ready (origin.terminal result.book.current.active) [] (origin.job + origin.blocks.length) priorBytes reached →
    result.status = .published → evidence result = some row →
    ∃ cursor, RowHost spool failed reached priorBytes (fragmentBytes rows.decision) cursor ∧
      FragmentLaw (appendCursor cursor (separatorBytes priorBytes) rows.decision) row rows.decision ∧
      0 < fragmentBytes rows.decision

/-- The sealed world follows the precise final append to the actual prefix
reached by the chosen replay; a later actor may use that extent. -/
def DecisionAcknowledged (origin : ReplayOrigin) (rows : CommandRows) (checker : Checker IO)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (choose : IO Result) (evidence : Result → Option Document) (result : Result) (sealed : WorkerReplay.World) : Prop :=
  ∃ reached priorBytes row cursor, choose origin.world = .ok result reached ∧
    AttemptPrefix origin rows.attempts checker context spool failed [] (origin.terminal result.book.current.active)
      [] (origin.job + origin.blocks.length) priorBytes reached ∧
    evidence result = some row ∧ persistPublication spool failed row reached = .ok true sealed ∧
    FragmentLaw (appendCursor cursor (separatorBytes priorBytes) rows.decision) row rows.decision ∧
    rowCharge priorBytes rows.decision = rows.quota origin.bytes ∧
    ¬ rowCharge priorBytes rows.decision ≤ rows.quota origin.bytes - 1

set_option maxHeartbeats 600000 in
/-- The CLI arm replays the runtime-nominated original suffix at its
derived default and acknowledges the private result before actor
installation. Every dynamic occupancy and sink obligation is scoped to
either a reached attempt or this final publication record. -/
theorem sealed_default_from_source {source ready observed providers realize context spool failed run tip final s frame
    evidence decode job bytes bound rows}
    (command : PublishCommand run frame (ticket run.book tip) none)
    (unique : ∀ t ∈ run.book.tips, t.rank = tip.rank → t = tip)
    (selected : nominate run.book = .ok tip)
    (history : ∃ start edges, Suffix ⟨start, []⟩ edges run.book.current.active)
    (route : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Itinerary source base.state (replacement run.book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (deliver :
      let origin := ReplayOrigin.selected run.book tip job bytes s
      let checker := attemptWith providers origin.limit (replayBackend providers realize)
      EdgeDelivery (AttemptReady ready bound origin rows checker context spool failed)
        source observed origin.limit (persistAttempt context spool failed checker))
    (finalRecord : ∀ result, run.book.current.generation < result.book.current.generation →
      ∃ row, evidence (publishTransition (ticket run.book tip) result) = some row)
    (decisionStorage :
      let origin := ReplayOrigin.selected run.book tip job bytes s
      let checker := attemptWith providers origin.limit (replayBackend providers realize)
      DecisionStorage (AttemptReady ready bound origin rows checker context spool failed) origin rows spool failed
        (chooseRetained providers realize (persistAttempt context spool failed) origin.limit run.book (ticket run.book tip))
        (fun result => evidence (publishTransition (ticket run.book tip) result)))
    (initial : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Live ready bound (rows.quota bytes) ⟨base,run.book.current.generation⟩ (replacement run.book tip) job bytes s)
    (measured : rows.attempts.length = (replacement run.book tip).length) :
    let wrap := persistAttempt context spool failed
    let choose := chooseRetained providers realize wrap
    let limit := run.book.current.generation + (replacement run.book tip).length
    At (sealSelected spool failed
      (SelectionProbe.operate decode (fun n => wrap (attemptWith providers n realize)) choose
        run.book.current (some run) frame) evidence) s (fun sealed t =>
        ∃ result, sealed = (publishTransition (ticket run.book tip) result,true) ∧
          Returned (choose limit run.book (ticket run.book tip)) result ∧
          result.status = .published ∧ Matches result.book.current.active tip.path ∧
          result.progress = (replacement run.book tip).length ∧
          result.book.tips = run.book.tips ∧
          (∃ base fresh, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base ∧
            Suffix base fresh result.book.current.active ∧
            fresh.map Edge.source = (replacement run.book tip).map Candidate.source ∧ ∀ edge ∈ fresh, observed edge) ∧
          DecisionAcknowledged (ReplayOrigin.selected run.book tip job bytes s) rows
            (attemptWith providers limit (replayBackend providers realize)) context spool failed
            (choose limit run.book (ticket run.book tip))
            (fun result => evidence (publishTransition (ticket run.book tip) result)) result t) := by
  dsimp only
  obtain ⟨result,t,chosen,⟨priorBytes,alive⟩,published,matched,progress,retired,tips,_,_,fresh⟩ :=
    chooseRetained_from_source selected history route agrees deliver
      (fun base cut => ⟨initial base cut,_,.start cut⟩)
  have generation : run.book.current.generation < result.book.current.generation := by
    rw [retired]
    have := Nat.le_max_right (replacement run.book tip).length 1
    omega
  obtain ⟨row,record⟩ := finalRecord result generation
  obtain ⟨cursor,host,document,positive⟩ := decisionStorage result t priorBytes row chosen alive published record
  obtain ⟨pending,prior⟩ := alive.2
  have empty : pending = [] := by simpa using prior.remaining measured
  subst pending
  have exactCharge := prior.terminal_charge (rows := rows)
  have space : RowPrimitives spool failed (rows.quota bytes) t priorBytes (fragmentBytes rows.decision) cursor :=
    ⟨exactCharge.le,host⟩
  obtain ⟨v,persisted⟩ := space.record (fun w _ => document.documentAppend w)
  refine ⟨_,v,?_,result,rfl,⟨s,t,chosen⟩,published,matched,progress,tips,fresh,
    ⟨t,priorBytes,row,cursor,chosen,prior,record,persisted,document,exactCharge,
      (prior.exact_and_short (rows := rows) positive).2⟩⟩
  apply sealSelected_at _ record persisted
  rw [operate_publish command, publishAllowance_default unique selected]
  simp only [io_bind_apply, EST.bind, chosen, io_pure_apply]

end Zcash.Runtime.Historical.BranchProbe.WorkerPublication
