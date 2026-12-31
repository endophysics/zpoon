module

import all Init.System.IO
import all Init.System.ST
import all Lean.Data.Json.FromToJson.Basic
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.NU8Recovery
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.NU8ParallelDispatch
public import Zcash.Runtime.NU8AttemptCapacity
public import Zcash.Runtime.NU8ScriptSupply
import all Zcash.Runtime.NU8AttemptCapacityBatch
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Recovery
public import Zcash.Runtime.NU8ParallelPool
public import Zcash.Experimental.NU8.Economics.LocalRecoveryProofs
import all Zcash.Experimental.NU8.Economics.LocalRecoveryProofs
import all Zcash.Experimental.NU8.Acceptance.LocalRecoverySource
import all Zcash.Experimental.NU8.Economics.RecoveryProofs
import Zcash.Encoding.Fields.CompositionProofs

public section
namespace Zcash.Runtime.NU8RecoverySupply

open Lean Zcash.Experimental.NU8 Acceptance Economics NU8Capacity
open NU8AttemptCapacity (Action Setup RecoveryAt References Live)
open Zcash.Pools.Orchard
open Zcash.Validation.Historical (RecoveredOutput)
open Zcash.Runtime.Historical.Protocol
open Zcash.Encoding.Fields (Cursor countedSpec_minimum_le_remaining)
open Zcash.Types (Hash32)

/-- The SDK's one physical row, before building the two arrays of the reply. -/
structure EncodedRow where
  text : String
  value : Json

private def Field (object : JObject) (name : String) (value : Json → Prop) : Prop :=
  ∃ item, required object name = .ok item ∧ value item

/-- Only lowercase digit interpretation is assumed of a supplied byte field.
The decoder's byte guard is derived from the native field's ABI width. -/
def HexField (value : Json) (bytes : ByteArray) : Prop :=
  ∃ text, value = .str text ∧ text.utf8ByteSize ≤ 4096 ∧ hexBytesGo text.toList .empty = .ok bytes

private def HashField (value : Json) (digest : Hash32) : Prop :=
  ∃ text bytes, value = .str text ∧ HexField (.str text) bytes ∧ text.length = 64 ∧
    bytes.size = 32 ∧ Hash32.ofDisplayHex text = some digest

private def NatField (value : Json) (n bits : Nat) : Prop :=
  natural value = .ok n ∧ n < 2 ^ bits

private def CallFields (value : Json) (call : Recovery.Call) : Prop :=
  ∃ object, exactObject ["role","input","output"] value = .ok object ∧
    Field object "role" (· = .str call.role) ∧
    Field object "input" (HexField · call.input) ∧ Field object "output" (HexField · call.output)

/-- The native Action trace's occurrence echo, ordered primitive calls and
plaintext are supplied as fields, before the validator decodes the trace. -/
def TraceFields (value : Json) (trace : Recovery.Trace) : Prop :=
  ∃ object, exactObject ["rawSha256","branchId","actionIndex","action","calls","sdkPlaintext"] value = .ok object ∧
    Field object "rawSha256" (HashField · trace.rawSha256) ∧
    Field object "branchId" (NatField · trace.branchId 32) ∧
    Field object "actionIndex" (NatField · trace.actionIndex 32) ∧
    Field object "action" (HexField · trace.action) ∧
    Field object "calls" (fun value => ∃ xs : Array Json, value = .arr xs ∧ xs.size ≤ 12 ∧
      List.Forall₂ CallFields xs.toList trace.calls) ∧
    Field object "sdkPlaintext" (HexField · trace.sdkPlaintext)

def NoteFields (value : Json) (note : RecoveredOutput) : Prop :=
  ∃ object, exactObject ["outputIndex","recipient","value","plaintextVersion"] value = .ok object ∧
    Field object "outputIndex" (NatField · note.outputIndex 32) ∧
    Field object "recipient" (HexField · note.recipient) ∧
    Field object "value" (fun v => ∃ n, note.value = Int.ofNat n ∧ NatField v n 64) ∧
    Field object "plaintextVersion" (NatField · note.plaintextVersion 32)

private theorem HexField.decoded {value bytes} (shape : HexField value bytes) : hexBytes value = .ok bytes := by
  obtain ⟨text,rfl,width,digits⟩ := shape
  have within : ¬ text.utf8ByteSize > 2 * maxFrameBytes := by unfold maxFrameBytes; omega
  simp [hexBytes,string,Json.getStr?,within,digits,bind,Except.bind,Except.mapError,pure,Except.pure]

private theorem HashField.decoded {value digest} (shape : HashField value digest) : hash32 value = .ok digest := by
  obtain ⟨text,bytes,rfl,hex,length,width,word⟩ := shape
  simp [hash32,hex64,string,Json.getStr?,length,hex.decoded,width,word,
    bind,Except.bind,Except.mapError,pure,Except.pure]

private theorem NatField.u32 {value n} (shape : NatField value n 32) : u32 value = .ok n := by
  have within : ¬ n > maxU32 := by have := shape.2; unfold maxU32; omega
  simp [Zcash.Runtime.Historical.Protocol.u32,shape.1,within,bind,Except.bind,pure,Except.pure]

private theorem NatField.u64 {value n} (shape : NatField value n 64) : u64 value = .ok n := by
  have within : ¬ n > maxU64 := by have := shape.2; unfold maxU64; omega
  simp [Zcash.Runtime.Historical.Protocol.u64,shape.1,within,bind,Except.bind,pure,Except.pure]

private theorem CallFields.decoded {value call} (shape : CallFields value call) :
    primitiveCall Recovery.Call.mk value = .ok call := by
  obtain ⟨object,objectEq,⟨_,role,rfl⟩,⟨_,input,i⟩,⟨_,output,o⟩⟩ := shape
  cases call
  simp [primitiveCall,objectEq,role,input,output,i.decoded,o.decoded,string,Json.getStr?,
    bind,Except.bind,Except.mapError,pure,Except.pure]

/-- Pair the native trace and projected note at each original source ordinal.
The native ABI supplies the finite row encoding, not an accepted aggregate
reply. The two separators are charged even for the final pair. -/
inductive WireRows : List EncodedRow → List EncodedRow → List Recovery.Trace → List RecoveredOutput → Prop where
  | nil : WireRows [] [] [] []
  | cons {t o ts os trace note traces notes} :
      TraceFields trace.value t →
      NoteFields note.value o →
      trace.text.utf8ByteSize + note.text.utf8ByteSize + 2 ≤ 65536 →
      WireRows traces notes ts os → WireRows (trace :: traces) (note :: notes) (t :: ts) (o :: os)

def responseText (traces notes : List EncodedRow) : String :=
  "{\"ironwoodRecovery\":[" ++ NU8Compact.join EncodedRow.text traces ++
    "],\"ok\":true,\"recoveredOutputs\":[" ++ NU8Compact.join EncodedRow.text notes ++ "]}\n"

def responseObject (traces notes : List EncodedRow) : Json := Json.mkObj [
  ("ok", .bool true), ("ironwoodRecovery", .arr (traces.map EncodedRow.value).toArray),
  ("recoveredOutputs", .arr (notes.map EncodedRow.value).toArray)]

/-- The foreign one-shot provider's exact response schema and its per-row
encoding. This does not assert anything about supervisor, collector, or
finisher success. -/
structure NativeReply (r : Replies) where
  traces : List EncodedRow
  notes : List EncodedRow
  rows : WireRows traces notes r.ironwoodRecovery r.recoveredOutputs
  parsed : Json.parse (responseText traces notes) = .ok (responseObject traces notes)

abbrev NativeReply.body (reply : NativeReply r) := responseText reply.traces reply.notes

private theorem joinBound (xs : List EncodedRow) :
    (NU8Compact.join EncodedRow.text xs).utf8ByteSize ≤ (xs.map (fun x => x.text.utf8ByteSize + 1)).sum := by
  have weights : NU8Compact.sumWidths (fun x : EncodedRow => some x.text.utf8ByteSize) xs =
      some (xs.map (fun x => x.text.utf8ByteSize + 1)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [NU8Compact.sumWidths,ih]
  exact NU8Compact.join_le _ _ (fun x n h => by cases h; exact Nat.le_refl _) xs _ weights

private theorem WireRows.bytes {ts os traces notes} (rows : WireRows ts os traces notes) :
    (ts.map (fun x => x.text.utf8ByteSize + 1)).sum +
      (os.map (fun x => x.text.utf8ByteSize + 1)).sum ≤ traces.length * 65536 := by
  induction rows with
  | nil => decide
  | cons _ _ size _ ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Fund the exact response of the selected recovery process, including both
array delimiters, the object, and the final LF. -/
theorem NativeReply.fits {r : Replies} (reply : NativeReply r) {job : RecoveryJob}
    (count : r.ironwoodRecovery.length = job.actions.length) :
    reply.body.utf8ByteSize ≤ NU8Recovery.replyCapacity job (NU8Recovery.request job) := by
  have pairs := reply.rows.bytes
  have h₁ := joinBound reply.traces
  have h₂ := joinBound reply.notes
  have labels : "{\"ironwoodRecovery\":[".utf8ByteSize +
    "],\"ok\":true,\"recoveredOutputs\":[".utf8ByteSize + "]}\n".utf8ByteSize ≤ 4096 := by decide
  rw [count] at pairs
  unfold NativeReply.body responseText NU8Recovery.replyCapacity
  simp only [String.utf8ByteSize_append]
  omega

private theorem decodeFold {decode : Json → Decode α} {xs : List Json} {ys : List α}
    (source : List.Forall₂ (fun x y => decode x = .ok y) xs ys) (acc : List α) :
    xs.foldlM (fun acc item => do pure ((← decode item) :: acc)) acc =
      .ok (ys.reverse ++ acc) := by
  induction source generalizing acc with
  | nil => rfl
  | @cons a b xs ys head tail ih =>
    simpa [head,bind,Except.bind,pure,Except.pure,List.reverse_cons,List.append_assoc] using ih (b :: acc)

private theorem decodeValues {decode : Json → Decode α} {xs : Array Json} {ys : List α}
    (source : List.Forall₂ (fun x y => decode x = .ok y) xs.toList ys) (fit : ys.length ≤ 2000000) :
    values decode (.arr xs) = .ok ys := by
  have width : xs.size ≤ maxItems := by
    simpa [maxItems,← Array.length_toList,source.length_eq] using fit
  unfold values
  simp only [Json.getArr?,pure,Except.pure,Except.mapError,bind,Except.bind,Nat.not_lt_of_ge width,↓reduceIte,
    ← Array.foldlM_toList]
  have folded := decodeFold source []
  rw [List.append_nil] at folded
  simp only [pure,Except.pure,bind,Except.bind] at folded
  rw [folded]
  exact congrArg Except.ok (List.reverse_reverse _)

private theorem TraceFields.decoded {value trace} (shape : TraceFields value trace) :
    ironwoodTrace value = .ok trace := by
  obtain ⟨object,objectEq,⟨_,hash,h⟩,⟨_,branch,b⟩,⟨_,index,i⟩,⟨_,action,a⟩,⟨_,calls,xs,rfl,len,list⟩,
    ⟨_,plaintext,d⟩⟩ := shape
  have liftCalls {js cs} (matched : List.Forall₂ CallFields js cs) :
      List.Forall₂ (fun x y => primitiveCall Recovery.Call.mk x = .ok y) js cs := by
    induction matched with
    | nil => exact .nil
    | cons h _ rest => exact .cons h.decoded rest
  have decodes := liftCalls list
  have count : trace.calls.length ≤ 2000000 := by
    have same := decodes.length_eq
    simp only [Array.length_toList] at same
    omega
  have all := decodeValues decodes count
  cases trace
  simp [ironwoodTrace,objectEq,hash,h.decoded,branch,b.u32,index,i.u32,action,a.decoded,calls,all,
    plaintext,d.decoded,bind,Except.bind,pure,Except.pure]

private theorem NoteFields.decoded {value note} (shape : NoteFields value note) :
    recoveredOutput .ironwoodCoinbaseRecovery value = .ok note := by
  obtain ⟨object,objectEq,⟨_,index,i⟩,⟨_,recipient,r⟩,⟨_,amount,n,v,a⟩,⟨_,version,p⟩⟩ := shape
  have kind : ((.ironwoodCoinbaseRecovery : Zcash.Primitives.Historical.JobKind) ==
      .ironwoodCoinbaseRecovery) = true := rfl
  rcases note with ⟨_,_,quantity,_⟩
  change quantity = Int.ofNat n at v
  subst quantity
  simp [recoveredOutput,objectEq,index,i.u32,recipient,r.decoded,amount,a.u64,version,p.u32,kind,
    bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

private theorem WireRows.fields {ts os traces notes} (rows : WireRows ts os traces notes) :
    List.Forall₂ (fun x y => ironwoodTrace x = .ok y) (ts.map EncodedRow.value) traces ∧
      List.Forall₂ (fun x y => recoveredOutput .ironwoodCoinbaseRecovery x = .ok y)
        (os.map EncodedRow.value) notes := by
  induction rows with
  | nil => exact ⟨.nil,.nil⟩
  | cons t o _ _ ih => exact ⟨.cons t.decoded ih.1,.cons o.decoded ih.2⟩

private theorem nativeDecode {r : Replies} (reply : NativeReply r) {job : RecoveryJob}
    (owner : r.job = job) (traces : r.ironwoodRecovery.length ≤ 2000000)
    (notes : r.recoveredOutputs.length ≤ 2000000) :
    NU8Recovery.decodeExchange job ⟨0,reply.body⟩ = .ok r := by
  have traceRows := decodeValues (xs := (reply.traces.map EncodedRow.value).toArray)
    reply.rows.fields.1 traces
  have noteRows := decodeValues (xs := (reply.notes.map EncodedRow.value).toArray)
    reply.rows.fields.2 notes
  cases r with
  | mk j ts os =>
    change j = job at owner
    subst j
    let o := (responseObject reply.traces reply.notes).getObj?.toOption.getD ∅
    have noError : (responseObject reply.traces reply.notes).getObjVal? "error" =
        .error "property not found: error" := rfl
    have valid : (responseObject reply.traces reply.notes).getObjValAs? Bool "ok" = .ok true := rfl
    have obj : exactObject ["ok","ironwoodRecovery","recoveredOutputs"]
        (responseObject reply.traces reply.notes) = .ok o := rfl
    have traceField : required o "ironwoodRecovery" = .ok (.arr (reply.traces.map EncodedRow.value).toArray) := rfl
    have noteField : required o "recoveredOutputs" = .ok (.arr (reply.notes.map EncodedRow.value).toArray) := rfl
    unfold NU8Recovery.decodeExchange NU8Recovery.decode NU8Recovery.success
    simp [NativeReply.body,reply.parsed,noError,valid,obj,traceField,noteField,traceRows,noteRows,
      Except.mapError,bind,Except.bind,pure,Except.pure]

private theorem completeCounts {model raw digest branch i actions traces notes}
    (rows : CompleteRows model raw digest branch i actions traces notes) :
    traces.length = actions.length ∧ notes.length = actions.length := by
  induction rows <;> simp_all

private theorem TraceRuns.same {model plan xs ys a b}
    (run : TraceRuns (α := α) model plan xs a) (other : TraceRuns model plan ys b) : xs = ys ∧ a = b := by
  induction run generalizing ys b with
  | done a => cases other; exact ⟨rfl,rfl⟩
  | request op next call cs a valid role input answer width tail ih =>
    cases other with
    | request _ _ other _ _ _ otherRole otherInput otherAnswer _ rest =>
      have sameOutput := Option.some.inj (answer.symm.trans otherAnswer)
      have sameCall : call = other := by
        cases call; cases other; simp_all
      subst other
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

private theorem completeSame {model raw digest branch i actions traces notes traces' notes'}
    (rows : CompleteRows model raw digest branch i actions traces notes)
    (other : CompleteRows model raw digest branch i actions traces' notes') :
    traces = traces' ∧ notes = notes' := by
  induction rows generalizing traces' notes' with
  | nil => cases other; exact ⟨rfl,rfl⟩
  | cons i a actions t ts o os n block epoch index original width exec sdk projected tail ih =>
    cases other with
    | cons _ _ _ t' _ o' _ n' block' epoch' index' original' _ exec' sdk' projected' tail' =>
      obtain ⟨calls,same⟩ := TraceRuns.same exec exec'
      obtain ⟨rfl,rfl⟩ := ih tail'
      have traceEq : t = t' := by cases t; cases t'; simp_all
      exact ⟨congrArg (· :: ts) traceEq, congrArg (· :: os) (projected.trans (same ▸ projected').symm)⟩

/-- Ordered source witnesses, not a local collector or decoder success. A
local interpretation uses the concrete mathematical primitive realization;
its note rows are subsequently derived from the exact selected program. -/
structure SourceRows (model : Recovery.Primitives) (p : NU8Acceptance.Providers)
    (job : RecoveryJob) (r : Replies) where
  owner : r.job = job
  ready : job.ready = true
  ordered : CompleteRows model job.source.bytes job.rawSha256 job.branchId 0 job.actions
    r.ironwoodRecovery r.recoveredOutputs
  sourceSize : job.actions.length * 820 ≤ job.source.remaining ∧ job.source.remaining ≤ 2000000
  localSource : p.recoveryMode.mode ≠ .native →
    model = Recovery.LocalExec.primitives ∧ LocalRecovery.Recoverable job

/-- The selected recovery arrays are bounded by the original coinbase,
not by assuming the transport decoder's item guard succeeds. -/
theorem sourceSize {sha q p} (prepared : Policy.PreparedFrom sha q p) :
    (recoveryJob p).actions.length * 820 ≤ (recoveryJob p).source.remaining ∧
      (recoveryJob p).source.remaining ≤ 2000000 := by
  obtain ⟨tx,hit,jobSource⟩ := (LocalRecoverySource.extracted prepared).occurrence
  have original := prepared.flight.original (prepared.view ▸ hit)
  have upper : (recoveryJob p).source.remaining ≤ 2000000 := by
    rw [jobSource,original.2.1]
    exact original.2.2.1.trans original.2.2.2.1
  refine ⟨?_,upper⟩
  obtain ⟨_,_,_,row,_,_,_,_,_,found,_,_,_,_,original,_,_⟩ := prepared.original hit
  have first : p.proposal.rows.head? = some row := by simpa only [List.head?_eq_getElem?] using found
  have source : Coins.Original p.request.parameters row.frame.request row.frame := by
    rw [original.request]; exact original
  cases frame : row.frame.body with
  | old legacy =>
    cases legacy with
    | v5 b => simp [(recoveryJob_v5 p row b first frame).2.1]
    | v6 b =>
      obtain ⟨view,id,exactFrame,parsed,_⟩ := originalV6 source frame
      obtain ⟨cursor,entries,_⟩ := recoveryJob_v6 p row view id first exactFrame parsed
      obtain ⟨mid,front,iron⟩ := parsed.1.pool_source
      obtain ⟨_,_,_,actions,_⟩ := iron
      have count := countedSpec_minimum_le_remaining WireV5.Action.elementMinimum actions
      have frontAdvance := front.advances
      have start := frontAdvance.position_le
      have limit := frontAdvance.2.2.1
      rw [entries,cursor]
      change view.ironwood.actions.length * 820 ≤ mid.remaining at count
      dsimp [Cursor.remaining] at count ⊢
      omega
  | modern v roots =>
    obtain ⟨parsed,actions⟩ := recoveryJob_v7_original p row v roots first source frame
    have same := (recoveryJob_v7 p row v roots first frame).1
    rw [actions,same]
    cases chosen : v.shielded.ironwood with
    | none => simp
    | some bundle =>
      have chosenBody := parsed.shielded.ironwood
      rw [chosen] at chosenBody
      obtain ⟨owner,body⟩ := chosenBody
      have outer : bundle.owner.envelope = v.envelope := owner.2.1.trans parsed.shieldedEnvelope
      have lookup : Transaction.V7.Envelope.lookup v.envelope.effects 4 = some bundle.owner.effect := by
        simpa only [Transaction.V7.Envelope.View.join,parsed.shieldedEnvelope] using owner.2.2.1
      obtain ⟨_,wire,endpoint⟩ := parsed.envelope
      obtain ⟨_,lo,hi,_,start,limit⟩ := wire.payload_scope (.inl (Transaction.V7.Envelope.lookup_mem lookup).1)
      obtain ⟨_,actions,_⟩ := body.1
      have count := countedSpec_minimum_le_remaining WireV5.Action.elementMinimum actions
      change bundle.body.effects.actions.length * 820 ≤ bundle.owner.effectCursor.remaining at count
      simp only [Option.elim_some]
      rw [endpoint] at hi
      simp only [Transaction.V7.Shielded.Owner.effectCursor,outer,Cursor.remaining,start,limit] at count ⊢
      omega

private theorem concreteNotes {raw digest branch i actions traces notes}
    (rows : CompleteRows Recovery.LocalExec.primitives raw digest branch i actions traces notes) :
    ∀ a ∈ actions, ∃ n, Recovery.Related Recovery.LocalExec.primitives (a.materialize raw) n := by
  have fixed : Economics.localPrimitives Recovery.LocalExec.primitives = Recovery.LocalExec.primitives :=
    LocalRecovery.concrete_keys _
  have evaluated {plan calls n}
      (run : TraceRuns (α := Recovery.Note) Recovery.LocalExec.primitives plan calls n) :
      plan.eval (Economics.localPrimitives Recovery.LocalExec.primitives) = .ok n := by
    induction run with
    | done => rfl
    | request _ _ _ _ _ _ _ _ answer width _ ih =>
      simpa only [Recovery.Plan.eval,answer,width,beq_self_eq_true,↓reduceIte] using ih
  induction rows with
  | nil => simp
  | cons _ a _ _ _ _ _ n _ _ _ _ _ run _ _ _ ih =>
    intro action hit
    rcases List.mem_cons.mp hit with rfl | tail
    · have value := evaluated run
      rw [fixed] at value
      exact ⟨n,Recovery.run_sound value⟩
    · exact ih action tail

theorem SourceRows.ofPrepared {sha q prep model p job r} (prepared : Policy.PreparedFrom sha q prep)
    (selected : job = recoveryJob prep) (owner : r.job = job)
    (ordered : CompleteRows model job.source.bytes job.rawSha256 job.branchId 0 job.actions
      r.ironwoodRecovery r.recoveredOutputs)
    (concrete : p.recoveryMode.mode ≠ .native → model = Recovery.LocalExec.primitives) :
    SourceRows model p job r := by
  subst job
  have original := LocalRecoverySource.extracted prepared
  have ready := original.selected.ready
  refine ⟨owner,ready,ordered,NU8RecoverySupply.sourceSize prepared, fun mode => ⟨concrete mode,ready,original.cursor,?_⟩⟩
  intro a mem
  obtain ⟨i,atIndex⟩ := List.getElem?_of_mem mem
  obtain ⟨_,_,_,_,within⟩ := original.action atIndex
  exact ⟨within,concreteNotes (concrete mode ▸ ordered) a mem⟩

private theorem SourceRows.localComplete {model p job r} (source : SourceRows model p job r)
    (localMode : p.recoveryMode.mode ≠ .native) : LocalRecovery.collect job = .ok r := by
  obtain ⟨rfl,valid⟩ := source.localSource localMode
  obtain ⟨got,ran⟩ := LocalRecovery.recovery_progress valid
  obtain ⟨owner,_,rows,_⟩ := LocalRecovery.collected ran
  have ⟨trace,notes⟩ := completeSame rows source.ordered
  have own := source.owner
  have same : got = r := by cases got; cases r; simp_all
  rwa [same] at ran

private theorem SourceRows.empty {model p job r} (source : SourceRows model p job r)
    (absent : job.actions.isEmpty = true) : r = ⟨job,[],[]⟩ := by
  have empty : job.actions = [] := List.isEmpty_iff.mp absent
  have ⟨traces,notes⟩ := completeCounts source.ordered
  rw [empty,List.length_nil] at traces notes
  have own := source.owner
  cases r
  simp_all

private theorem SourceRows.decoded {model p job r} (source : SourceRows model p job r) (reply : NativeReply r) :
    NU8Recovery.decodeExchange job ⟨0,reply.body⟩ = .ok r := by
  obtain ⟨traces,notes⟩ := completeCounts source.ordered
  obtain ⟨n,b⟩ := source.sourceSize
  exact nativeDecode reply source.owner (by omega) (by omega)

def nativeProcess (exe : String) (job : RecoveryJob) (input output : System.FilePath) :
    BaseIO (Except IO.Error IO.Process.Output) :=
  (IO.Process.output {cmd := "python3", args := #["-I","-S","-B","tools/nu8_transport_exchange.py",
    "--json-spool","60000",toString (NU8Recovery.replyCapacity job (NU8Recovery.request job)),"1048576",
    input.toString,output.toString,exe]}).toBaseIO

/-- The spool read is owned by the exact process that consumed the freshly
written request; arbitrary reuse of its file names does not grant access. -/
structure NativeLaunch (exe : String) (job : RecoveryJob) (input output : System.FilePath) (t : World) : Prop where
  reached : ∃ file target s u v w x,
    IO.FS.createTempFile s = .ok (file,input) u ∧ IO.FS.createTempFile u = .ok (target,output) v ∧
    file.putStr (NU8Framing.line (NU8Recovery.request job)) v = .ok () w ∧
    file.flush w = .ok () x ∧ nativeProcess exe job input output x = ⟨.ok ⟨0,"",""⟩,t⟩

/-- Availability at the primitive boundary of the actual one-shot spool.
All operations after allocation are constrained to the two file owners and
the actual previous operation. The process is asked to realize the foreign
wire reply only after its complete byte count fits the requested quota. -/
structure NativeIO (live : World → Prop) (exe : String) (job : RecoveryJob) (body : String) where
  openTemp : Live live IO.FS.createTempFile
  write : ∀ {s u file input}, IO.FS.createTempFile s = .ok (file,input) u → Live live
    (file.putStr (NU8Framing.line (NU8Recovery.request job)))
  flush : ∀ {s u file input}, IO.FS.createTempFile s = .ok (file,input) u → Live live file.flush
  process : ∀ {s u v file input target output}, IO.FS.createTempFile s = .ok (file,input) u →
    IO.FS.createTempFile u = .ok (target,output) v →
    ∀ {w x}, file.putStr (NU8Framing.line (NU8Recovery.request job)) v = .ok () w →
    file.flush w = .ok () x → live x →
    body.utf8ByteSize ≤ NU8Recovery.replyCapacity job (NU8Recovery.request job) →
    ∃ t, nativeProcess exe job input output x = ⟨.ok ⟨0,"",""⟩,t⟩ ∧ live t
  read : ∀ {input output t}, NativeLaunch exe job input output t → live t →
    At (IO.FS.readFile output) t (fun out next => out = body ∧ live next)
  removeOutput : ∀ {input output t u}, NativeLaunch exe job input output t →
    IO.FS.readFile output t = .ok body u → live u → At (IO.FS.removeFile output) u (fun _ v => live v)
  removeInput : ∀ {input output t u v}, NativeLaunch exe job input output t →
    IO.FS.readFile output t = .ok body u → IO.FS.removeFile output u = .ok () v →
    live v → At (IO.FS.removeFile input) v (fun _ w => live w)

private theorem lifted {work : BaseIO α} {s t : World} {value : α}
    (ran : work s = ⟨value,t⟩) : (liftM work : IO α) s = .ok value t := by
  change BaseIO.toEIO work s = _
  rw [BaseIO.toEIO,ran]

private theorem NativeIO.exchange {live exe job body} (io : NativeIO live exe job body)
    (fit : body.utf8ByteSize ≤ NU8Recovery.replyCapacity job (NU8Recovery.request job))
    {s : World} (hs : live s) :
    At (NU8Recovery.exchange exe job) s (fun raw t => raw = ⟨0,body⟩ ∧ live t) := by
  unfold NU8Recovery.exchange
  apply NU8AttemptCapacity.at_catch
  unfold IO.FS.withTempFile
  apply (NU8AttemptCapacity.At.capture (io.openTemp s hs)).bind
  intro ⟨file,input⟩ u ⟨first,hu⟩
  apply NU8AttemptCapacity.at_finally (p := fun reply t =>
    reply = ⟨0,body⟩ ∧ At (IO.FS.removeFile input) t (fun _ w => live w))
  · apply (NU8AttemptCapacity.At.capture (io.openTemp u hu)).bind
    intro ⟨target,output⟩ v ⟨second,hv⟩
    apply NU8AttemptCapacity.at_finally (p := fun reply t =>
      reply = ⟨0,body⟩ ∧ ∃ x, NativeLaunch exe job input output x ∧
        IO.FS.readFile output x = .ok body t ∧ live t)
    · apply (NU8AttemptCapacity.At.capture (io.write first v hv)).bind
      intro ⟨⟩ w ⟨written,hw⟩
      apply (NU8AttemptCapacity.At.capture (io.flush first w hw)).bind
      intro ⟨⟩ x ⟨flushed,hx⟩
      obtain ⟨t,raw,ht⟩ := io.process first second written flushed hx fit
      have delivered : At (NU8Framing.supervise #["-I","-S","-B","tools/nu8_transport_exchange.py",
          "--json-spool","60000",toString (NU8Recovery.replyCapacity job (NU8Recovery.request job)),"1048576",
          input.toString,output.toString,exe]) x (fun out next => out = .ok () ∧ next = t) := by
        refine ⟨.ok (),t,?_,rfl,rfl⟩
        unfold NU8Framing.supervise
        unfold nativeProcess at raw
        exact bind_run (lifted raw) rfl
      apply delivered.bind
      intro out next ⟨good,same⟩
      subst out next
      have launched : NativeLaunch exe job input output _ :=
        ⟨file,target,s,u,v,w,x,first,second,written,flushed,raw⟩
      apply (NU8AttemptCapacity.At.capture (io.read launched ht)).bind
      intro data done ⟨read,bodyEq,hd⟩
      subst data
      exact At.pure ⟨rfl,_,launched,read,hd⟩
    · intro a t ⟨same,x,launched,read,ht⟩
      obtain ⟨⟨⟩,v,removed,hv⟩ := io.removeOutput launched read ht
      exact ⟨(),v,removed,same,io.removeInput launched read removed hv⟩
  · intro _ _ ⟨same,removed⟩
    exact removed.weaken (fun _ _ h => ⟨same,h⟩)

private theorem nativeCollect {model p job r live exe} (source : SourceRows model p job r)
    (refs : References live) (trace : IO.Ref (List Json)) (owned : refs.owns trace)
    (available : job.actions.isEmpty = false →
      ∃ reply : NativeReply r, Nonempty (NativeIO live exe job reply.body))
    {s : World} (hs : live s) :
    At (NU8Recovery.collect exe job trace) s (fun out t => out = .ok r ∧ live t) := by
  unfold NU8Recovery.collect
  cases empty : job.actions.isEmpty with
  | true =>
    simp only [source.ready,↓reduceIte]
    exact At.pure ⟨congrArg Except.ok (source.empty empty).symm,hs⟩
  | false =>
    simp only [source.ready,Bool.false_eq_true,↓reduceIte]
    obtain ⟨reply,⟨io⟩⟩ := available empty
    have budget := reply.fits (completeCounts source.ordered).1
    apply (io.exchange budget hs).bind
    intro raw u ⟨good,hu⟩
    subst raw
    apply (refs.modify trace _ owned u hu).bind
    intro _ v hv
    exact At.pure ⟨source.decoded reply,hv⟩

def NativeSupply (live : World → Prop) (p : NU8Acceptance.Providers) (job : RecoveryJob) (r : Replies) : Prop :=
  p.recoveryMode.mode ≠ .lean → job.actions.isEmpty = false →
    ∃ reply : NativeReply r, Nonempty (NativeIO live (p.recoveryMode.worker.getD p.shielded) job reply.body)

private theorem selected {model p job r live} (source : SourceRows model p job r)
    (refs : References live) (native : NativeSupply live p job r)
    (trace : IO.Ref (List Json)) (owned : refs.owns trace) {s : World} (hs : live s) :
    At (NU8Recovery.selected p.recoveryMode p.shielded job trace) s (fun out t => out = .ok r ∧ live t) := by
  unfold NU8Recovery.selected
  by_cases nativeMode : p.recoveryMode.mode = .native
  · simp only [nativeMode,↓reduceIte]
    exact nativeCollect source refs trace owned (native (by rw [nativeMode]; decide)) hs
  · simp only [nativeMode,↓reduceIte]
    have localValue : (LocalRecovery.run job).replies job = .ok r := source.localComplete nativeMode
    apply (refs.modify trace _ owned s hs).bind
    intro _ u hu
    by_cases stop : (decide (p.recoveryMode.mode = .lean) || job.actions.isEmpty) = true
    · simp only [stop,↓reduceIte]
      exact At.pure ⟨localValue,hu⟩
    · simp only [stop,localValue]
      have notLean : p.recoveryMode.mode ≠ .lean := by
        intro leanMode
        simp [leanMode] at stop
      apply (refs.allocOwned ([] : List Json) u hu).bind
      intro nativeTrace v ⟨ownedNative,hv⟩
      apply (nativeCollect source refs nativeTrace ownedNative (native notLean) hv).bind
      intro result w ⟨good,hw⟩
      subst result
      apply (refs.read nativeTrace w hw).bind
      intro observed x hx
      have comparison : NU8Recovery.compare job (LocalRecovery.run job) (.valid r) = .ok r := by
        unfold NU8Recovery.compare
        simp [source.owner,localValue]
      cases observed.isEmpty <;> simp only [Bool.false_eq_true,↓reduceIte]
      · apply (refs.modify trace _ owned x hx).bind
        intro _ y hy
        exact At.pure ⟨comparison,hy⟩
      · exact At.pure ⟨comparison,hx⟩

def recoveryWorker (p : NU8Acceptance.Providers) (job : RecoveryJob) :
    IO (NU8ParallelPool.Entry (Except Failure Replies × List Json)) :=
  NU8ParallelWire.recoverUsing (NU8Recovery.selected p.recoveryMode p.shielded) job

def recoveryDriver (p : NU8Acceptance.Providers) (pool : NU8ParallelPool.Pool) :=
  NU8ParallelPool.driver pool "recovery" (fun _ => (0,0))
    (NU8ParallelWire.recoverUsing (NU8Recovery.selected p.recoveryMode p.shielded)) (16 * 1024 * 1024)

/-- The single scheduled recovery slot owns a dedicated task. A join
authenticates its actual worker IO world and arbitrary result; it is not
a promise that the Lean recovery code succeeds. -/
structure PoolIO (live : World → Prop) (p : NU8Acceptance.Providers) (pool : NU8ParallelPool.Pool)
    (job : RecoveryJob) where
  mark : Live live (pool.mark "shielded-decoded")
  launched : ∀ {s h t}, (recoveryDriver p pool).launch 0 job s = ⟨h,t⟩ → live s → live t
  joined : ∀ {s h u v receipt t}, (recoveryDriver p pool).launch 0 job s = ⟨h,u⟩ →
    (recoveryDriver p pool).wait h v = ⟨receipt,t⟩ → live v →
    live t ∧ ∃ before after, live before ∧ (recoveryWorker p job).toBaseIO before = ⟨receipt.reply,after⟩
  observed : ∀ {s h u receipt t v}, (recoveryDriver p pool).launch 0 job s = ⟨h,u⟩ →
    (recoveryDriver p pool).observe h receipt false t = ⟨(),v⟩ → live t → live v

private theorem worker {model p job r live} (source : SourceRows model p job r)
    (refs : References live) (native : NativeSupply live p job r) {s} (hs : live s) :
    At (recoveryWorker p job) s (fun row t => row.value.1 = .ok r ∧ live t) := by
  unfold recoveryWorker NU8ParallelWire.recoverUsing
  apply (refs.allocOwned ([] : List Json) s hs).bind
  intro trace u ⟨own,hu⟩
  apply (selected source refs native trace own hu).bind
  intro result v ⟨rfl,hv⟩
  apply (refs.read trace v hv).bind
  intro _ _ hw
  exact At.pure ⟨rfl,hw⟩

private theorem recoveredTask {model p job r live} (source : SourceRows model p job r)
    (refs : References live) (native : NativeSupply live p job r)
    {s t result} (hs : live s) (ran : (recoveryWorker p job).toBaseIO s = ⟨result,t⟩) :
    ∃ row, result = .ok row ∧ row.value.1 = .ok r := by
  obtain ⟨row,u,h,answer,_⟩ := worker source refs native hs
  simp only [EIO.toBaseIO,h,ST.Out.mk.injEq] at ran
  exact ⟨row,ran.1.symm,answer⟩

private theorem runPool {model p job r live pool} (source : SourceRows model p job r)
    (refs : References live) (native : NativeSupply live p job r) (io : PoolIO live p pool job)
    (positive : 0 < pool.plan.owner.limits.workers) {s} (hs : live s) :
    At (NU8ParallelPool.run pool "recovery" [job] (fun _ => (0,0))
      (NU8ParallelWire.recoverUsing (NU8Recovery.selected p.recoveryMode p.shielded)))
      s (fun result t => ∃ rows, result = .ok [(.ok r,rows)] ∧ live t) := by
  unfold NU8ParallelPool.run
  cases workers : pool.plan.owner.limits.workers with
  | zero => simp [workers] at positive
  | succ extra =>
    let d := recoveryDriver p pool
    change At (do
      let cut ← (NU8ParallelDispatch.run d extra 0 [job] {} : BaseIO _)
      pure (NU8ParallelPool.finish cut)) s _
    cases sent : d.launch 0 job s with
    | mk h u =>
      have hu := io.launched sent hs
      cases got : d.wait h u with
      | mk receipt t =>
        obtain ⟨ht,before,after,hw,ran⟩ := io.joined sent got hu
        obtain ⟨row,answer,result⟩ := recoveredTask source refs native hw ran
        cases seen : d.observe h receipt false t with
        | mk observed v =>
          cases observed
          have hv := io.observed sent seen ht
          have cut : NU8ParallelDispatch.run d extra 0 [job] {} s =
              ⟨d.push {} receipt,v⟩ := by
            rw [NU8ParallelDispatch.run.eq_def]
            have openCut : d.closed {} = false := rfl
            simp only [openCut,Bool.false_eq_true,↓reduceIte]
            have issue : NU8ParallelDispatch.issue d 0 (extra + 1) [job] s =
                ⟨⟨[⟨0,job,h⟩],[],1,by simp,by simp⟩,u⟩ := by
              cases extra <;> simp only [NU8ParallelDispatch.issue] <;>
                rw [NU8ParallelDispatch.bind_eq _ _ sent] <;> rfl
            rw [NU8ParallelDispatch.bind_eq _ _ issue]
            have drained : NU8ParallelDispatch.drain d {} [⟨0,job,h⟩] u =
                ⟨d.push {} receipt,v⟩ := by
              simp only [NU8ParallelDispatch.drain]
              rw [NU8ParallelDispatch.bind_eq _ _ got,openCut,NU8ParallelDispatch.bind_eq _ _ seen]
              rfl
            rw [NU8ParallelDispatch.bind_eq _ _ drained,NU8ParallelDispatch.run.eq_def]
            rfl
          refine ⟨.ok [(.ok r,row.value.2)],v,?_,_,rfl,hv⟩
          have value : row.value = (.ok r,row.value.2) := Prod.ext result rfl
          apply bind_run (lifted cut)
          change EST.Out.ok (NU8ParallelPool.finish
            (NU8ParallelPool.push (16 * 1024 * 1024) {} receipt.reply)) v = _
          rw [answer]
          change EST.Out.ok (Except.ok [row.value]) v = _
          rw [value]

private theorem parallel {model p job r live pool} (source : SourceRows model p job r)
    (refs : References live) (native : NativeSupply live p job r)
    (trace : IO.Ref (List Json)) (owned : refs.owns trace) (io : PoolIO live p pool job)
    (positive : 0 < pool.plan.owner.limits.workers) {s} (hs : live s) :
    At (NU8ParallelWire.recoverySelected pool p.recoveryMode p.shielded job trace)
      s (fun out t => out = .ok r ∧ live t) := by
  unfold NU8ParallelWire.recoverySelected NU8ParallelWire.recoveryUsing
  apply (io.mark s hs).bind
  intro _ u hu
  cases job.actions.isEmpty
  · simp only [source.ready,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    apply (runPool source refs native io positive hu).bind
    intro results v ⟨rows,good,hv⟩
    subst results
    apply (refs.write trace rows owned v hv).bind
    intro _ w hw
    exact At.pure ⟨rfl,hw⟩
  · simp only [source.ready]
    exact selected source refs native trace owned hu

private theorem poolPositive {a p check session c plan entry pool coins scripts rows trace s}
    (site : RecoveryAt a p check session c plan entry (some pool) coins scripts rows trace s) :
    0 < pool.plan.owner.limits.workers := by
  obtain ⟨_,_,_,_,_,_,_,_,_,bundle,_,_,_,_,_,_⟩ := site.reached
  obtain ⟨_,_,_,_,_,_,_,script,_,_,_,_,_,_⟩ := bundle.reached
  obtain ⟨_,_,entered,_,_⟩ := script.reached
  cases entered with
  | parallel _ _ opened =>
    unfold NU8ParallelPool.create at opened
    split at opened
    · rename_i admitted
      obtain ⟨_,_,_,opened⟩ := returned_bind opened
      obtain ⟨_,_,_,opened⟩ := returned_bind opened
      obtain ⟨_,_,_,opened⟩ := returned_bind opened
      cases opened
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (of_decide_eq_true (Bool.and_eq_true_iff.mp admitted).1)
    · cases opened

/-- Only reached trace ownership and primitive services at the selected
world are required. No contract field accepts a successful collector,
recovery stage, pool reducer, or capacity decision as a premise. -/
structure Services {live : World → Prop} (refs : References live) (a : Setup)
    (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) (r : Answers) (entry : World) (coins : NU8Report.Document)
    (scripts : NU8Transparent.Collected) (rows : List Json) where
  traceOwned : ∀ pool trace s, RecoveryAt a p check session c plan entry pool coins scripts (r.shielded,rows) trace s →
    live s → refs.owns trace
  native : ∀ pool trace s, RecoveryAt a p check session c plan entry pool coins scripts (r.shielded,rows) trace s →
    live s → NativeSupply live p c.job r.recovery
  pool : ∀ pool trace s, RecoveryAt a p check session c plan entry (some pool) coins scripts (r.shielded,rows) trace s →
    live s → PoolIO live p pool c.job

/-- The selected ordinary collector's actual recovery continuation returns
the source-bound rows, including native, local, comparison and pooled modes. -/
theorem delivery {live a p check session c plan r entry coins scripts rows model}
    (refs : References live) (source : SourceRows model p c.job r.recovery)
    (io : Services refs a p check session c plan r entry coins scripts rows) :
    ∀ pool trace s, RecoveryAt a p check session c plan entry pool coins scripts (r.shielded,rows) trace s →
      live s → At (a.recovery p check session pool c trace) s
        (fun out t => out = .ok r.recovery ∧ live t) := by
  intro pool trace s reached hs
  have own := io.traceOwned pool trace s reached hs
  have native := io.native pool trace s reached hs
  cases pool with
  | none => exact selected source refs native trace own hs
  | some pool =>
    exact parallel source refs native trace own (io.pool pool trace s reached hs) (poolPositive reached) hs

open NU8AttemptCapacity (BatchSetup BatchPoolAt BatchRecoveryAt batchRecovery)

/-- The enabled collector has a different prefix, but sends the same
recovery job through the same serial or pooled producer after its wire
barrier. Its trace and pool are the ones reached by that prefix. -/
structure BatchServices {live : World → Prop} (refs : References live) (a : BatchSetup)
    (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle) (check : Action) (mode : Parallel.SpendBatch.Mode)
    (bp : Parallel.Plan) (r : Answers) (entry : World) (coins : NU8Report.Document)
    (scripts : NU8Transparent.Collected) where
  traceOwned : ∀ pool rows trace s, BatchRecoveryAt a p h check mode bp entry pool coins scripts rows trace s →
    live s → refs.owns trace
  native : ∀ pool rows trace s, BatchRecoveryAt a p h check mode bp entry pool coins scripts rows trace s →
    live s → NativeSupply live p bp.owner.candidate.job r.recovery
  pool : ∀ pool rows trace s, BatchRecoveryAt a p h check mode bp entry (some pool) coins scripts rows trace s →
    live s → PoolIO live p pool bp.owner.candidate.job

theorem batch_delivery {live a p h check mode bp r entry coins scripts model}
    (refs : References live) (source : SourceRows model p bp.owner.candidate.job r.recovery)
    (io : BatchServices refs a p h check mode bp r entry coins scripts) :
    ∀ pool rows trace s, BatchRecoveryAt a p h check mode bp entry pool coins scripts rows trace s →
      live s → At (batchRecovery p bp pool trace) s (fun out t => out = .ok r.recovery ∧ live t) := by
  intro pool rows trace s reached hs
  have own := io.traceOwned pool rows trace s reached hs
  have native := io.native pool rows trace s reached hs
  cases pool with
  | none => exact selected source refs native trace own hs
  | some pool =>
    have positive : 0 < pool.plan.owner.limits.workers := by
      obtain ⟨_,_,_,_,_,_,_,_,atWire,_,_,_,_,_⟩ := reached.reached
      obtain ⟨_,_,atBegin,_,_⟩ := atWire.reached
      obtain ⟨_,_,_,_,_,_,atScript,_,_⟩ := atBegin.reached
      obtain ⟨_,_,started,_,_⟩ := atScript.reached
      cases started with
      | parallel _ opened => exact NU8ScriptSupply.pool_positive opened
    exact parallel source refs native trace own (io.pool pool rows trace s reached hs) positive hs

end Zcash.Runtime.NU8RecoverySupply
