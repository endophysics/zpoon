module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Economics.Recovery
public import Zcash.Experimental.NU8.Policy.Proofs
public import Zcash.Pools.Orchard.Recovery.ReplayProofs
public import Zcash.Primitives.Blake2b256.Proofs
public import Zcash.Primitives.Blake2b512.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics

open Zcash.Encoding.Fields Zcash.Types Zcash.Pools.Orchard
open Zcash.Validation.Historical (RecoveredOutput)
open Zcash.Validation.Historical.IronwoodRecovery (Entry)

private theorem byteEq {a b : ByteArray} (h : (a == b) = true) : a = b :=
  ByteArray.ext_iff.mpr (eq_of_beq (show (a.data == b.data) = true from h))

private theorem byteRefl (a : ByteArray) : (a == a) = true := by
  change (a.data == a.data) = true
  simp

private theorem localAnswer_eval (p : Recovery.Primitives) (op : Recovery.Operation) {b}
    (h : localAnswer op = some b) : op.eval (localPrimitives p) = some b := by
  have ock : "Zcash_Orchardock".toUTF8.size = 16 := by decide
  have kdf : "Zcash_OrchardKDF".toUTF8.size = 16 := by decide
  have expand : "Zcash_ExpandSeed".toUTF8.size = 16 := by decide
  cases op <;> simp_all [localAnswer, localPrimitives, Recovery.concreteAnswer,
    Recovery.Operation.eval, Recovery.concretePrimitives,
    Zcash.Primitives.Blake2b256.hash_eq_model, Zcash.Primitives.Blake2b512.hash_eq_model]

private theorem replayLocal_sound {p : Recovery.Primitives} {calls : List Recovery.Call}
    {a : α} {program : Recovery.Plan α}
    (truth : ∀ c ∈ calls, ∀ op : Recovery.Operation, localAnswer op = none → op.Valid →
      c.role = op.role → c.input = op.input → op.eval (localPrimitives p) = some c.output)
    (ok : replayLocal program calls = .ok a) : program.eval (localPrimitives p) = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp [replayLocal, Recovery.Plan.eval] at ok ⊢; exact ok
  | failed e => simp [replayLocal] at ok
  | request op next ih =>
    cases calls with
    | nil => simp [replayLocal] at ok
    | cons c cs =>
      rw [replayLocal] at ok
      split at ok
      · next associated =>
        obtain ⟨domain, role, input, width, localCheck⟩ := associated
        have answer : op.eval (localPrimitives p) = some c.output := by
          cases h : localAnswer op with
          | none => exact truth c (by simp) op h domain role input
          | some b =>
            have same : b = c.output := byteEq (by simpa [h] using localCheck)
            subst b
            exact localAnswer_eval p op h
        have tail := fun d member => truth d (List.mem_cons_of_mem _ member)
        simpa [Recovery.Plan.eval, answer, width] using ih c.output tail ok
      · contradiction

private theorem rows_sound {p : Recovery.Primitives} {raw : ByteArray} {digest : Hash32}
    {branch start : Nat} {actions : List WireV5.Action.View} {traces : List Recovery.Trace}
    {outputs : List RecoveredOutput}
    (truth : ∀ t ∈ traces, ∀ c ∈ t.calls, ∀ op : Recovery.Operation,
      localAnswer op = none → op.Valid → c.role = op.role → c.input = op.input →
        op.eval (localPrimitives p) = some c.output)
    (ok : checkRows raw digest branch start actions traces outputs = .ok ()) :
    traces.length = actions.length ∧ outputs.length = actions.length ∧
      ∀ {i : Nat} {a}, actions[i]? = some a →
        ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧ a.span.length = 820 ∧
          Entry (localPrimitives p) raw digest branch (start + i) a t o n := by
  induction actions generalizing start traces outputs with
  | nil => cases traces <;> cases outputs <;> simp [checkRows] at ok ⊢
  | cons a actions ih =>
    cases traces with
    | nil => cases outputs <;> simp [checkRows] at ok
    | cons t traces =>
      cases outputs with
      | nil => simp [checkRows] at ok
      | cons o outputs =>
        rw [checkRows] at ok
        split at ok
        · next bound =>
          cases ran : replayLocal (Recovery.plan (a.materialize raw)) t.calls with
          | error e => simp [ran] at ok
          | ok n =>
            rw [ran] at ok
            simp only at ok
            split at ok
            · contradiction
            · next sdk =>
              split at ok
              · contradiction
              · next summary =>
                obtain ⟨lenT, lenO, atIndex⟩ := ih (fun u mem => truth u (List.mem_cons_of_mem _ mem)) ok
                refine ⟨by simp [lenT], by simp [lenO], ?_⟩
                intro i act found
                cases i with
                | zero =>
                  have eq : a = act := Option.some.inj found
                  subst act
                  obtain ⟨block, epoch, ordinal, bytes, width⟩ := bound
                  have run := replayLocal_sound (truth t (by simp)) ran
                  exact ⟨t, o, n, rfl, rfl, width, block, epoch, ordinal, bytes,
                    Recovery.run_sound run, Decidable.not_not.mp sdk, Decidable.not_not.mp summary⟩
                | succ i =>
                  obtain ⟨u, v, note, atU, atV, width, entry⟩ := atIndex (i := i) found
                  exact ⟨u, v, note, atU, atV, width, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using entry⟩
        · contradiction

theorem checkRecovery_sound {prim : Recovery.Primitives} {job : RecoveryJob} {r : Replies}
    (truth : truthful prim r) (ok : checkRecovery job r = .ok ()) : RecoverySource prim job r := by
  unfold checkRecovery at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · next same =>
      split at ok
      · contradiction
      · next ready =>
        cases ran : checkRows job.source.bytes job.rawSha256 job.branchId 0 job.actions
            r.ironwoodRecovery r.recoveredOutputs with
        | error e => simp [ran, Except.mapError] at ok
        | ok u =>
          obtain ⟨traceCount, outputCount, aligned⟩ := rows_sound truth ran
          refine ⟨Decidable.not_not.mp same, by simpa using ready, traceCount, outputCount, ?_⟩
          intro i a found
          obtain ⟨t, o, n, ht, ho, width, entry⟩ := aligned found
          exact ⟨t,o,n,ht,ho,width,by simpa using entry⟩

/-- A concrete successful primitive conversation, with exact requests and
widths. This is a supported-domain premise, not a recovery-validity oracle. -/
inductive TraceRuns (p : Recovery.Primitives) : Recovery.Plan α → List Recovery.Call → α → Prop
  | done (a : α) : TraceRuns p (.done a) [] a
  | request (op : Recovery.Operation) (next : ByteArray → Recovery.Plan α)
      (c : Recovery.Call) (cs : List Recovery.Call) (a : α)
      (valid : op.Valid) (role : c.role = op.role) (input : c.input = op.input)
      (answer : op.eval (localPrimitives p) = some c.output)
      (width : c.output.size = op.width)
      (tail : TraceRuns p (next c.output) cs a) :
      TraceRuns p (.request op next) (c :: cs) a

theorem TraceRuns.replay {p : Recovery.Primitives} {program : Recovery.Plan α}
    {calls : List Recovery.Call} {a : α} (h : TraceRuns p program calls a) :
    replayLocal program calls = .ok a := by
  induction h with
  | done => rfl
  | request op next c cs a valid role input answer width tail ih =>
    have localCheck : (localAnswer op).all (fun expected => expected == c.output) = true := by
      cases h : localAnswer op with
      | none => simp
      | some b =>
        have same := Option.some.inj ((localAnswer_eval p op h).symm.trans answer)
        subst b
        simpa using byteRefl c.output
    simp [replayLocal, valid, role, input, width, localCheck, ih]

/-- Exactly one successful trace and projected note per ordered Action. -/
inductive CompleteRows (p : Recovery.Primitives) (raw : ByteArray) (digest : Hash32)
    (branch : Nat) : Nat → List WireV5.Action.View → List Recovery.Trace →
      List RecoveredOutput → Prop
  | nil (i) : CompleteRows p raw digest branch i [] [] []
  | cons (i a actions t traces o outputs n)
      (block : t.rawSha256 = digest) (epoch : t.branchId = branch) (index : t.actionIndex = i)
      (original : t.action = a.span.extract raw) (width : a.span.length = 820)
      (execution : TraceRuns p (Recovery.plan (a.materialize raw)) t.calls n)
      (sdk : t.sdkPlaintext = n.plaintext) (projected : o = n.project i)
      (tail : CompleteRows p raw digest branch (i + 1) actions traces outputs) :
      CompleteRows p raw digest branch i (a :: actions) (t :: traces) (o :: outputs)

theorem CompleteRows.check {p raw digest branch i actions traces outputs}
    (h : CompleteRows p raw digest branch i actions traces outputs) :
    checkRows raw digest branch i actions traces outputs = .ok () := by
  induction h with
  | nil => rfl
  | cons i a actions t traces o outputs n block epoch index original width execution sdk projected tail ih =>
    simp [checkRows, block, epoch, index, original, width, execution.replay, sdk, projected, ih]

theorem checkRecovery_complete {p : Recovery.Primitives} {job : RecoveryJob} {r : Replies}
    (same : r.job = job) (ready : job.ready = true)
    (rows : CompleteRows p job.source.bytes job.rawSha256 job.branchId 0 job.actions
      r.ironwoodRecovery r.recoveredOutputs) : checkRecovery job r = .ok () := by
  simp [checkRecovery, same, ready, rows.check, Except.mapError]

/-- Frame-exact V7 projection: recovery takes the resolved joined Ironwood
owner, including its original occurrence ordering, not a reconstructed DTO. -/
theorem recoveryJob_v7 (p : Policy.Prepared) (row : Coins.Resolved)
    (v : Zcash.Transaction.Digest.V7.Joined) (roots)
    (first : p.proposal.rows.head? = some row) (body : row.frame.body = .modern v roots) :
    (recoveryJob p).source = row.frame.request.source ∧
    (recoveryJob p).actions = v.shielded.ironwood.elim [] (fun x => x.body.effects.actions) ∧
    (recoveryJob p).ready = true := by
  simp [recoveryJob, first, body]

theorem recoveryJob_v5 (p : Policy.Prepared) (row : Coins.Resolved) (b)
    (first : p.proposal.rows.head? = some row) (body : row.frame.body = .old (.v5 b)) :
    (recoveryJob p).source = row.frame.request.source ∧ (recoveryJob p).actions = [] ∧
    (recoveryJob p).ready = true := by
  simp [recoveryJob, first, body]

/-- The V6 wire association is recovered from the independent source relation
for the very same first resolved frame. -/
theorem recoveryJob_v6 (p : Policy.Prepared) (row : Coins.Resolved)
    (v : Zcash.Transaction.V6.View) (id : Zcash.Transaction.Identity.V6.TxId)
    (first : p.proposal.rows.head? = some row)
    (frame : row.frame = ⟨row.frame.request, Coins.digestPoint id.raw,
      .old (.v6 (Zcash.Validation.Historical.V6Projection.fields v))⟩)
    (source : Zcash.Transaction.Identity.V6.ExactDigest Zcash.Primitives.Blake2b256.Model.hash
      row.frame.request.source id v) :
    (recoveryJob p).source = row.frame.request.source ∧
    (recoveryJob p).actions = v.ironwood.actions ∧ (recoveryJob p).ready = true := by
  have parsed := (Zcash.Transaction.V6.decodeExact_view_iff _ _).mpr source.1
  have body : row.frame.body = .old (.v6 (Zcash.Validation.Historical.V6Projection.fields v)) :=
    congrArg Coins.Frame.body frame
  simp [recoveryJob, first, body, parsed]

theorem recoveryJob_v7_original (p : Policy.Prepared) (row : Coins.Resolved)
    (v : Zcash.Transaction.Digest.V7.Joined) (roots)
    (first : p.proposal.rows.head? = some row)
    (original : Coins.Original p.request.parameters row.frame.request row.frame)
    (body : row.frame.body = .modern v roots) :
    Zcash.Transaction.Digest.V7.Source row.frame.request.source v ∧
    (recoveryJob p).actions = v.shielded.ironwood.elim [] (fun x => x.body.effects.actions) := by
  obtain ⟨out, computed, view, _, _⟩ := original.modern body
  have source := computed.ready.original
  rw [view] at source
  exact ⟨source, (recoveryJob_v7 p row v roots first body).2.1⟩

/-- Both V7 role-specific owners, including the authorizing payload, use the
same backing bytes as the full original resolved coinbase occurrence. -/
theorem recoveryJob_v7_owner (p : Policy.Prepared) (row : Coins.Resolved)
    (v : Zcash.Transaction.Digest.V7.Joined) (roots)
    (owner : Zcash.Transaction.V7.Shielded.Owned Zcash.Transaction.V7.Shielded.Protocol.View)
    (first : p.proposal.rows.head? = some row)
    (original : Coins.Original p.request.parameters row.frame.request row.frame)
    (body : row.frame.body = .modern v roots) (iron : v.shielded.ironwood = some owner) :
    (recoveryJob p).actions = owner.body.effects.actions ∧
    owner.owner.effectCursor.bytes = (recoveryJob p).source.bytes ∧
    owner.owner.authCursor.bytes = (recoveryJob p).source.bytes ∧
    owner.owner.Original v.envelope 4 := by
  obtain ⟨source, actions⟩ := recoveryJob_v7_original p row v roots first original body
  have selection := source.shielded.ironwood
  rw [iron] at selection
  have ownerOriginal := selection.1
  have envelopeEq : owner.owner.envelope = v.envelope :=
    ownerOriginal.2.1.trans source.shieldedEnvelope
  obtain ⟨_, wire, _⟩ := source.envelope
  have backing : owner.owner.envelope.cursor.bytes = row.frame.request.source.bytes := by
    rw [envelopeEq, wire.1]
  refine ⟨by simpa [iron] using actions, ?_, ?_, by simpa [source.shieldedEnvelope] using ownerOriginal⟩
  · simpa [Zcash.Transaction.V7.Shielded.Owner.effectCursor,
      Zcash.Transaction.V7.Envelope.payloadCursor, (recoveryJob_v7 p row v roots first body).1] using backing
  · simpa [Zcash.Transaction.V7.Shielded.Owner.authCursor,
      Zcash.Transaction.V7.Envelope.payloadCursor, (recoveryJob_v7 p row v roots first body).1] using backing

private theorem originalV6 {params : Coins.Parameters} {x : Coins.Occurrence} {f : Coins.Frame}
    {b : Zcash.Validation.Historical.V6Projection.Body}
    (original : Coins.Original params x f) (body : f.body = .old (.v6 b)) :
    ∃ (v : Zcash.Transaction.V6.View) (id : Zcash.Transaction.Identity.V6.TxId),
      f = ⟨x, Coins.digestPoint id.raw, .old (.v6 (Zcash.Validation.Historical.V6Projection.fields v))⟩ ∧
      Zcash.Transaction.Identity.V6.ExactDigest Zcash.Primitives.Blake2b256.Model.hash x.source id v ∧
      b = Zcash.Validation.Historical.V6Projection.fields v := by
  rcases original with old | ⟨out, marker, computed, frame⟩
  · cases old with
    | v5 v id marker budget selection epoch branch source => cases body
    | v6 v id marker budget selection epoch branch earlier source =>
      cases body
      exact ⟨v, id, rfl, source, rfl⟩
  · rw [frame] at body
    cases body

theorem recoveryJob_v6_original (p : Policy.Prepared) (row : Coins.Resolved)
    (b : Zcash.Validation.Historical.V6Projection.Body)
    (first : p.proposal.rows.head? = some row)
    (original : Coins.Original p.request.parameters row.frame.request row.frame)
    (body : row.frame.body = .old (.v6 b)) :
    ∃ (v : Zcash.Transaction.V6.View) (id : Zcash.Transaction.Identity.V6.TxId),
      Zcash.Transaction.Identity.V6.ExactDigest Zcash.Primitives.Blake2b256.Model.hash
        row.frame.request.source id v ∧ b = Zcash.Validation.Historical.V6Projection.fields v ∧
      (recoveryJob p).actions = v.ironwood.actions := by
  obtain ⟨v, id, frame, source, fields⟩ := originalV6 original body
  exact ⟨v, id, source, fields, (recoveryJob_v6 p row v id first frame source).2.1⟩

/-- A genuinely prepared block always has a decodable first resolved
occurrence, so `ready` is not a new consensus condition. -/
theorem recoveryJob_prepared_ready {sha q p} (prepared : Policy.PreparedFrom sha q p) :
    (recoveryJob p).ready = true := by
  have nonempty : p.block.view.transactions ≠ [] := by
    rw [prepared.view]
    exact prepared.flight.policy.nonempty
  cases txs : p.block.view.transactions with
  | nil => exact False.elim (nonempty txs)
  | cons tx rest =>
    have hit : p.block.view.transactions[0]? = some tx := by simp [txs]
    obtain ⟨_, _, row, resolved, _, _, _, _, _, found, _, _, _, _, original, _, _⟩ :=
      prepared.original hit
    have first : p.proposal.rows.head? = some resolved := by
      cases rows : p.proposal.rows with
      | nil => simp [rows] at found
      | cons head tail => simpa [rows] using found
    have original' : Coins.Original p.request.parameters resolved.frame.request resolved.frame := by
      rw [original.request]
      exact original
    cases body : resolved.frame.body with
    | modern v roots => exact (recoveryJob_v7 p resolved v roots first body).2.2
    | old b =>
      cases b with
      | v5 b => exact (recoveryJob_v5 p resolved b first body).2.2
      | v6 b =>
        obtain ⟨v, id, frame, source, _⟩ := originalV6 original' body
        exact (recoveryJob_v6 p resolved v id first frame source).2.2

theorem checkRecovery_stale (job : RecoveryJob) (r : Replies)
    (stale : r.job.generation ≠ job.generation) :
    checkRecovery job r = .error (.stale "recovery") := by
  simp [checkRecovery, stale]

theorem recoveryJob_empty (p : Recovery.Primitives) (job : RecoveryJob) (r : Replies)
    (empty : job.actions = []) (truth : truthful p r)
    (ok : checkRecovery job r = .ok ()) :
    r.ironwoodRecovery = [] ∧ r.recoveredOutputs = [] := by
  have source := checkRecovery_sound truth ok
  exact ⟨by simpa [empty] using source.traceCount,
    by simpa [empty] using source.outputCount⟩

/-- The job's operational binding and revision are derived, not provider data. -/
theorem recoveryJob_binding (p : Policy.Prepared) :
    (recoveryJob p).binding = Authorization.Legacy.binding p.flight.context.profile p.request ∧
    (recoveryJob p).generation = p.request.parameters.job ∧
    (recoveryJob p).rawSha256 = p.block.fingerprint ∧
    (recoveryJob p).branchId = p.request.parameters.epoch ∧
    (recoveryJob p).revision = revision := by
  simp [recoveryJob]

end Zcash.Experimental.NU8.Economics
