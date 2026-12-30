module

public import Zcash.Experimental.NU8.Acceptance.TransparentProofs
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedSource
public import Zcash.Experimental.NU8.Authorization.LegacyReplayProofs
public import Zcash.Experimental.NU8.Policy.SigopsProofs
public import Zcash.Experimental.NU8.Acceptance.AuthorizationPQSource
public import Zcash.Experimental.NU8.Acceptance.AuthorizationOldSource

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.AuthorizationProgress

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script Zcash.Validation.Historical

/-- PQ capability and source validity for one resolved occurrence, expressed
without invoking the aggregate support checker. -/
def PQRowValid (r : Coins.Resolved) (signed : Option Zcash.Transaction.Digest.V7.Computed) : Prop :=
  match r.frame.body, signed with
  | .old _, none => True
  | .modern v _, some s =>
    match v.transparent with
    | none => r.spent = []
    | some t =>
      let sites := Zcash.Transaction.V7.Transparent.sites t .pq
      let coins := r.spent.drop t.body.effects.inputs.length
      Zcash.Transaction.V7.Transparent.PQCreationValid t ∧
      Zcash.Transaction.V7.Transparent.PQNonNullValid t ∧
      Zcash.Transaction.V7.Transparent.CoinbaseInputsValid t ∧
      Zcash.Transaction.V7.Transparent.VariantsValid t .pq ∧
      sites.length = t.body.effects.pqInputs.length ∧
      r.spent.length = t.body.effects.inputs.length + sites.length ∧
      (Zcash.Transaction.V7.Transparent.sites t .legacy).length + sites.length ≤ s.result.signatures.length ∧
      (∀ site ∈ sites, site.record.info.length = 1) ∧
      ∀ pair ∈ sites.zip coins, pair.2.point = pair.1.input.data.previousOutput ∧
        ∃ o, pair.2.payload = .pq o ∧ o.format = 0 ∧ o.scheme = 1
  | _, _ => False

theorem pq_row_complete {r signed} (h : PQRowValid r signed) :
    PQ.supportedRow r signed = true := by
  cases body : r.frame.body with
  | old b =>
    cases signed <;> simp_all [PQRowValid, PQ.supportedRow]
  | modern v roots =>
    cases signed with
    | none => simp [PQRowValid, body] at h
    | some s =>
      cases transparent : v.transparent with
      | none => simpa [PQRowValid, PQ.supportedRow, body, transparent] using h
      | some t =>
        simp only [PQRowValid, body, transparent] at h
        obtain ⟨creation, nonnull, coinbase, variants, sites, coins, messages, info, paired⟩ := h
        have coinCheck : (Zcash.Transaction.V7.Transparent.sites t .pq |>.zip
            (r.spent.drop t.body.effects.inputs.length)).all
            (fun (site, coin) => PQ.supportedCoin site coin) = true := by
          apply List.all_eq_true.mpr
          intro pair member
          obtain ⟨point, o, payload, format, scheme⟩ := paired pair member
          simp [PQ.supportedCoin, point, payload, format, scheme]
        simp [PQ.supportedRow, body, transparent, creation, nonnull, coinbase, variants,
          sites, coins, List.all_eq_true, coinCheck]
        exact ⟨by simpa [sites] using messages, info⟩

/-- The legacy and PQ traces are ordered by the demands of the actual proposal.
Their big-step executions describe the primitive events, not a replay result. -/
structure ModernInputs (p : Policy.Prepared) (build : PQ.Build) (a : Policy.Answers) : Prop where
  legacyScope : a.legacy.scope = Legacy.binding p.flight.context.profile p.request
  legacyOrder : a.legacy.records.map Legacy.Record.input = Legacy.jobs p.proposal
  legacyRun : ∀ r ∈ a.legacy.records, Legacy.Execution r (.ok ())
  pqRowsLength : p.proposal.rows.length = p.proposal.signatures.length
  pqRowsSupported : ∀ pair ∈ p.proposal.rows.zip p.proposal.signatures,
    PQRowValid pair.1 pair.2
  pqScope : a.pq.session = ⟨Legacy.binding p.flight.context.profile p.request, build⟩
  pqOrder : a.pq.records.map PQ.Record.input = PQ.jobs p.proposal
  pqRun : ∀ r ∈ a.pq.records, PQRecordSource a.pq.session r

/-- Independent source binding for an individual resource-accounting row. -/
def RowFormat (x : Policy.Tx) (r : Coins.Resolved) : Prop :=
  match x, r.frame.body with
  | .old _, .old _ => True
  | .v7 original, .modern view _ =>
    original.envelope = view.envelope ∧ original.transparent = view.transparent ∧
    view.envelope.cursor = r.frame.request.source ∧
    ∀ t ∈ view.transparent, t.owner.envelope = view.envelope ∧
      t.body.effects.inputs.length = (t.body.auth.map (·.legacy) |>.getD []).length
  | _, _ => False

structure ResourceRow (source : Zcash.Encoding.Fields.Cursor) (i : Nat)
    (x : Policy.Tx) (r : Coins.Resolved) : Prop where
  scripts : Policy.scripts x = Policy.scripts (Policy.Tx.ofFrame r.frame)
  ordinal : r.frame.request.ordinal = i
  bytes : r.frame.request.source.bytes = source.bytes
  valid : r.frame.request.source.Valid
  begins : source.position ≤ r.frame.request.source.position
  ends : r.frame.request.source.limit ≤ source.limit
  points : r.spent.map Coins.Coin.point =
    (if (Policy.scripts x).coinbase then [] else
      (Policy.scripts x).inputs.map Prod.fst ++ (Policy.scripts x).pqInputs)
  format : RowFormat x r
  legacy : ∀ c ∈ r.spent.take (if (Policy.scripts x).coinbase then 0 else
      (Policy.scripts x).inputs.length), ∃ o, c.payload = .legacy o

theorem resource_row_complete {source i x r} (h : ResourceRow source i x r) :
    Policy.rowAgrees source i x r = true := by
  have kinds : (r.spent.take (if (Policy.scripts x).coinbase then 0 else
      (Policy.scripts x).inputs.length)).all
      (fun c => match c.payload with | .legacy _ => true | .pq _ => false) = true := by
    apply List.all_eq_true.mpr
    intro c member
    obtain ⟨o, payload⟩ := h.legacy c member
    simp [payload]
  have format : (match x, r.frame.body with
    | .old _, .old _ => true
    | .v7 original, .modern view _ =>
      decide (original.envelope = view.envelope ∧ original.transparent = view.transparent ∧
        view.envelope.cursor = r.frame.request.source) &&
      view.transparent.all (fun t => decide (t.owner.envelope = view.envelope ∧
        t.body.effects.inputs.length = (t.body.auth.map (·.legacy) |>.getD []).length))
    | _, _ => false) = true := by
    cases x with
    | old x =>
      cases body : r.frame.body with
      | old b => simp
      | modern view roots =>
        have bad := h.format
        simp [RowFormat, body] at bad
    | v7 x =>
      cases body : r.frame.body with
      | old b =>
        have bad := h.format
        simp [RowFormat, body] at bad
      | modern view roots =>
        have good := h.format
        simp only [RowFormat, body] at good
        obtain ⟨envelope, transparent, cursor, owners⟩ := good
        cases present : view.transparent with
        | none => simp [envelope, transparent, cursor, present]
        | some t =>
          have owner := owners t (by simp [present])
          simp [envelope, transparent, cursor, present, owner]
  unfold Policy.rowAgrees
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, kinds⟩
  · exact decide_eq_true ⟨h.scripts, h.ordinal, h.bytes, h.valid, h.begins, h.ends, h.points⟩
  · cases x <;> cases body : r.frame.body <;>
      simp only [body] at format ⊢ <;> exact format

/-- Exact resource checks for the same source and same ordered records. -/
structure Resources (p : Policy.Prepared) (a : Policy.Answers) : Prop where
  rowCount : p.flight.transactions.length = p.proposal.rows.length
  rowSource : ∀ item ∈ ((p.flight.transactions.zip p.proposal.rows).zipIdx),
    ResourceRow p.flight.context.source item.2 item.1.1 item.1.2
  valid : p.flight.context.source.Valid
  disjoint : PQ.Within p.flight.context.source.position p.flight.context.source.limit
    (a.pq.records.map PQ.Record.resource)
  original : ∀ r ∈ a.pq.records,
    r.input.script = r.input.span.extract p.flight.context.source.bytes
  limit : Policy.staticLegacy p.flight.transactions + (p.proposal.rows.map Policy.p2shRow).sum +
    (a.pq.records.map fun r => r.resource.sigops).sum ≤ 20000
  dynamicCovered : (a.pq.records.map fun r => r.resource.dynamic).sum ≤
    (a.pq.records.map fun r => r.input.span.length).sum / 7812
  covered : (a.pq.records.map fun r => r.input.span.length).sum ≤ p.flight.context.source.remaining
  dynamicBytes : (a.pq.records.map fun r => r.resource.dynamic).sum ≤
    p.flight.context.source.remaining / 7812
  dynamicMax : (a.pq.records.map fun r => r.resource.dynamic).sum ≤ 256

theorem within_bounds {lo hi xs} (h : PQ.Within lo hi xs) : lo ≤ hi := by
  induction h with
  | nil bound => exact bound
  | cons before valid tail ih => exact Nat.le_trans before (Nat.le_trans valid ih)

theorem intervals_complete {source : Zcash.Encoding.Fields.Cursor} {lo records}
    (within : PQ.Within lo source.limit (records.map PQ.Record.resource))
    (original : ∀ r ∈ records, r.input.script = r.input.span.extract source.bytes) :
    Policy.intervals source lo records = true := by
  induction records generalizing lo with
  | nil =>
    cases within with
    | nil bound => simpa [Policy.intervals] using bound
  | cons r rs ih =>
    simp only [List.map_cons] at within
    cases within with
    | cons before valid tail =>
      have later := ih tail (fun x mem => original x (by simp [mem]))
      have bound : r.input.span.stop ≤ source.limit := within_bounds tail
      change lo ≤ r.input.span.start at before
      change r.input.span.start ≤ r.input.span.stop at valid
      change PQ.Within r.input.span.stop source.limit (rs.map PQ.Record.resource) at tail
      change Policy.intervals source r.input.span.stop rs = true at later
      simp [Policy.intervals, before, valid, bound, original r (by simp), later]

def charges (p : Policy.Prepared) (a : Policy.Answers) : Policy.Charges :=
  ⟨Policy.staticLegacy p.flight.transactions, (p.proposal.rows.map Policy.p2shRow).sum,
    (a.pq.records.map fun r => r.resource.sigops).sum,
    (a.pq.records.map fun r => r.resource.dynamic).sum,
    (a.pq.records.map fun r => r.input.span.length).sum⟩

theorem pair_complete {occ tx previous i wires coins outs jobs}
    (h : OldScript.Paired occ tx previous i wires coins outs jobs) :
    OldScript.pair occ tx previous i wires coins outs = .ok jobs := by
  induction h with
  | nil => rfl
  | cons point rest ih => simp [OldScript.pair, point, ih, bind, Except.bind, pure, Except.pure]

theorem row_complete {epoch r jobs} (h : OldScript.RowCoverage epoch r jobs) :
    OldScript.jobsFor epoch r = .ok jobs := by
  cases h with
  | modern decoded => simp [OldScript.jobsFor, decoded, bind, Except.bind, pure, Except.pure]
  | coinbase d decoded branch cb empty =>
    simp [OldScript.jobsFor, decoded, branch, cb, empty, bind, Except.bind, pure, Except.pure]
  | spends d previous jobs decoded branch cb projected paired =>
    simp [OldScript.jobsFor, decoded, branch, cb, projected, pair_complete paired,
      bind, Except.bind]

theorem rows_complete {epoch rows jobs} (h : OldScript.RowsCoverage epoch rows jobs) :
    OldScript.planRows epoch rows = .ok jobs := by
  induction h with
  | nil => rfl
  | cons first tail ih => simp [OldScript.planRows, row_complete first, ih, bind, Except.bind, pure, Except.pure]

theorem old_scan_complete {hash prim jobs records}
    (h : OldScript.Covered hash prim jobs records)
    (wire : ∀ j ∈ jobs, j.tx.Wire) : OldScript.scan hash jobs records = .ok () := by
  induction h with
  | nil => rfl
  | @cons j r js rs input covered ih =>
    obtain ⟨occ, index, eval, truth, digest⟩ := input
    have replay := (ScriptExecution.replay_exact j.signing j.input j.wire j.coin r.events (.ok ())).mpr
      (by simpa only [OldScript.Job.signing_bytes] using eval)
    have checked := j.signing_complete (wire j (by simp)) digest
    have tail := ih (fun x mem => wire x (by simp [mem]))
    simp [OldScript.scan, OldScript.program, occ, index, replay, checked, tail,
      bind, Except.bind, Except.mapError]

theorem old_complete {hash prim p t} (source : OldScript.Source hash prim p t) :
    OldScript.finish hash p t = .ok () := by
  obtain ⟨scope, jobs, rows, covered⟩ := source
  have plan := rows_complete rows
  have scan := old_scan_complete covered rows.wire
  simp [OldScript.finish, scope, OldScript.plan, plan, scan, bind, Except.bind]

theorem transparent_complete {p build answers old prim}
    (inputs : ModernInputs p build answers) (resources : Resources p answers)
    (historical : OldSource Zcash.Primitives.Blake2b256.Model.hash prim p old) :
    Transparent.check p build answers old = .ok
      ⟨p.flight.context, p.block.fingerprint, p.block.headerId, charges p answers⟩ := by
  have legacy : Legacy.scan (Legacy.jobs p.proposal) answers.legacy.records = .ok () :=
    (Legacy.scan_success ..).mpr ⟨inputs.legacyOrder, inputs.legacyRun⟩
  have pq : PQ.scan answers.pq.session (PQ.jobs p.proposal) answers.pq.records = .ok () :=
    (PQ.scan_success ..).mpr ⟨inputs.pqOrder,
      fun r member => (inputs.pqRun r member).execution_complete⟩
  have supported : PQ.supported p.proposal = true := by
    simp only [PQ.supported, inputs.pqRowsLength, decide_true, Bool.true_and, List.all_eq_true]
    intro pair member
    exact pq_row_complete (inputs.pqRowsSupported pair member)
  have rows : Policy.rowsAgree p.flight.context.source p.flight.transactions p.proposal.rows = true := by
    simp only [Policy.rowsAgree, resources.rowCount, decide_true, Bool.true_and, List.all_eq_true]
    intro item member
    exact resource_row_complete (resources.rowSource item member)
  have intervals := intervals_complete resources.disjoint resources.original
  have cost := Policy.charge_complete rows supported inputs.pqOrder
    resources.valid intervals resources.limit
  have historic := old_complete historical.coverage
  simp [Transparent.check, Policy.finish, Legacy.finish, inputs.legacyScope, legacy,
    PQ.finish, supported, ← inputs.pqScope, pq, cost, charges, historic,
    bind, Except.bind, pure, Except.pure, Except.mapError]

/-- Truthfulness is a separate per-event provider condition, including false
verification answers. It is not needed to replay the independently valid
traces, but supplies the native meanings in the established soundness result. -/
theorem transparent_complete_source {sha q p a build answers old}
    (prepared : Policy.PreparedFrom sha q p)
    (truth : Transparent.Truthful a build answers old)
    (inputs : ModernInputs p build answers) (resources : Resources p answers)
    (historical : OldSource Zcash.Primitives.Blake2b256.Model.hash a.script p old) :
    Transparent.Source sha q a build answers old p
      ⟨p.flight.context, p.block.fingerprint, p.block.headerId, charges p answers⟩ :=
  Transparent.check_sound prepared truth (transparent_complete inputs resources historical)

/-- A response is realizable when every associated individual receipt reports
its primitive's truth value, including false results. -/
def TruthfulReceipt (meaning : MixedShielded.CallMeaning) (j : MixedShielded.Job)
    (e : MixedShielded.Evidence) : Prop :=
  ∀ r ∈ e.receipts, (r.accepted = true ↔ meaning j r.call)

theorem truthful_false {meaning j e} (h : TruthfulReceipt meaning j e)
    {r} (mem : r ∈ e.receipts) : r.accepted = false ↔ ¬ meaning j r.call := by
  cases accepted : r.accepted with
  | false => simp [accepted, ← h r mem]
  | true => simp [accepted, ← h r mem]

inductive ShieldedReplies (meaning : MixedShielded.CallMeaning) :
    List MixedShielded.Job → List MixedShielded.Evidence → Prop where
  | nil : ShieldedReplies meaning [] []
  | cons : MixedShielded.association j e = true → TruthfulReceipt meaning j e →
      (∀ r ∈ e.receipts, meaning j r.call) → ShieldedReplies meaning js es →
      ShieldedReplies meaning (j :: js) (e :: es)

/-- Availability is required only for each actually demanded job. The
resulting ordered response vector is constructed, never assumed as a schedule. -/
theorem shielded_realize {meaning : MixedShielded.CallMeaning} (jobs : List MixedShielded.Job)
    (available : ∀ j ∈ jobs, ∃ e, MixedShielded.association j e = true ∧
      TruthfulReceipt meaning j e ∧ ∀ r ∈ e.receipts, meaning j r.call) :
    ∃ es, ShieldedReplies meaning jobs es := by
  induction jobs with
  | nil => exact ⟨[], .nil⟩
  | cons j js ih =>
    obtain ⟨e, assoc, truth, valid⟩ := available j (by simp)
    obtain ⟨es, rest⟩ := ih (fun job mem => available job (by simp [mem]))
    exact ⟨e :: es, .cons assoc truth valid rest⟩

theorem shielded_scan_complete {meaning js es} (h : ShieldedReplies meaning js es) :
    MixedShielded.scan js es = .ok () := by
  induction h with
  | nil => rfl
  | cons assoc truth valid rest ih =>
    have all : _ := List.all_eq_true.mpr (fun r mem => (truth r mem).mpr (valid r mem))
    simp [MixedShielded.scan, assoc, all, ih]

theorem shielded_finish_complete {meaning plan es}
    (h : ShieldedReplies meaning (MixedShielded.jobs plan) es) (addresses : MixedShielded.Addresses plan es)
    (actions : MixedShielded.actionOwners plan.prepared none MixedShielded.Evidence.action?
      0 (MixedShielded.jobs plan) es = true) :
    MixedShielded.finish plan es = .ok () := by
  simp [MixedShielded.finish,shielded_scan_complete h,addresses.owners,actions,bind,Except.bind]

namespace ShieldedPreparation

open MixedShielded Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V7

theorem previous_complete {coins outputs} (h : LegacyPrevious coins outputs) :
    coins.mapM (fun (c : Coins.Coin) => (match c.payload with
      | .legacy o => .ok ⟨o.value, o.scriptPubKey⟩
      | .pq _ => .error "oldSpentKind" : Except String Output)) = .ok outputs := by
  induction h with
  | nil => rfl
  | cons payload rest ih => simp [List.mapM_cons, payload, ih, bind, Except.bind, pure, Except.pure]

theorem message_complete {v : OldView} {outputs : List Output} {message : Digest}
    (wire : v.Wire) (h : v.CommonMessage Model.hash outputs message) :
    v.checkedMessage Model.hash outputs = .ok message := by
  cases v with
  | v5 view =>
    have ok := (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff
      Model.hash _ wire ⟨message⟩).mpr h
    simp [ActionAuthorization.TxView.checkedMessage, ok, Except.map, Except.mapError]
  | v6 view =>
    have ok := (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff
      Model.hash _ wire ⟨message⟩).mpr h
    simp [ActionAuthorization.TxView.checkedMessage, ok, Except.map, Except.mapError]

/-- Each constructor fixes the original occurrence and its resolved inputs.
Modern bundle sizing and signature allocation are independent source facts. -/
inductive RowReady (cut : Fees.Cut) (i : Nat) :
    Block.Wire.Tx → Coins.Resolved → Option Computed → Prop where
  | old5 (v : Zcash.Transaction.V5.View) (r : Coins.Resolved) (b : Fees.LegacyBody)
      (outputs : List Output) (message : Digest)
      (ord : r.frame.request.ordinal = i)
      (src : r.frame.request.source = (Block.Wire.Tx.old (.v5 v)).source)
      (body : r.frame.body = .old b)
      (previous : LegacyPrevious r.spent outputs)
      (wire : (ActionAuthorization.TxView.v5 v).Wire)
      (digest : (ActionAuthorization.TxView.v5 v).CommonMessage Model.hash outputs message) :
      RowReady cut i (.old (.v5 v)) r none
  | old6 (v : Zcash.Transaction.V6.View) (r : Coins.Resolved) (b : Fees.LegacyBody)
      (outputs : List Output) (message : Digest)
      (ord : r.frame.request.ordinal = i)
      (src : r.frame.request.source = (Block.Wire.Tx.old (.v6 v)).source)
      (body : r.frame.body = .old b)
      (previous : LegacyPrevious r.spent outputs)
      (wire : (ActionAuthorization.TxView.v6 v).Wire)
      (digest : (ActionAuthorization.TxView.v6 v).CommonMessage Model.hash outputs message) :
      RowReady cut i (.old (.v6 v)) r none
  | modern (v : Zcash.Transaction.V7.Envelope.View) (r : Coins.Resolved)
      (view roots s)
      (ord : r.frame.request.ordinal = i)
      (src : r.frame.request.source = (Block.Wire.Tx.v7 v).source)
      (body : r.frame.body = .modern view roots)
      (envelope : s.view.envelope = { v with cursor := (Block.Wire.Tx.v7 v).source })
      (frame : view.envelope = { v with cursor := (Block.Wire.Tx.v7 v).source })
      (txid : s.result.txid = roots.txid) (auth : s.result.auth = roots.auth)
      (allowed : Shielded.CoinbaseAllowed s.view)
      (counts : ∀ t ∈ Shielded.required s.view, t.Counts)
      (sized : ∀ t ∈ Shielded.required s.view, Shielded.Sized t)
      (length : (Shielded.messages s).length =
        ((Shielded.required s.view).flatMap Shielded.Required.sites).length) :
      RowReady cut i (.v7 v) r (some s)

inductive RowsReady (cut : Fees.Cut) :
    Nat → List Block.Wire.Tx → List Coins.Resolved → List (Option Computed) → Prop where
  | nil : RowsReady cut i [] [] []
  | cons : RowReady cut i tx r sig → RowsReady cut (i+1) txs rs sigs →
      RowsReady cut i (tx :: txs) (r :: rs) (sig :: sigs)

theorem row_complete {cut i tx r sig} (h : RowReady cut i tx r sig) :
    ∃ result, MixedShielded.row cut i tx r sig = .ok result := by
  cases h with
  | old5 v r b outputs message ord src body previous wire digest =>
    have prev : MixedShielded.previous r = .ok outputs := previous_complete previous
    have msg := message_complete wire digest
    refine ⟨.old ⟨i,r,.v5 v,outputs,message,pools (.v5 v)⟩, ?_⟩
    simp [MixedShielded.row, ord, src, body, MixedShielded.old, prev, msg,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  | old6 v r b outputs message ord src body previous wire digest =>
    have prev : MixedShielded.previous r = .ok outputs := previous_complete previous
    have msg := message_complete wire digest
    refine ⟨.old ⟨i,r,.v6 v,outputs,message,pools (.v6 v)⟩, ?_⟩
    simp [MixedShielded.row, ord, src, body, MixedShielded.old, prev, msg,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  | modern v r view roots s ord src body envelope frame txid auth allowed counts sized length =>
    obtain ⟨bs, allocated, _⟩ := Shielded.allocate_complete _ _ sized length
    refine ⟨.modern (bs.map (Shielded.job cut s)), ?_⟩
    simp [MixedShielded.row, ord, src, body, envelope, frame, txid, auth,
      Shielded.schedule, allowed, allocated, Except.map]
    split <;> simp_all

theorem rows_complete {cut i txs rs sigs} (h : RowsReady cut i txs rs sigs) :
    ∃ result, MixedShielded.rows cut i txs rs sigs = .ok result := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons first tail ih =>
    obtain ⟨front, hf⟩ := row_complete first
    obtain ⟨back, hb⟩ := ih
    exact ⟨front :: back, by simp [MixedShielded.rows, hf, hb, bind, Except.bind, pure, Except.pure]⟩

theorem prepare_complete {p : Policy.Prepared}
    (h : RowsReady p.request.parent.economics.cut 0 p.block.view.transactions
      p.proposal.rows p.proposal.signatures) :
    ∃ plan, MixedShielded.prepare p = .ok plan := by
  obtain ⟨result, built⟩ := rows_complete h
  exact ⟨⟨p,result⟩, by simp [MixedShielded.prepare, built, bind, Except.bind, pure, Except.pure]⟩

/-- Source decomposition of the digest vector into each bundle's local sites
and its separate binding site. -/
inductive Allocation :
    List Shielded.Required → List Digest → List Shielded.Bundle → Prop where
  | nil : Allocation [] [] []
  | cons {t ts segment binding rest bs}
      (length : segment.length = t.localSites.length)
      (tail : Allocation ts rest bs) :
      Allocation (t :: ts) (segment ++ binding :: rest)
        (Shielded.fill t segment binding :: bs)

theorem allocation_complete {ts ds bs} (h : Allocation ts ds bs) :
    Shielded.allocate ts ds = some bs := by
  induction h with
  | nil => rfl
  | @cons t ts segment binding rest bs length tail ih =>
    simp [Shielded.allocate, ← length, ih]

/-- Every prescribed row retains its exact original transaction, resolved
coins, digest, and allocated site vector. No scheduling result is assumed. -/
inductive RowPlanned (cut : Fees.Cut) (i : Nat) :
    Block.Wire.Tx → Coins.Resolved → Option Computed → MixedShielded.Row → Prop where
  | old5 (v : Zcash.Transaction.V5.View) (r : Coins.Resolved)
      (outputs : List Output) (message : Digest)
      (ord : r.frame.request.ordinal = i)
      (src : r.frame.request.source = (Block.Wire.Tx.old (.v5 v)).source)
      (body : r.frame.body = .old (.v5 (V5Projection.fields v)))
      (previous : LegacyPrevious r.spent outputs)
      (wire : (ActionAuthorization.TxView.v5 v).Wire)
      (digest : (ActionAuthorization.TxView.v5 v).CommonMessage Model.hash outputs message) :
      RowPlanned cut i (.old (.v5 v)) r none
        (.old ⟨i,r,.v5 v,outputs,message,pools (.v5 v)⟩)
  | old6 (v : Zcash.Transaction.V6.View) (r : Coins.Resolved)
      (outputs : List Output) (message : Digest)
      (ord : r.frame.request.ordinal = i)
      (src : r.frame.request.source = (Block.Wire.Tx.old (.v6 v)).source)
      (body : r.frame.body = .old (.v6 (V6Projection.fields v)))
      (previous : LegacyPrevious r.spent outputs)
      (wire : (ActionAuthorization.TxView.v6 v).Wire)
      (digest : (ActionAuthorization.TxView.v6 v).CommonMessage Model.hash outputs message) :
      RowPlanned cut i (.old (.v6 v)) r none
        (.old ⟨i,r,.v6 v,outputs,message,pools (.v6 v)⟩)
  | modern (v : Zcash.Transaction.V7.Envelope.View) (r : Coins.Resolved)
      (view roots s bs)
      (ord : r.frame.request.ordinal = i)
      (src : r.frame.request.source = (Block.Wire.Tx.v7 v).source)
      (body : r.frame.body = .modern view roots)
      (envelope : s.view.envelope = {v with cursor := (Block.Wire.Tx.v7 v).source})
      (frame : view.envelope = {v with cursor := (Block.Wire.Tx.v7 v).source})
      (txid : s.result.txid = roots.txid) (auth : s.result.auth = roots.auth)
      (allowed : Shielded.CoinbaseAllowed s.view)
      (counts : ∀ t ∈ Shielded.required s.view, t.Counts)
      (sized : ∀ t ∈ Shielded.required s.view, Shielded.Sized t)
      (allocation : Allocation (Shielded.required s.view) (Shielded.messages s) bs) :
      RowPlanned cut i (.v7 v) r (some s) (.modern (bs.map (Shielded.job cut s)))

theorem planned_row_complete {cut i tx r sig result}
    (h : RowPlanned cut i tx r sig result) :
    MixedShielded.row cut i tx r sig = .ok result := by
  cases h with
  | old5 v r outputs message ord src body previous wire digest =>
    have prev : MixedShielded.previous r = .ok outputs := previous_complete previous
    have msg := message_complete wire digest
    simp [MixedShielded.row, ord, src, body, MixedShielded.old, prev, msg,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  | old6 v r outputs message ord src body previous wire digest =>
    have prev : MixedShielded.previous r = .ok outputs := previous_complete previous
    have msg := message_complete wire digest
    simp [MixedShielded.row, ord, src, body, MixedShielded.old, prev, msg,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  | modern v r view roots s bs ord src body envelope frame txid auth allowed counts sized allocation =>
    have allocated := allocation_complete allocation
    simp [MixedShielded.row, ord, src, body, envelope, frame, txid, auth,
      Shielded.schedule, allowed, allocated, Except.map]
    split <;> simp_all

inductive PlannedRows (cut : Fees.Cut) :
    Nat → List Block.Wire.Tx → List Coins.Resolved → List (Option Computed) →
      List MixedShielded.Row → Prop where
  | nil : PlannedRows cut i [] [] [] []
  | cons {i tx r sig txs rs sigs} {front : MixedShielded.Row} {back : List MixedShielded.Row} :
      RowPlanned cut i tx r sig front → PlannedRows cut (i+1) txs rs sigs back →
      PlannedRows cut i (tx :: txs) (r :: rs) (sig :: sigs) (front :: back)

structure Planned (p : Policy.Prepared) (plan : MixedShielded.Plan) : Prop where
  prepared : plan.prepared = p
  rows : PlannedRows p.request.parent.economics.cut 0 p.block.view.transactions
    p.proposal.rows p.proposal.signatures plan.rows

theorem planned_rows_complete {cut i txs rs sigs rows}
    (h : PlannedRows cut i txs rs sigs rows) :
    MixedShielded.rows cut i txs rs sigs = .ok rows := by
  induction h with
  | nil => rfl
  | cons first tail ih =>
    simp [MixedShielded.rows, planned_row_complete first, ih, bind, Except.bind, pure, Except.pure]

theorem planned_complete {p plan} (h : Planned p plan) :
    MixedShielded.prepare p = .ok plan := by
  cases plan with
  | mk prepared rows =>
    cases h with
    | mk same source =>
      simp only at same
      subst prepared
      simp [MixedShielded.prepare, planned_rows_complete source,
        bind, Except.bind, pure, Except.pure]

end ShieldedPreparation

end Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
