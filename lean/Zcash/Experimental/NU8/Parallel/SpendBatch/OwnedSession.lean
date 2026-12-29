module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
public import Zcash.Experimental.NU8.Parallel.SpendBatch.LocalExperiment

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

/-- Source data for an issued local equation. On failure there are no
received bytes. Timeout, cancellation, abandonment and dispatch loss have
the same model projection but remain different terminal runtime observations. -/
inductive LocalInput (s : Opportunity) where
  | allocation (bytes : ByteArray) (extent : 16 * s.drawCount = bytes.size)
  | lostAllocation (bytes : ByteArray) (extent : 16 * s.drawCount = bytes.size)
  | fillFailure (needsBytes : s.drawCount ≠ 0)
  | unavailable | timeout | cancelled | abandoned | transport

def LocalInput.raw (latent : s.Raw) : LocalInput s → s.Raw
  | .allocation bytes extent | .lostAllocation bytes extent => s.rawOfAllocation bytes extent
  | _ => latent

def LocalInput.operations : LocalInput s → Operations
  | .allocation .. => ⟨.available, .exact⟩
  | .fillFailure _ => ⟨.fillFailure, .exact⟩
  | .unavailable => ⟨.unavailable, .exact⟩
  | .lostAllocation .. | .timeout | .cancelled | .abandoned | .transport => ⟨.transport, .exact⟩

def LocalInput.execute (input : LocalInput s) (latent : s.Raw) : SamplerReply :=
  s.evaluateLocal (input.raw latent) input.operations

theorem LocalInput.execute_allocation {s : Opportunity} (bytes : ByteArray) (extent : 16 * s.drawCount = bytes.size)
    (latent : s.Raw) :
    s.evaluateLocalBytes bytes (LocalInput.allocation bytes extent).operations =
      some ((LocalInput.allocation bytes extent).execute latent) := by
  rw [Opportunity.evaluateLocalBytes_matches _ _ extent]
  simp [LocalInput.execute, LocalInput.raw, Opportunity.evaluateLocal_eq_evaluate]

theorem LocalInput.positive_allocation {input : LocalInput s} {latent : s.Raw}
    (yes : (input.execute latent).verdict = .ok true) :
    ∃ bytes extent, input = .allocation bytes extent := by
  cases input with
  | allocation bytes extent => exact ⟨bytes, extent, rfl⟩
  | fillFailure needs =>
    simp [execute, Opportunity.evaluateLocal_eq_evaluate, operations, Opportunity.evaluate, needs] at yes
  | lostAllocation | unavailable | timeout | cancelled | abandoned | transport =>
    simp [execute, Opportunity.evaluateLocal_eq_evaluate, operations, Opportunity.evaluate] at yes

/-- `local` is constructed from the reducer itself. `readback` represents a
separate boundary where the transport supplies the observed site and reply.
It is not a trusted native MSM or a supply of replacement coefficients. -/
inductive LocalDelivery where
  | local
  | readback (site : ChunkSite) (reply : SamplerReply)

structure LocalTrial (s : Opportunity) where
  input : LocalInput s
  /-- Ideal coupling coordinate used only to fill the model's unused raw
  vector when the source did not return any bytes. -/
  latent : s.Raw
  delivery : LocalDelivery

def LocalTrial.expected (t : LocalTrial s) : SamplerReply := t.input.execute t.latent

def LocalTrial.sample (t : LocalTrial s) : NativeSample s :=
  match t.delivery with
  | .local => ⟨t.input.raw t.latent, t.input.operations, t.expected, s.site⟩
  | .readback site reply => ⟨t.input.raw t.latent, t.input.operations, reply, site⟩

def LocalTrial.TransportMismatch (t : LocalTrial s) : Prop :=
  t.sample.issued ≠ s.site ∨ t.sample.reply ≠ t.expected

theorem LocalTrial.sample_matches_iff (t : LocalTrial s) :
    t.sample.Matches ↔ ¬ t.TransportMismatch := by
  have refines : t.expected = s.evaluate t.sample.raw t.sample.operations := by
    cases t with
    | mk input latent delivered =>
      cases delivered <;> simp [expected, sample, LocalInput.execute, Opportunity.evaluateLocal_eq_evaluate]
  simp only [NativeSample.Matches, TransportMismatch, not_or, not_not, refines]

theorem LocalTrial.local_exact (input : LocalInput s) (latent : s.Raw) :
    (LocalTrial.mk input latent .local).sample.Matches := by
  rw [sample_matches_iff]
  simp [TransportMismatch, sample]

/-- A positive, exactly associated exchange means a real byte allocation
and the exact signed equation. It says nothing about individual validity. -/
theorem LocalTrial.positive_equation (t : LocalTrial s) (exactExchange : ¬ t.TransportMismatch)
    (yes : t.sample.reply.verdict = .ok true) :
    (∃ bytes extent, t.input = .allocation bytes extent) ∧
      s.idealEquation t.sample.raw := by
  have delivered : t.sample.reply = t.expected := not_not.mp (not_or.mp exactExchange).2
  exact ⟨LocalInput.positive_allocation (delivered ▸ yes),
    ((s.completed ((t.sample_matches_iff.mpr exactExchange).2 ▸ yes)).2.1).mpr rfl⟩

/-- The runtime captures these even when it cannot deliver a usable result.
A missing reply and a reported invalid signature are different observations. -/
inductive TicketLoss where
  | timeout | cancelled | abandoned | notDispatched | transport (reason : String)
  deriving DecidableEq

inductive AllocationReadback where
  | bytes (value : ByteArray)
  | fillFailure | unavailable | missing (cause : TicketLoss)
  deriving DecidableEq

inductive AggregateReadback where
  | reply (value : SamplerReply)
  | missing (cause : TicketLoss)
  | discarded (value : SamplerReply) (cause : TicketLoss)
  deriving DecidableEq

inductive IndividualReadback where
  | notRun | reply (values : List Bool) | failure (reason : String)
  deriving DecidableEq

/-- Proof-free, exact ticket/operation data from the external collector.
`members` are the actual entered arguments, not a second source of Actions.
A checkpoint survives loss after allocation and before receipt delivery. -/
structure TicketReadback where
  sequence : Nat
  gate : EntryGate
  members : List Member
  «prefix» : Option Nat
  history : Option ByteArray
  allocation : AllocationReadback
  aggregate : AggregateReadback
  individual : IndividualReadback
  deriving DecidableEq

namespace TicketReadback

def checkInput (row : TicketReadback) (count : Nat) (prior : Option DrawHistory) : Bool :=
  let noIndividual := decide (row.individual = .notRun)
  match row.allocation, row.aggregate with
  | .bytes bytes, .reply reply =>
    decide (row.prefix = some count) &&
      (prior.any fun h => decide (evaluateLocalAllocation row.members h bytes ⟨.available, .exact⟩ = some reply)) &&
      (match reply.verdict with | .ok _ => true | .error _ => noIndividual)
  | .bytes bytes, .missing _ | .bytes bytes, .discarded .. =>
    decide (row.prefix = some count ∧ bytes.size = 16 * count) && prior.isSome && noIndividual
  | .fillFailure, .missing .notDispatched =>
    decide (count ≠ 0 ∧ row.prefix = some count) && prior.isSome && noIndividual
  | .unavailable, .missing .notDispatched =>
    decide (row.prefix = some count) && prior.isSome && noIndividual
  | .missing _, .missing _ =>
    (match row.prefix, row.history with
    | none, none => true
    | some seen, some _ => decide (seen = count) && prior.isSome
    | _, _ => false) && noIndividual
  | _, _ => false

def checkRoster (expectedMembers : List Member) (row : TicketReadback) (prior : Option DrawHistory) : Bool :=
  decide (row.members = expectedMembers ∧ row.gate.range.2 = expectedMembers.length) &&
    (match row.individual with
    | .reply actual => decide (actual = expectedMembers.map Member.individual)
    | _ => true) &&
    row.checkInput (encodingPrefixLength expectedMembers) prior

/-- Wire-only assurance against separately supplied expected chunk members.
The typed replay also checks the gate and history against the frozen
opportunity. -/
def checkWire (expectedMembers : List Member) (row : TicketReadback) : Bool :=
  row.checkRoster expectedMembers (row.history.bind decodeLocalHistory)

instance : DecidableEq DrawHistory := fun a b =>
  if size : a.size = b.size then
    if values : ∀ i : Fin b.size, a.values (Fin.cast size.symm i) = b.values i then
      isTrue (by
        cases a with | mk as av aa =>
        cases b with | mk bs bv ba =>
        cases size
        have eq : av = bv := funext values
        cases eq
        rfl)
    else isFalse (fun eq => by cases eq; exact values fun _ => rfl)
  else isFalse (fun eq => size (congrArg DrawHistory.size eq))

/-- The expected gate carries the selected invocation's canonical whole
roster and source context. The allocation checkpoint also carries the
actual group history furnished to the worker. -/
def check (request : ReservedChunk) (row : TicketReadback) : Bool :=
  let prior := row.history.bind decodeLocalHistory
  decide (row.gate.Allows row.gate.session request) &&
    row.history.all (fun _ => decide (prior = some request.opportunity.prior)) &&
    row.checkRoster request.opportunity.members prior

def trial (row : TicketReadback) (s : Opportunity) (latent : s.Raw) : LocalTrial s :=
  let noReply := fun (input : LocalInput s) => LocalTrial.mk input latent .local
  match row.allocation, row.aggregate with
  | .bytes bytes, .reply reply =>
    if extent : 16 * s.drawCount = bytes.size then
      ⟨.allocation bytes extent, latent, .readback s.site reply⟩
    else noReply .transport
  | .bytes bytes, _ =>
    if extent : 16 * s.drawCount = bytes.size then
      noReply (.lostAllocation bytes extent)
    else noReply .transport
  | .fillFailure, _ =>
    if needs : s.drawCount ≠ 0 then noReply (.fillFailure needs) else noReply .transport
  | .unavailable, _ => noReply .unavailable
  | .missing .timeout, _ => noReply .timeout
  | .missing .cancelled, _ => noReply .cancelled
  | .missing .abandoned, _ => noReply .abandoned
  | .missing _, _ => noReply .transport

theorem checked_gate {r : ReservedChunk} {row : TicketReadback} (ok : row.check r = true) :
    row.gate.Allows row.gate.session r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1

theorem checked_members {r : ReservedChunk} {row : TicketReadback} (ok : row.check r = true) :
    row.members = r.opportunity.members := by
  simp only [check, Bool.and_eq_true, checkRoster, decide_eq_true_eq] at ok
  exact ok.2.1.1.1

theorem checked_individual {r : ReservedChunk} {row : TicketReadback} (ok : row.check r = true)
    (observed : row.individual = .reply actual) :
    actual = r.opportunity.members.map Member.individual := by
  simp only [check, Bool.and_eq_true, checkRoster, observed, decide_eq_true_eq] at ok
  exact ok.2.1.2

theorem checked_matches {r : ReservedChunk} {row : TicketReadback} (ok : row.check r = true)
    (latent : r.opportunity.Raw) : (row.trial r.opportunity latent).sample.Matches := by
  obtain ⟨sequence, gate, members, count, history, allocation, aggregate, individual⟩ := row
  have same := checked_members ok
  change members = r.opportunity.members at same
  subst members
  cases aggregate with
  | missing cause | discarded _ cause =>
    cases allocation with
    | bytes =>
      simp only [trial]
      split <;> apply LocalTrial.local_exact
    | fillFailure =>
      simp only [trial]
      split <;> apply LocalTrial.local_exact
    | unavailable => exact LocalTrial.local_exact .unavailable latent
    | missing loss => cases loss <;> apply LocalTrial.local_exact
  | reply reply =>
    cases allocation with
    | fillFailure | unavailable | missing =>
      simp [check, checkRoster, checkInput] at ok
    | bytes bytes =>
      cases history with
      | none => simp [check, checkRoster, checkInput] at ok
      | some history =>
        simp only [check, checkRoster, checkInput, Option.all, Option.bind_some, Bool.and_eq_true,
          decide_eq_true_eq] at ok
        have decoded := ok.1.2
        rw [decoded] at ok
        have evaluated : r.opportunity.evaluateLocalBytes bytes ⟨.available, .exact⟩ = some reply := by
          simpa only [Option.any_some, decide_eq_true_eq, Opportunity.evaluateLocalBytes] using ok.2.2.1.2
        by_cases extent : 16 * r.opportunity.drawCount = bytes.size
        · rw [Opportunity.evaluateLocalBytes_matches _ _ extent] at evaluated
          simpa only [trial, dite_eq_left extent, NativeSample.Matches, LocalTrial.sample, LocalInput.raw,
            LocalInput.operations, true_and] using (Option.some.inj evaluated).symm
        · simp only [trial, dite_eq_right extent]
          exact LocalTrial.local_exact .transport latent

/-- A positive trial can only project the exact reply and allocation
actually captured in this row. It cannot be filled in after retirement. -/
theorem allocation_readback {s : Opportunity} {row : TicketReadback} {latent : s.Raw}
    {bytes : ByteArray} {extent : 16 * s.drawCount = bytes.size}
    (used : (row.trial s latent).input = .allocation bytes extent) :
    row.allocation = .bytes bytes ∧ row.aggregate = .reply (row.trial s latent).sample.reply := by
  obtain ⟨seq, gate, members, count, history, allocation, aggregate, individual⟩ := row
  cases allocation with
  | missing loss => cases loss <;> cases aggregate <;> cases used
  | unavailable => cases aggregate <;> cases used
  | fillFailure => cases aggregate <;> simp only [trial] at used <;> split at used <;> cases used
  | bytes bytes' =>
    cases aggregate <;> simp only [trial] at used <;> split at used <;> cases used
    simp [trial, *, LocalTrial.sample]

end TicketReadback

structure OwnedEntry where
  request : ReservedChunk
  row : TicketReadback
  latent : request.opportunity.Raw

def OwnedEntry.trial (e : OwnedEntry) : LocalTrial e.request.opportunity :=
  e.row.trial e.request.opportunity e.latent

def OwnedEntry.observation (e : OwnedEntry) : Observation :=
  ⟨e.request.opportunity, e.trial.sample⟩

/-- The ideal coordinate and auxiliary finite space describe an external
coupling, not a way to make up the observed allocation. Every world has a
complete actual row, including possible deviation, loss and bad replies. -/
structure OwnedAttempt where
  request : ReservedChunk
  auxiliary : Nat
  row : request.opportunity.Raw × Fin (auxiliary + 1) → TicketReadback

abbrev OwnedAttempt.World (a : OwnedAttempt) := a.request.opportunity.Raw × Fin (a.auxiliary + 1)

def OwnedAttempt.entry (a : OwnedAttempt) (w : a.World) : OwnedEntry := ⟨a.request, a.row w, w.1⟩

def OwnedAttempt.coupled (a : OwnedAttempt) : CoupledAttempt :=
  ⟨a.request.opportunity, a.auxiliary, fun w => (a.entry w).trial.sample⟩

/-- Every step is an issued reservation. A loss still consumes a world.
Deterministic refusals have no worlds and leave the ledger unchanged. -/
inductive OwnedSession : Nat → Type where
  | stop : OwnedSession cap
  | issue (a : OwnedAttempt) (next : a.World → OwnedSession cap) : OwnedSession (cap + 1)

def OwnedSession.toSession : OwnedSession cap → Session cap
  | .stop => .stop
  | .issue a next => .step a.coupled (fun w => (next w).toSession)

def OwnedSession.Law (δ μtransport : ℚ) (s : OwnedSession cap) : Prop :=
  s.toSession.Realizes δ μtransport

/-- The path supplies coupling coordinates only; it has no requests,
retirements, observed results, or correspondence proofs. -/
inductive OwnedSession.Coordinates : {cap : Nat} → OwnedSession cap → Type where
  | stop : Coordinates (.stop : OwnedSession cap)
  | issue {a : OwnedAttempt} {next : a.World → OwnedSession cap} (w : a.World)
      (rest : Coordinates (next w)) : Coordinates (.issue a next)

/-- All issued entries on this path, including lost and abandoned tickets,
in reservation order. The raw coupling coordinates do not replace row data. -/
def OwnedSession.Coordinates.entries : {s : OwnedSession cap} → s.Coordinates → List OwnedEntry
  | _, .stop => []
  | _, .issue (a := a) w rest => a.entry w :: rest.entries

/-- Checked, issue-order projection of a terminal ledger, not reconstruction
of wall-clock order. A lost slot is settled here even if no reply ever
arrived; its exact loss and any acquisition checkpoint remain in `rows`. -/
structure OwnedSession.Replay (s : OwnedSession budget) (before : BatchOwner session cap)
    (rows : List TicketReadback) where
  private mk ::
  owner : BatchOwner session cap
  entries : List OwnedEntry
  rowsExact : entries.map OwnedEntry.row = rows
  trace : s.toSession.Trace (entries.map OwnedEntry.observation)
  continues : before.Continues owner
  issued : owner.issued.toList = before.issued.toList ++ entries.map OwnedEntry.request
  checked : ∀ e ∈ entries, e.row.check e.request = true
  gates : ∀ e ∈ entries, e.row.gate.Allows session e.request
  settled : ∀ e ∈ entries, e.row.sequence ∈ owner.settled
  numbered : ∀ (i : Nat) e, entries[i]? = some e → e.row.sequence = before.issued.size + i

private def OwnedSession.replay (before : BatchOwner session cap) {s : OwnedSession budget}
    (coordinates : s.Coordinates) (rows : List TicketReadback) : Option (s.Replay before rows) :=
  match coordinates with
  | .stop => match rows with
    | [] => some ⟨before, [], rfl, .stop, .same, by simp, by simp, by simp, by simp, by simp⟩
    | _ :: _ => none
  | @Coordinates.issue _ a next w rest => match rows with
    | [] => none
    | row :: later => do
      let e := a.entry w
      if same : e.row = row then
        if checked : row.check e.request = true then
          match issue : before.reserveEntered (some row.gate) (some e.request) with
          | none => none
          | some (ticket, openOwner) =>
            if number : ticket.sequence = row.sequence then
              match done : openOwner.retire ticket with
              | none => none
              | some (_, after) => do
                let tail ← replay after rest later
                have entered := Owner.entered before openOwner row.gate e.request issue
                have reserved := entered.2
                have grew := Owner.reserved reserved
                have retired := Owner.retired done
                return ⟨tail.owner, e :: tail.entries, by simp [same, tail.rowsExact],
                  .step a.coupled (fun v => (next v).toSession) w tail.trace,
                  (Owner.Continues.later (.later .same (.issue reserved)) (.finish done)).trans tail.continues,
                  by simp [tail.issued, retired.2.2.1, grew.2.2.1, Array.toList_push, List.append_assoc],
                  by
                    intro x mem
                    rcases List.mem_cons.mp mem with rfl | later
                    · simpa only [same] using checked
                    · exact tail.checked x later,
                  by
                    intro x mem
                    rcases List.mem_cons.mp mem with rfl | later
                    · simpa only [same] using entered.1
                    · exact tail.gates x later,
                  by
                    intro x mem
                    rcases List.mem_cons.mp mem with rfl | later
                    · apply tail.continues.monotone.2
                      simp [same, ← number, retired.2.2.2]
                    · exact tail.settled x later,
                  by
                    intro i x found
                    cases i with
                    | zero =>
                      have hx := Option.some.inj found
                      subst x
                      simpa [same] using number.symm.trans grew.2.1
                    | succ i =>
                      have eq := tail.numbered i x found
                      simpa [retired.2.2.1, grew.2.2.1, Nat.add_assoc, Nat.add_comm 1 i] using eq⟩
            else none
        else none
      else none

@[no_expose] def OwnedSession.readback (session : Nat) (s : OwnedSession cap) (coordinates : s.Coordinates)
    (rows : List TicketReadback) : Option (s.Replay (Owner.start ReservedChunk session cap) rows) :=
  OwnedSession.replay (Owner.start ReservedChunk session cap) coordinates rows

private theorem OwnedSession.replay_entries {s : OwnedSession budget} {before : BatchOwner session cap}
    {coordinates : s.Coordinates} {rows : List TicketReadback} {r : s.Replay before rows}
    (ok : replay before coordinates rows = some r) : r.entries = coordinates.entries := by
  induction coordinates generalizing before rows with
  | stop =>
    cases rows
    · cases ok
      rfl
    · cases ok
  | issue w rest ih =>
    cases rows with
    | nil => cases ok
    | cons row later =>
      simp only [replay] at ok
      split at ok
      · split at ok
        · split at ok
          · contradiction
          · split at ok
            · split at ok
              · contradiction
              · simp only [bind, Option.bind_eq_some_iff] at ok
                obtain ⟨tail, done, same⟩ := ok
                cases same
                exact congrArg (List.cons _) (ih done)
            · contradiction
        · contradiction
      · contradiction

/-- A successful checked replay returns the entries of these very coordinates,
not merely some trace with the same observations. -/
theorem OwnedSession.readback_entries {s : OwnedSession cap} {coordinates : s.Coordinates}
    {rows : List TicketReadback} {r : s.Replay (Owner.start ReservedChunk session cap) rows}
    (ok : s.readback session coordinates rows = some r) : r.entries = coordinates.entries :=
  replay_entries ok

theorem OwnedSession.Replay.length_le {s : OwnedSession budget} {before : BatchOwner session cap}
    {rows : List TicketReadback} (readback : s.Replay before rows) :
    rows.length ≤ budget := by
  rw [← readback.rowsExact, List.length_map]
  simpa using readback.trace.length_le

theorem OwnedSession.Replay.sequence_eq {s : OwnedSession cap} {i : Nat} {e : OwnedEntry}
    (readback : s.Replay (Owner.start ReservedChunk session cap) rows)
    (found : readback.entries[i]? = some e) : e.row.sequence = i := by
  simpa using readback.numbered i e found

theorem OwnedSession.Replay.at_issue {s : OwnedSession cap} {i : Nat} {e : OwnedEntry}
    (readback : s.Replay (Owner.start ReservedChunk session cap) rows)
    (found : readback.entries[i]? = some e) : readback.owner.issued.toList[i]? = some e.request := by
  simp [readback.issued, Owner.start_issued, found]

/-- A well-formed singleton is really replayable, including a terminal
loss with no delivered reply. This uses the same reserve/retire as replay. -/
theorem OwnedSession.readback_single (a : OwnedAttempt) (w : a.World)
    (gate : (a.row w).gate.Allows session a.request) (number : (a.row w).sequence = 0)
    (checked : (a.row w).check a.request = true) :
    let s : OwnedSession (cap + 1) := .issue a (fun _ => .stop)
    (s.readback session (.issue w .stop) [a.row w]).isSome = true := by
  obtain ⟨ticket, opened, after, issue, first, done⟩ := Owner.start_entered_retired (cap := cap) _ _ gate
  simp only [readback, replay, OwnedAttempt.entry, dite_eq_left rfl, dite_eq_left checked, number]
  split
  · rename_i refused
    rw [issue] at refused
    contradiction
  · rename_i issued opened' found
    have same := Prod.mk.inj (Option.some.inj (found.symm.trans issue))
    obtain ⟨rfl, rfl⟩ := same
    simp only [first, dite_eq_left True.intro]
    split
    · rename_i unavailable
      rw [done] at unavailable
      contradiction
    · rfl

/-- Same reservation and same terminal retirement are insufficient to
replace any input or result. The public executable check reads the whole
row at that ticket, including loss and exact allocation. -/
theorem OwnedSession.readback_rejects_substitution
    (a : OwnedAttempt) (next : a.World → OwnedSession cap) (w : a.World)
    (rest : (next w).Coordinates) (substitute : TicketReadback)
    (different : substitute ≠ a.row w) :
    (OwnedSession.issue a next).readback session (.issue w rest) (substitute :: later) = none := by
  simp [readback, replay, OwnedAttempt.entry, Ne.symm different]

end Zcash.Experimental.NU8.Parallel.SpendBatch
