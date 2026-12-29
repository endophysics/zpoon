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
  | fillFailure (needsBytes : s.drawCount ≠ 0)
  | unavailable | timeout | cancelled | abandoned | transport

def LocalInput.raw (latent : s.Raw) : LocalInput s → s.Raw
  | .allocation bytes extent => s.rawOfAllocation bytes extent
  | _ => latent

def LocalInput.operations : LocalInput s → Operations
  | .allocation .. => ⟨.available, .exact⟩
  | .fillFailure _ => ⟨.fillFailure, .exact⟩
  | .unavailable => ⟨.unavailable, .exact⟩
  | .timeout | .cancelled | .abandoned | .transport => ⟨.transport, .exact⟩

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
  | unavailable | timeout | cancelled | abandoned | transport =>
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

structure OwnedAttempt where
  request : ReservedChunk
  auxiliary : Nat
  input : request.opportunity.Raw × Fin (auxiliary + 1) → LocalInput request.opportunity
  delivery : request.opportunity.Raw × Fin (auxiliary + 1) → LocalDelivery

abbrev OwnedAttempt.World (a : OwnedAttempt) := a.request.opportunity.Raw × Fin (a.auxiliary + 1)

def OwnedAttempt.trial (a : OwnedAttempt) (w : a.World) : LocalTrial a.request.opportunity :=
  ⟨a.input w, w.1, a.delivery w⟩

def OwnedAttempt.coupled (a : OwnedAttempt) : CoupledAttempt :=
  ⟨a.request.opportunity, a.auxiliary, fun w => (a.trial w).sample⟩

theorem OwnedAttempt.mismatch_eq (a : OwnedAttempt) : a.coupled.Mismatch =
    fun w => (a.trial w).TransportMismatch := by
  funext w
  change (¬ (a.trial w).sample.Matches) = (a.trial w).TransportMismatch
  exact propext (not_congr (a.trial w).sample_matches_iff |>.trans not_not)

theorem OwnedAttempt.local_mismatch_zero (a : OwnedAttempt) (inProcess : ∀ w, a.delivery w = .local) :
    a.coupled.probability a.coupled.Mismatch = 0 := by
  have empty : a.coupled.Mismatch = fun _ => False := by
    funext w
    have exactReply : (a.trial w).sample.Matches := by
      simpa only [trial, inProcess w] using LocalTrial.local_exact (a.input w) w.1
    exact propext (iff_false_intro (not_not_intro exactReply))
  simp [empty, CoupledAttempt.probability, eventIndicator]

theorem OwnedAttempt.failed_no_deviation (a : OwnedAttempt) (w : a.World)
    (failed : ¬ ∃ bytes extent, a.input w = .allocation bytes extent) :
    ¬ a.coupled.Deviation w := by
  change ¬ (a.trial w).sample.raw ≠ w.1
  cases received : a.input w with
  | allocation bytes extent => exact False.elim (failed ⟨bytes, extent, received⟩)
  | fillFailure | unavailable | timeout | cancelled | abandoned | transport =>
    cases seen : a.delivery w <;> simp [trial, LocalTrial.sample, LocalInput.raw, received, seen]

structure OwnedEntry where
  request : ReservedChunk
  trial : LocalTrial request.opportunity

def OwnedEntry.observation (entry : OwnedEntry) : Observation :=
  ⟨entry.request.opportunity, entry.trial.sample⟩

def OwnedAttempt.entry (a : OwnedAttempt) (w : a.World) : OwnedEntry := ⟨a.request, a.trial w⟩

/-- Every step is an *issued* reservation before asking the source. It has a
world even if the request times out, is cancelled, or never receives bytes.
Deterministic refusals have no worlds and leave the ledger unchanged. -/
inductive OwnedSession : Nat → Type where
  | stop : OwnedSession cap
  | issue (a : OwnedAttempt) (next : a.World → OwnedSession cap) : OwnedSession (cap + 1)

def OwnedSession.toSession : OwnedSession cap → Session cap
  | .stop => .stop
  | .issue a next => .step a.coupled (fun w => (next w).toSession)

def OwnedSession.Law (δ μtransport : ℚ) : OwnedSession cap → Prop
  | .stop => True
  | .issue a next =>
    a.coupled.probability a.coupled.Deviation ≤ δ ∧
    a.coupled.probability (fun w => (a.trial w).TransportMismatch) ≤ μtransport ∧
    ∀ w, (next w).Law δ μtransport

/-- The arithmetic mismatch is eliminated by refinement. The finite-law
coupling bound and any separate exchange/association mismatch remain. -/
theorem OwnedSession.realizes (s : OwnedSession cap) (law : s.Law δ μtransport) :
    s.toSession.Realizes δ μtransport := by
  induction s with
  | stop => trivial
  | issue a next ih =>
    refine ⟨law.1, ?_, fun w => ih w (law.2.2 w)⟩
    rw [a.mismatch_eq]
    exact law.2.1

inductive OwnedSession.Trace : OwnedSession cap → List OwnedEntry → Prop where
  | stop : Trace (.stop : OwnedSession cap) []
  | issue (a : OwnedAttempt) (next : a.World → OwnedSession cap) (w : a.World)
      (tail : Trace (next w) entries) : Trace (.issue a next) (a.entry w :: entries)

theorem OwnedSession.Trace.embed (trace : OwnedSession.Trace s entries) :
    s.toSession.Trace (entries.map OwnedEntry.observation) := by
  induction trace with
  | stop => exact .stop
  | issue a next w _ ih => exact .step a.coupled (fun v => (next v).toSession) w ih

/-- The runtime readback must account for *all* issued slots, in reservation
order, not completion order or successful-allocation order. Only returned
positives need a completed receipt; lost or abandoned tickets remain charged.
The constructor is an explicit assumption connecting external observations
to the checked owner model, not an assertion about arbitrary Python logs. -/
structure OwnerTranscript (owner : BatchOwner session cap) (s : OwnedSession cap)
    (entries : List OwnedEntry) : Prop where
  fromStart : (Owner.start ReservedChunk session cap).Continues owner
  trace : s.Trace entries
  exactIssued : owner.issued.toList = entries.map OwnedEntry.request
  /-- The delivered positive belongs to an exact checked completion, not
  just to a matching chunk index or a slot that happens to be retired. -/
  positiveReceipt : ∀ i e, entries[i]? = some e → e.trial.sample.reply.verdict = .ok true →
    ∃ (before after : BatchOwner session cap) (ticket : Ticket),
      before.retire ticket = some (e.request, after) ∧ ticket.sequence = i ∧
        after.Continues owner ∧ ¬ e.trial.TransportMismatch

theorem OwnerTranscript.embed {owner : BatchOwner session cap} {s : OwnedSession cap}
    (transcript : OwnerTranscript owner s entries) :
    s.toSession.Trace (entries.map OwnedEntry.observation) ∧ entries.length ≤ cap := by
  have embedded := transcript.trace.embed
  exact ⟨embedded, by simpa using embedded.length_le⟩

theorem OwnerTranscript.positive_settled {e : OwnedEntry} {i : Nat}
    (transcript : OwnerTranscript owner s entries) (atEntry : entries[i]? = some e)
    (positive : e.trial.sample.reply.verdict = .ok true) : i ∈ owner.settled := by
  obtain ⟨_, _, ticket, retired, seq, later, _⟩ := transcript.positiveReceipt i e atEntry positive
  have taken := (Owner.retired retired).2.2.2
  exact seq ▸ later.monotone.2 ticket.sequence (by simp [taken])

theorem OwnerTranscript.at_issue {e : OwnedEntry} {i : Nat} (transcript : OwnerTranscript owner s entries)
    (atEntry : entries[i]? = some e) : owner.issued.toList[i]? = some e.request := by
  rw [transcript.exactIssued, List.getElem?_map, atEntry, Option.map_some]

end Zcash.Experimental.NU8.Parallel.SpendBatch
