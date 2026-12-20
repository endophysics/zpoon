module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.PQ.ReplayProofs
public import Zcash.Experimental.NU8.Authorization.PQ.Bounded
public import Zcash.Experimental.NU8.Authorization.PQ.RunProofs
public import Zcash.Experimental.NU8.Authorization.PQ.SourceProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Transaction.V7 Zcash.Network.Historical

/-- An oversized original script reaches the VM's size refusal without calls,
rather than being classified as an unsupported capability. -/
theorem oversized_replay {s : Session} {r : Record}
    (size : 174080 < r.input.script.size) (body : r.body = none)
    (calls : r.calls = []) :
    replay s r = some (.error .scriptSize) := by
  simp [replay, VM.parse, VM.parseUnchecked, size, body, calls]

theorem oversized_first {s : Session} {out : Coins.Proposal} {r : Record}
    (domain : supported out = true) (jobs : jobs out = r.input :: js)
    (size : 174080 < r.input.script.size) (body : r.body = none)
    (calls : r.calls = []) :
    finish s out ⟨s, [r]⟩ = .error (.script r.input.occurrence r.input.index .scriptSize) := by
  simp [finish, domain, jobs, scan, oversized_replay size body calls]

/-- Authentic results for the actual arguments of a single completed foreign
call. Neither the VM state nor its final outcome is an adapter predicate. -/
def Returned (a : Adapter) (call : Receipt) : Prop :=
  let h := call.header
  let b := h.session.build
  match call.event with
  | .verify _ key signature ok => ok = a.verify b key h.input.message.val h.ctx signature
  | .hash _ double input output =>
    let first := (a.sha256 b input).val
    output = if double then (a.sha256 b first).val else first

def Authentic (a : Adapter) (t : Transcript) : Prop :=
  ∀ r ∈ t.records, ∀ c ∈ r.calls, Returned a c

/-- Consuming a prefix means having taken the actual reply at every earlier
suspension. Dropped, repeated or reordered sites cannot move this cursor. -/
inductive Consumed : VM.Plan → List VM.Event → VM.Plan → Prop where
  | nil : Consumed plan [] plan
  | hash {output : ByteArray} : output.size = 32 → Consumed (k output) tail next →
      Consumed (.hash site d input k) (.hash site d input output :: tail) next
  | verify : Consumed (k b) tail next →
      Consumed (.verify site key sig k) (.verify site key sig b :: tail) next

theorem pending {plan : VM.Plan} {before after site key sig b result}
    (run : VM.Runs plan (before ++ VM.Event.verify site key sig b :: after) result) :
    ∃ k, Consumed plan before (.verify site key sig k) ∧ VM.Runs (k b) after result := by
  induction before generalizing plan with
  | nil => cases run with | verify tail => exact ⟨_, .nil, tail⟩
  | cons event xs ih =>
    cases run with
    | hash w tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .hash w h, r⟩
    | verify tail => obtain ⟨k, h, r⟩ := ih tail; exact ⟨k, .verify h, r⟩

/-- A replay alone does not establish a primitive result. Native correspondence
and authentic responses are separate premises on the calls actually reached. -/
theorem verified {p q b t c} (ok : (check p q b t).2 = .ok c)
    {a h sha} (refinement : Refines a b h sha) (truth : Authentic a t)
    {r} (member : r ∈ c.records) {site key sig answer}
    (reached : VM.Event.verify site key sig answer ∈ r.events) :
    answer = true ∧ Bonsai.Valid h key r.input.message.val context sig := by
  have success := (check_iff ..).mp ok
  obtain ⟨opened, n, _, _, bound, run⟩ := (success.execution _ member).ran
  have accepted := (VM.execute_success run).2.2
  have yes : answer = true := by
    cases answer with
    | false => exact False.elim (accepted site key sig reached)
    | true => rfl
  obtain ⟨call, present, event⟩ := List.mem_map.mp reached
  have returned := truth r (success.records ▸ member) call present
  simp only [Returned, event, bound call present, header, success.session] at returned
  exact ⟨yes, (refinement.verify ..).mp (returned.symm.trans yes)⟩

theorem hashed {p q b t c} (ok : (check p q b t).2 = .ok c)
    {a h sha} (refinement : Refines a b h sha) (truth : Authentic a t)
    {r} (member : r ∈ c.records) {site double input output}
    (reached : VM.Event.hash site double input output ∈ r.events) :
    output = if double then (sha (sha input).val).val else (sha input).val := by
  have success := (check_iff ..).mp ok
  obtain ⟨opened, n, _, _, bound, _⟩ := (success.execution _ member).ran
  obtain ⟨call, present, event⟩ := List.mem_map.mp reached
  have returned := truth r (success.records ▸ member) call present
  simpa only [Returned, event, bound call present, header, success.session, refinement.sha256] using returned

/-- The selected original occurrence has an actual aligned row even when it
has no PQ work. No proposed state is installed. -/
theorem Authorized.row {p q b t c} (a : Authorized p q b t c)
    {j : Nat} {x} (original : q.transactions[j]? = some x) :
    ∃ r, c.proposal.rows[j]? = some r ∧ Coins.Original q.parameters {x with selection := .all} r.frame ∧
      Coins.Aligned r.frame.inputs r.spent ∧ Coins.SpendPolicy p.consensus r := by
  obtain ⟨_, _, _, _, _, _, _, walked, _⟩ := ((Authorization.submit_iff ..).mp a.submitted).2.2
  obtain ⟨r, row, _, source, aligned, policy⟩ := walked.coverage.2 _ _ (normalize_at original)
  exact ⟨r, row, source, aligned, policy⟩

theorem Authorized.empty {p q b t c} (a : Authorized p q b t c) :
    c.records = [] ↔ ∀ group ∈ groups c.proposal, group = [] := by
  rw [← List.map_eq_nil_iff (f := Record.input), a.order, jobs, List.flatten_eq_nil_iff]

/-- Access to the exact selected script, source, input coin and VM run.
`OriginalJob.signing` reads back the complete signing vector and this local
index. `Bound.accounting` projects the same row's transparent flow. -/
theorem every_input {p q b t c} (ok : (check p q b t).2 = .ok c)
    {j : Nat} {x r v roots bundle} (original : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) :
    ∃ s, Bound p q c.proposal j x r v roots s ∧
      (groups c.proposal)[j]? = some (jobsFor r (some s)) ∧
      (jobsFor r (some s)).length = bundle.body.effects.pqInputs.length ∧
      ∀ (i : Nat) input, bundle.body.effects.pqInputs[i]? = some input →
        ∃ record output opened, c.records[offset c.proposal j + i]? = some record ∧
          OriginalJob j i r s bundle input record.input ∧ Execution t.session record ∧
          record.input.script = record.input.span.extract x.source.bytes ∧
          record.input.script.size = record.input.span.length ∧
          record.input.coin.payload = .pq output ∧ record.input.coin.point = input.data.previousOutput ∧
          output.format = 0 ∧ output.scheme = 1 ∧
          VM.parse record.input.script record.input.commitment = .ok opened ∧
          record.body = some opened.body.data ∧ VM.bodyCommitment opened.body.data = output.commitment.toWireBytes := by
  have a := (check_iff ..).mp ok
  obtain ⟨s, scope⟩ := bound a.submitted original row modern
  have domain := supported_row a.domain row scope.signed
  have projected := group_at row scope.signed
  refine ⟨s, scope, projected, job_count modern present domain, ?_⟩
  intro i input atInput
  obtain ⟨work, found, source⟩ := job_at modern present domain atInput
  obtain ⟨output, payload, point, format, scheme, commitment⟩ := OriginalJob.coin modern present domain source
  rw [scope.ordinal] at source
  obtain ⟨_, extracted, size⟩ := OriginalJob.source scope present source
  have jobHere : (jobs c.proposal)[offset c.proposal j + i]? = some work := flatten_at projected found
  rw [← a.order, List.getElem?_map] at jobHere
  obtain ⟨record, here, rfl⟩ := Option.map_eq_some_iff.mp jobHere
  have execution := a.execution record (List.mem_of_getElem? here)
  obtain ⟨opened, _, parsed, body, _⟩ := execution.ran
  exact ⟨record, output, opened, here, source, execution, extracted, size, payload, point,
    format, scheme, parsed, body, (VM.parse_commitment parsed).trans commitment⟩

/-- Source-facing execution for this occurrence and local input. Both time
    coordinates come from the original transaction, and the budget uses the
    exact selected script bytes. No native correctness assumption is needed
    for the stack transitions over the recorded event sequence. -/
theorem input_execution {p q b t c} (ok : (check p q b t).2 = .ok c)
    {j i : Nat} {x r v roots bundle input} (original : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) (used : bundle.body.effects.pqInputs[i]? = some input) :
    ∃ s record opened last,
      Bound p q c.proposal j x r v roots s ∧ c.records[offset c.proposal j + i]? = some record ∧
      OriginalJob j i r s bundle input record.input ∧ Execution t.session record ∧
      record.input.script = record.input.span.extract x.source.bytes ∧
      VM.parse record.input.script record.input.commitment = .ok opened ∧
      record.body = some opened.body.data ∧
      VM.BodyRun ⟨(bundle.body.effects.lockTime.getD 0).toNat, input.data.sequence.toNat⟩
        record.input.script.size opened record.events last record.resource.dynamic := by
  obtain ⟨s, scope, _, _, all⟩ := every_input ok original row modern present
  obtain ⟨record, _, _, here, origin, execution, script, size, _⟩ := all i input used
  obtain ⟨opened, n, parsed, body, _, path⟩ := execution.ran
  obtain ⟨last, run⟩ := VM.execute_body path
  refine ⟨s, record, opened, last, scope, here, origin, execution, script, parsed, body, ?_⟩
  have count : n = record.resource.dynamic := (VM.execute_success path).2.1
  rw [size, ← count]
  obtain ⟨_, _, _, _, _, _, eq⟩ := origin
  change VM.BodyRun ⟨record.input.lockTime, record.input.sequence⟩
    record.input.span.length opened record.events last n at run
  rw [eq] at run ⊢
  exact run

theorem every_output {p q b t c} (ok : (check p q b t).2 = .ok c)
    {j : Nat} {x r v roots bundle} (original : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) :
    Transparent.PQCreationValid bundle ∧ Transparent.PQNonNullValid bundle ∧
    Transparent.CoinbaseInputsValid bundle ∧ Transparent.VariantsValid bundle .pq ∧
    (outputsFor r).length = bundle.body.effects.pqOutputs.length ∧
    ∀ (i : Nat) o, bundle.body.effects.pqOutputs[i]? = some o →
      c.creations[((c.proposal.rows.map outputsFor).take j).flatten.length + i]? = some
        (j, ⟨bundle.owner, i, bundle.body.effects.outputs.length + i, .pq o⟩) := by
  have a := (check_iff ..).mp ok
  obtain ⟨s, scope⟩ := bound a.submitted original row modern
  obtain ⟨creation, nonNull, coinbase, variants⟩ := supported_local modern present
    (supported_row a.domain row scope.signed)
  refine ⟨creation, nonNull, coinbase, variants, outputsFor_count modern present, ?_⟩
  intro i o found
  simpa only [Coverage.creations, scope.ordinal] using output_at row modern present found

/-- A list of half-open spans in one enclosing interval, ordered and
nonoverlapping. The issuer must establish a common byte source; neither
numeric offsets alone nor this theorem authenticate a block. -/
inductive Within : Nat → Nat → List Resource → Prop where
  | nil : lo ≤ hi → Within lo hi []
  | cons : lo ≤ r.span.start → r.span.start ≤ r.span.stop →
      Within r.span.stop hi rs → Within lo hi (r :: rs)

theorem Execution.cost {s r} (run : Execution s r) :
    r.resource.dynamic ≤ r.resource.span.length / 7812 ∧ r.resource.dynamic ≤ 20 ∧
    ∃ body, r.body = some body ∧ r.resource.sigops = min (VM.checks body) (VM.budget r.input.span.length) := by
  obtain ⟨opened, n, _, body, _, path⟩ := run.ran
  obtain ⟨limit, count, _⟩ := VM.execute_success path
  rw [count] at limit
  exact ⟨Nat.le_trans limit (VM.budget_length _), Nat.le_trans limit (VM.budget_maximum _), opened.body.data,
    body, by simp only [Resource.sigops, Resource.budget, Record.resource, body, Option.elim]⟩

theorem sum_bound {lo hi xs} (disjoint : Within lo hi xs)
    (bounded : ∀ r ∈ xs, r.dynamic ≤ r.span.length / 7812) :
    (xs.map Resource.dynamic).sum ≤ (hi - lo) / 7812 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 7812)).mpr
  suffices (xs.map Resource.dynamic).sum * 7812 + lo ≤ hi by
    exact Nat.le_sub_of_add_le this
  induction disjoint with
  | nil h => simpa using h
  | cons before valid _ ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp bounded
    have rest := ih tail
    have length (r : Resource) : r.span.length = r.span.stop - r.span.start := rfl
    rw [length, Nat.le_div_iff_mul_le (by decide : 0 < 7812)] at head
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.le_trans (by
      rw [Nat.add_comm _ (_ * 7812), Nat.add_assoc]
      exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans
        (Nat.add_le_add head before) (Nat.le_of_eq (Nat.sub_add_cancel valid)))) rest

theorem interval_cost {p q b t c lo hi} (ok : (check p q b t).2 = .ok c)
    (contained : Within lo hi c.resources) :
    (c.resources.map Resource.dynamic).sum ≤ (hi - lo) / 7812 := by
  apply sum_bound contained
  intro item mem
  obtain ⟨r, present, rfl⟩ := List.mem_map.mp mem
  exact (((check_iff ..).mp ok).execution r present).cost.1

end Zcash.Experimental.NU8.Authorization.PQ
