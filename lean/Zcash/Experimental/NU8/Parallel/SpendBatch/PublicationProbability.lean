module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedSession

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open scoped BigOperators

abbrev OwnedSession.Coordinates.observations {s : OwnedSession cap} (path : s.Coordinates) :
    List Observation := path.entries.map OwnedEntry.observation

theorem OwnedSession.Coordinates.trace {s : OwnedSession cap} (path : s.Coordinates) :
    s.toSession.Trace path.observations := by
  induction path with
  | stop => exact .stop
  | @issue _ a next w _ ih => exact .step a.coupled (fun v => (next v).toSession) w ih

/-- The used observations must come from the exact checked tickets. Neither
an equal aggregate bit nor a matching payload at another site is sufficient. -/
def OwnedSession.Replay.Uses {s : OwnedSession budget} {before : BatchOwner session cap}
    {rows : List TicketReadback} (r : s.Replay before rows) (used : List Observation) : Prop :=
  ∀ o ∈ used, ∃ (i : Nat) (e : OwnedEntry), r.entries[i]? = some e ∧ o = e.observation

theorem OwnedSession.Replay.uses_iff_subset {s : OwnedSession budget} {before : BatchOwner session cap}
    {rows : List TicketReadback} {r : s.Replay before rows} {used : List Observation} :
    r.Uses used ↔ used ⊆ r.entries.map OwnedEntry.observation := by
  constructor
  · intro uses o mem
    obtain ⟨_, e, entry, rfl⟩ := uses o mem
    exact List.mem_map_of_mem (List.mem_of_getElem? entry)
  · intro subset o mem
    obtain ⟨e, inEntries, rfl⟩ := List.mem_map.mp (subset mem)
    obtain ⟨i, within, found⟩ := List.mem_iff_getElem.mp inEntries
    exact ⟨i, e, List.getElem?_eq_some_iff.mpr ⟨within, found⟩, rfl⟩

/-- A successful terminal readback is a join to the very sampled path. The
path still contains the other reserved entries, including every loss and
retry that was not used for publication. -/
theorem OwnedSession.Replay.uses_of_readback {s : OwnedSession cap} {path : s.Coordinates}
    {rows : List TicketReadback} {r : s.Replay (Owner.start ReservedChunk session cap) rows}
    (ok : s.readback session path rows = some r) (uses : r.Uses used) :
    used ⊆ path.observations := by
  simpa only [s.readback_entries ok] using r.uses_iff_subset.mp uses

private theorem delivered_sample_eq {row : TicketReadback} {s : Opportunity}
    {bytes : ByteArray} {reply : SamplerReply} (allocation : row.allocation = .bytes bytes)
    (aggregate : row.aggregate = .reply reply) (extent : 16 * s.drawCount = bytes.size)
    (x y : s.Raw) : (row.trial s x).sample = (row.trial s y).sample := by
  simp only [TicketReadback.trial, allocation, aggregate, dite_eq_left extent,
    LocalTrial.sample, LocalInput.raw]

/-- The actual allocation determines the observed raw vector of a positive
reply. The ideal coordinate (unused here) is not part of the readback join. -/
theorem OwnedEntry.observation_eq_of_positive_row {a b : OwnedEntry}
    (request : a.request = b.request) (row : a.row = b.row) (checked : a.row.check a.request = true)
    (positive : a.trial.sample.reply.verdict = .ok true) : a.observation = b.observation := by
  have matched := TicketReadback.checked_matches checked a.latent
  obtain ⟨⟨bytes, extent, used⟩, _⟩ :=
    a.trial.positive_equation (a.trial.sample_matches_iff.mp matched) positive
  obtain ⟨allocation, aggregate⟩ := TicketReadback.allocation_readback used
  cases a with
  | mk ar aw ax =>
    cases b with
    | mk br bw bx =>
      change ar = br at request
      change aw = bw at row
      subst br bw
      exact congrArg (Observation.mk ar.opportunity)
        (delivered_sample_eq allocation aggregate extent ax bx)

/-- For each reported positive, match its exact row and frozen request at
its ticket in the same live owner's ledger. This checks ownership and the
entire delivered observation without comparing ideal coupling coordinates. -/
theorem OwnedSession.Replay.uses_of_positive_rows {s : OwnedSession cap} {rows : List TicketReadback}
    (r : s.Replay (Owner.start ReservedChunk session cap) rows) (reports : List OwnedEntry)
    (tickets : ∀ e ∈ reports, rows[e.row.sequence]? = some e.row ∧
      r.owner.issued.toList[e.row.sequence]? = some e.request)
    (positive : ∀ e ∈ reports, e.trial.sample.reply.verdict = .ok true) :
    r.Uses (reports.map OwnedEntry.observation) := by
  intro o mem
  obtain ⟨e, reported, rfl⟩ := List.mem_map.mp mem
  obtain ⟨rowAt, requestAt⟩ := tickets e reported
  rw [← r.rowsExact, List.getElem?_map] at rowAt
  cases present : r.entries[e.row.sequence]? with
  | none => simp [present] at rowAt
  | some seen =>
    have row : e.row = seen.row := by simpa [present] using rowAt.symm
    have request := Option.some.inj (requestAt.symm.trans (r.at_issue present))
    have checked : e.row.check e.request = true := by
      rw [row, request]
      exact r.checked seen (List.mem_of_getElem? present)
    exact ⟨e.row.sequence, seen, present, e.observation_eq_of_positive_row request row checked (positive e reported)⟩

/-- The error is a false source consequence for a result actually published
on this path. Failed candidates appear in the session, not in this list. -/
def IncorrectPublication {α : Type} (outcomes : List α) (valid : α → Prop) : Prop :=
  ∃ result ∈ outcomes, ¬ valid result

private theorem bad_of_incorrect {α : Type} {outcomes : List α} {valid : α → Prop}
    {used : α → List Observation} {observations : List Observation}
    (embedded : ∀ result ∈ outcomes, used result ⊆ observations)
    (sound : ∀ result ∈ outcomes, ¬ TranscriptBad (used result) → valid result)
    (error : IncorrectPublication outcomes valid) : TranscriptBad observations := by
  obtain ⟨result, published, invalid⟩ := error
  have bad : TranscriptBad (used result) := Classical.byContradiction fun safe => invalid (sound result published safe)
  obtain ⟨o, present, rejected⟩ := bad
  exact ⟨o, embedded result published present, rejected⟩

private theorem fin_expect_mono {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ w, f w ≤ g w) :
    (𝔼 w, f w) ≤ 𝔼 w, g w := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

private theorem eventIndicator_nonneg' (e : Prop) : 0 ≤ eventIndicator e := by
  unfold eventIndicator
  split <;> norm_num

private theorem eventIndicator_le_one (e : Prop) : eventIndicator e ≤ 1 := by
  unfold eventIndicator
  split <;> norm_num

private theorem eventIndicator_mono {e f : Prop} (subset : e → f) :
    eventIndicator e ≤ eventIndicator f := by
  by_cases yes : e
  · simp [eventIndicator, yes, subset yes]
  · simpa only [eventIndicator, ite_eq_right yes] using eventIndicator_nonneg' f

/-- Lift the existing experiment to its sampled coordinates before erasing
its exact terminal rows. No second choice of transcript is made. -/
noncomputable def OwnedSession.pathExpectation : (s : OwnedSession cap) → (s.Coordinates → ℚ) → ℚ
  | .stop, f => f .stop
  | .issue a next, f => 𝔼 w : a.World, (next w).pathExpectation fun tail => f (.issue w tail)

noncomputable def OwnedSession.pathProbability (s : OwnedSession cap) (event : s.Coordinates → Prop) : ℚ :=
  s.pathExpectation fun path => eventIndicator (event path)

private theorem OwnedSession.pathExpectation_mono (s : OwnedSession cap) {f g : s.Coordinates → ℚ}
    (le : ∀ path, f path ≤ g path) : s.pathExpectation f ≤ s.pathExpectation g := by
  induction s with
  | stop => exact le .stop
  | issue _ _ ih => exact fin_expect_mono fun w => ih w fun tail => le (.issue w tail)

private theorem OwnedSession.pathExpectation_const (s : OwnedSession cap) (x : ℚ) :
    s.pathExpectation (fun _ => x) = x := by
  induction s with
  | stop => rfl
  | issue _ _ ih => simp only [pathExpectation, ih, Fintype.expect_const]

private theorem OwnedSession.pathExpectation_add_const (s : OwnedSession cap) (f : s.Coordinates → ℚ) (x : ℚ) :
    s.pathExpectation (fun path => f path + x) = s.pathExpectation f + x := by
  induction s with
  | stop => rfl
  | issue a next ih =>
    simp only [pathExpectation, ih, Finset.expect_add_distrib, Fintype.expect_const]

theorem OwnedSession.pathProbability_mono (s : OwnedSession cap) {e f : s.Coordinates → Prop}
    (subset : ∀ path, e path → f path) : s.pathProbability e ≤ s.pathProbability f :=
  s.pathExpectation_mono fun path => eventIndicator_mono (subset path)

theorem OwnedSession.pathProbability_nonneg (s : OwnedSession cap) (event : s.Coordinates → Prop) :
    0 ≤ s.pathProbability event := by
  rw [← s.pathExpectation_const 0]
  exact s.pathExpectation_mono fun path => eventIndicator_nonneg' (event path)

theorem OwnedSession.pathProbability_le_one (s : OwnedSession cap) (event : s.Coordinates → Prop) :
    s.pathProbability event ≤ 1 := by
  rw [← s.pathExpectation_const 1]
  exact s.pathExpectation_mono fun path => eventIndicator_le_one (event path)

theorem OwnedSession.pathProbability_projection (s : OwnedSession cap) (event : List Observation → Prop) :
    s.pathProbability (fun path => event path.observations) = s.toSession.probability event := by
  induction s generalizing event with
  | stop => rfl
  | issue a next ih =>
    change (𝔼 w : a.World, (next w).pathProbability
      (fun tail => event (a.coupled.observation w :: tail.observations))) = _
    exact congrArg (fun f : a.World → ℚ => 𝔼 w, f w)
      (funext fun w => ih w (fun rest => event (a.coupled.observation w :: rest)))

/-- Finite conditional coupling charges `cap` for the whole owner session,
not the number of positive or committed results on the selected path. -/
theorem OwnedSession.path_bad_le (s : OwnedSession cap) (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport)
    (law : s.Law δ μtransport) : s.pathProbability (fun path => TranscriptBad path.observations) ≤
      min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport)) := by
  apply le_min (s.pathProbability_le_one _)
  rw [s.pathProbability_projection]
  exact s.toSession.false_accept_le δnonneg μnonneg law

/-- Bound any incorrectly authorized publication, including a retained
selection reporting observations of multiple earlier accepted edges of
this session. Soundness outside the concrete bad event is a pointwise
semantic theorem about the publication, not a probability premise. -/
theorem OwnedSession.publication_error_le {α : Type} (s : OwnedSession cap)
    (outcomes : s.Coordinates → List α) (used : α → List Observation) (valid : α → Prop)
    (embedded : ∀ path result, result ∈ outcomes path → used result ⊆ path.observations)
    (sound : ∀ path result, result ∈ outcomes path → ¬ TranscriptBad (used result) → valid result)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.pathProbability (fun path => IncorrectPublication (outcomes path) valid) ≤
      min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport)) :=
  (s.pathProbability_mono fun path => bad_of_incorrect (embedded path) (sound path)).trans
    (s.path_bad_le δnonneg μnonneg law)

/-- Public readback form: on a path with a publication, the published
observations must join the successful replay of its actual terminal rows.
No replay is needed on paths without publications; they still contribute
their attempts to the experiment. -/
theorem OwnedSession.readback_publication_error_le {α : Type} (s : OwnedSession cap) (session : Nat)
    (rows : s.Coordinates → List TicketReadback) (outcomes : s.Coordinates → List α)
    (used : α → List Observation) (valid : α → Prop)
    (readback : ∀ path result, result ∈ outcomes path →
      ∃ r, s.readback session path (rows path) = some r ∧ r.Uses (used result))
    (sound : ∀ path result, result ∈ outcomes path → ¬ TranscriptBad (used result) → valid result)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.pathProbability (fun path => IncorrectPublication (outcomes path) valid) ≤
      min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport)) := by
  refine s.publication_error_le outcomes used valid ?_ sound δnonneg μnonneg law
  intro path result published
  obtain ⟨r, ok, uses⟩ := readback path result published
  exact r.uses_of_readback ok uses

/-- Declared budget and worst-case boundary rates for one owner session. -/
structure SessionLimits where
  cap : Nat
  δ : ℚ
  μtransport : ℚ

def SessionLimits.errorCap (limits : SessionLimits) : ℚ :=
  (limits.cap : ℚ) * (1 / (coefficientSpace : ℚ) + limits.δ + limits.μtransport)

/-- One conditional session tree per restart, chosen after the complete
sampled path of the previous session. The dependent continuations retain
all of the preceding paths, not just whether they published successfully. -/
inductive SequentialSessions : List SessionLimits → Type where
  | stop : SequentialSessions []
  | start {limit : SessionLimits} {rest : List SessionLimits} (s : OwnedSession limit.cap)
      (next : s.Coordinates → SequentialSessions rest) : SequentialSessions (limit :: rest)

inductive SequentialSessions.Coordinates : {limits : List SessionLimits} → SequentialSessions limits → Type where
  | stop : Coordinates .stop
  | start {limit : SessionLimits} {rest : List SessionLimits} {s : OwnedSession limit.cap}
      {next : s.Coordinates → SequentialSessions rest}
      (path : s.Coordinates) (tail : Coordinates (next path)) : Coordinates (.start s next)

def SequentialSessions.Coordinates.observations : {s : SequentialSessions limits} → s.Coordinates → List Observation
  | _, .stop => []
  | _, .start path tail => path.observations ++ tail.observations

theorem SequentialSessions.Coordinates.length_le {s : SequentialSessions limits} (path : s.Coordinates) :
    path.observations.length ≤ (limits.map SessionLimits.cap).sum := by
  induction path with
  | stop => exact Nat.le_refl _
  | start head tail ih =>
    simp only [observations, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add head.trace.length_le ih

/-- An observation retained across restarts can come from any of the
actual session replays on the path. Other sessions need not have usable
readbacks to remain present, and charged, in the experiment. -/
inductive SequentialSessions.Coordinates.ReadbackContains (o : Observation) :
    {limits : List SessionLimits} → {s : SequentialSessions limits} → s.Coordinates → Prop where
  | here {limit : SessionLimits} {s : OwnedSession limit.cap} {next : s.Coordinates → SequentialSessions rest}
      {path : s.Coordinates} {rows : List TicketReadback}
      {r : s.Replay (Owner.start ReservedChunk session limit.cap) rows}
      (ok : s.readback session path rows = some r) (used : r.Uses [o]) (tail : (next path).Coordinates) :
      ReadbackContains o (.start path tail)
  | later {limit : SessionLimits} {s : OwnedSession limit.cap} {next : s.Coordinates → SequentialSessions rest}
      (path : s.Coordinates) {tail : (next path).Coordinates} (used : ReadbackContains o tail) :
      ReadbackContains o (.start path tail)

theorem SequentialSessions.Coordinates.ReadbackContains.mem {s : SequentialSessions limits}
    {path : s.Coordinates} (used : path.ReadbackContains o) : o ∈ path.observations := by
  induction used with
  | here ok used _ =>
    exact List.mem_append_left _ ((OwnedSession.Replay.uses_of_readback ok used) List.mem_cons_self)
  | later _ _ ih => exact List.mem_append_right _ ih

/-- Bounds are conditional at every full prior path. This law makes no
assertion of joint independence across sessions or within their outcomes. -/
def SequentialSessions.Law : {limits : List SessionLimits} → SequentialSessions limits → Prop
  | _, .stop => True
  | limit :: _, .start s next =>
    0 ≤ limit.δ ∧ 0 ≤ limit.μtransport ∧ s.Law limit.δ limit.μtransport ∧ ∀ path, (next path).Law

noncomputable def SequentialSessions.probability : (s : SequentialSessions limits) → (s.Coordinates → Prop) → ℚ
  | .stop, event => eventIndicator (event .stop)
  | .start s next, event => s.pathExpectation fun path => (next path).probability fun tail => event (.start path tail)

theorem SequentialSessions.probability_nonneg (s : SequentialSessions limits) (event : s.Coordinates → Prop) :
    0 ≤ s.probability event := by
  induction s with
  | stop => exact eventIndicator_nonneg' _
  | start s next ih =>
    change 0 ≤ s.pathExpectation _
    rw [← s.pathExpectation_const 0]
    exact s.pathExpectation_mono fun path => ih path _

theorem SequentialSessions.probability_le_one (s : SequentialSessions limits) (event : s.Coordinates → Prop) :
    s.probability event ≤ 1 := by
  induction s with
  | stop => exact eventIndicator_le_one _
  | start s next ih =>
    change s.pathExpectation _ ≤ 1
    rw [← s.pathExpectation_const 1]
    exact s.pathExpectation_mono fun path => ih path _

theorem SequentialSessions.probability_mono (s : SequentialSessions limits) {e f : s.Coordinates → Prop}
    (subset : ∀ path, e path → f path) : s.probability e ≤ s.probability f := by
  induction s with
  | stop => exact eventIndicator_mono (subset .stop)
  | start s next ih =>
    exact s.pathExpectation_mono fun path => ih path fun tail => subset (.start path tail)

private theorem transcriptBad_append (a b : List Observation) :
    TranscriptBad (a ++ b) ↔ TranscriptBad a ∨ TranscriptBad b := by
  simp only [TranscriptBad, List.mem_append, or_and_right, exists_or]

private theorem SequentialSessions.bad_le_sum (s : SequentialSessions limits) (law : s.Law) :
    s.probability (fun path => TranscriptBad path.observations) ≤ (limits.map SessionLimits.errorCap).sum := by
  induction s with
  | stop => simp [probability, Coordinates.observations, TranscriptBad, eventIndicator]
  | @start limit rest s next ih =>
    obtain ⟨δnonneg, μnonneg, headLaw, tailLaw⟩ := law
    let remaining := (rest.map SessionLimits.errorCap).sum
    calc
      _ ≤ s.pathExpectation (fun path => eventIndicator (TranscriptBad path.observations) + remaining) := by
        apply s.pathExpectation_mono
        intro path
        change (next path).probability (fun tail => TranscriptBad (path.observations ++ tail.observations)) ≤ _
        by_cases bad : TranscriptBad path.observations
        · have nonneg : 0 ≤ remaining :=
            ((next path).probability_nonneg _).trans (ih path (tailLaw path))
          exact ((next path).probability_le_one _).trans (by simpa [eventIndicator, bad] using nonneg)
        · have same :
              (fun tail : (next path).Coordinates => TranscriptBad (path.observations ++ tail.observations)) =
                (fun tail => TranscriptBad tail.observations) := by
            funext tail
            exact propext ((transcriptBad_append _ _).trans
              ⟨fun h => h.resolve_left bad, Or.inr⟩)
          rw [same]
          simpa only [eventIndicator, ite_eq_right bad, zero_add] using ih path (tailLaw path)
      _ = s.pathProbability (fun path => TranscriptBad path.observations) + remaining :=
        s.pathExpectation_add_const _ _
      _ ≤ limit.errorCap + remaining := add_le_add ((s.path_bad_le δnonneg μnonneg headLaw).trans (min_le_right _ _)) le_rfl
      _ = _ := rfl

/-- Lifetime publication bound for dependent sequential sessions. The event
may include publications at any prior step, including retained selection
which reuses observations from earlier sessions. Reuse does not generate
new coins; a retry uses a fresh charged coordinate in its actual session. -/
theorem SequentialSessions.publication_error_le {α : Type} (s : SequentialSessions limits)
    (outcomes : s.Coordinates → List α) (used : α → List Observation) (valid : α → Prop)
    (embedded : ∀ path result, result ∈ outcomes path → used result ⊆ path.observations)
    (sound : ∀ path result, result ∈ outcomes path → ¬ TranscriptBad (used result) → valid result)
    (law : s.Law) : s.probability (fun path => IncorrectPublication (outcomes path) valid) ≤
      min 1 (limits.map SessionLimits.errorCap).sum :=
  le_min (s.probability_le_one _) ((s.probability_mono fun path =>
    bad_of_incorrect (embedded path) (sound path)).trans (s.bad_le_sum law))

/-- The lifetime readback form covers mixed histories: each publication-used
observation may be attributed to its own session on the same sampled path. -/
theorem SequentialSessions.readback_publication_error_le {α : Type} (s : SequentialSessions limits)
    (outcomes : s.Coordinates → List α) (used : α → List Observation) (valid : α → Prop)
    (readback : ∀ path result, result ∈ outcomes path → ∀ o ∈ used result, path.ReadbackContains o)
    (sound : ∀ path result, result ∈ outcomes path → ¬ TranscriptBad (used result) → valid result)
    (law : s.Law) : s.probability (fun path => IncorrectPublication (outcomes path) valid) ≤
      min 1 (limits.map SessionLimits.errorCap).sum :=
  s.publication_error_le outcomes used valid (fun path result seen _ mem => (readback path result seen _ mem).mem)
    sound law

end Zcash.Experimental.NU8.Parallel.SpendBatch
