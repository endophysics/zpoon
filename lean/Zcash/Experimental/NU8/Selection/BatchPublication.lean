module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Selection.Managed
public import Zcash.Experimental.NU8.Selection.ReplayIO
public import Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Experimental.NU8.Parallel.SpendBatch.PublicationProbability

@[expose] public section

namespace Zcash.Experimental.NU8.Selection

open Zcash.Chain.Historical Acceptance Parallel.SpendBatch

/-- The selected policy is allowed to change between newly issued checks.
Previously installed frames keep the assurance they actually obtained. -/
def batchStaged (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (modern : Nat → Scope → Sum (Backend Id) (BatchBackend Id)) : Validators Id :=
  ⟨fun session c x => Branch.validateM (old session c x) c x, fun session q =>
    match modern session q with
    | .inl deterministic => validateM deterministic q
    | .inr optIn => validateBatchM optIn q⟩

theorem batchStaged_refines {m : Meaning}
    (old : Nat → Branch.Controller → Branch.Candidate → Branch.Backend Id)
    (modern : Nat → Scope → Sum (Backend Id) (BatchBackend Id))
    (historical : ∀ session, Branch.Refines (primitives m) ((batchStaged old modern).historical session))
    (truth : ∀ session q, match modern session q with
      | .inl b => Faithful m q b
      | .inr b => Batch.Faithful m q b) : RefinesOutside m (batchStaged old modern) := by
  refine ⟨historical, ?_⟩
  intro session q out ok safe
  have honest := truth session q
  cases mode : modern session q with
  | inl backend =>
    exact staged_step (by simpa only [mode] using honest) (by simpa only [batchStaged,mode] using ok)
  | inr backend =>
    simp only [mode] at honest
    have success : validateBatchM backend q = .ok out := by simpa only [batchStaged,mode] using ok
    obtain ⟨_,_,_,_,_,_,domain,prepared,checked,_,_,_,_,_,result,_,_⟩ :=
      validateBatchM_steps honest.hashes honest.sapling honest.action success
    exact staged_step_exact domain prepared checked (honest.header _) result
      (fun prior => Batch.validate_sound honest prior success safe)

theorem Image.batchEntries_positive {image : Image} {entry : OwnedEntry} (found : entry ∈ image.batchEntries) :
    entry.trial.sample.reply.verdict = .ok true := by
  obtain ⟨edge,_,seen⟩ := List.mem_flatMap.mp found
  exact edge.checked.assurance.positive entry seen

/-- Both the newly issued installed path and the actual eligible contender
set can influence a published maximum. An unchecked notice is not itself
an eligible contender. -/
structure BatchPublication (v : Validators Id) where
  before : Book
  key : Ticket
  published : (publishM v before key).status = .published

def BatchPublication.after (x : BatchPublication v) : Book := (publishM v x.before x.key).book

def BatchPublication.entries (x : BatchPublication v) : List OwnedEntry :=
  x.after.current.active.image.batchEntries ++ (eligible x.before).flatMap (·.path.image.batchEntries)

def BatchPublication.events (x : BatchPublication v) : List Observation := x.entries.map OwnedEntry.observation

theorem BatchPublication.entries_positive (x : BatchPublication v) (e : OwnedEntry) (h : e ∈ x.entries) :
    e.trial.sample.reply.verdict = .ok true := by
  rcases List.mem_append.mp h with h | h
  · exact Image.batchEntries_positive h
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    exact Image.batchEntries_positive h

def BatchPublication.Authorized (m : Meaning) (root : Branch.Path) (x : BatchPublication v) : Prop :=
  ∃ winnerTip, Greatest (roster x.before) winnerTip ∧ x.key = ticket x.before winnerTip ∧
    Matches x.after.current.active winnerTip.path ∧
    imageInputs x.after.current.active.image = imageInputs winnerTip.path.image ∧
    Certified m root x.after.current.active.image ∧
    ∀ t ∈ eligible x.before, Certified m root t.path.image

/-- The same retained paths, eligibility, first-seen tie rule and complete
state comparison as ordinary greatest-work publication. Only the source
consequence of the eligible and newly checked edges is conditional. -/
theorem BatchPublication.sound {m root} (x : BatchPublication v)
    (registry : Registry.Sound v (primitives m) root x.before)
    (current : Valid v root x.before.current.session x.before.current.active)
    (laws : RefinesOutside m v) (safe : ¬ TranscriptBad x.events) : x.Authorized m root := by
  obtain ⟨u,_,_,nominated,eq,_,_,_,_,_,_,_,_,session,valid,agreement,_,_,_⟩ :=
    Atomic.publication current x.published
  have selected := (Registry.nomination nominated).1
  have compare := Zcash.Chain.Historical.Selection.choose_best
    (work := score) (rank := Tip.rank) (xs := eligible x.before) selected
  have eligibleCert : ∀ t ∈ eligible x.before, Certified m root t.path.image := by
    intro t member
    apply (registry.valid t (Registry.eligible_iff.mp member).1).certified_outside registry.journal.rootHistory laws
    rintro ⟨o,seen,bad⟩
    rw [← t.path.image.batchEntries_exact] at seen
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp seen
    exact safe ⟨_, List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,member,present⟩)), bad⟩
  obtain ⟨mem,allowed⟩ := Registry.eligible_iff.mp compare.1
  have best : Greatest (roster x.before) u := by
    refine ⟨mem,allowed,score u,(eligibleCert u compare.1).total,?_⟩
    intro contender known policy work total
    have member := Registry.eligible_iff.mpr ⟨known,policy⟩
    rw [SourceTotal.unique total (eligibleCert contender member).total]
    exact compare.2 contender member
  refine ⟨u,best,eq,agreement,?_,?_,eligibleCert⟩
  · change imageInputs (Atomic.publish v x.before x.key).book.current.active.image = _
    rw [valid.inputs,(registry.valid u mem).inputs,agreement.1]
  · apply valid.certified_outside registry.journal.rootHistory laws
    rintro ⟨o,seen,bad⟩
    change o ∈ x.after.current.active.image.batch at seen
    rw [← x.after.current.active.image.batchEntries_exact] at seen
    obtain ⟨entry,present,rfl⟩ := List.mem_map.mp seen
    exact safe ⟨_,List.mem_map_of_mem (List.mem_append_left _ present),bad⟩

/-- Read back the live issue order, then check every used positive by the
exact receipt row and frozen request at its ticket. All charged competing,
failed and abandoned opportunities still contribute to the session cap. -/
theorem batch_publication_error_le {m root} {cap : Nat} (s : OwnedSession cap) (session : Nat)
    (rows : s.Coordinates → List TicketReadback) (outcomes : s.Coordinates → List (BatchPublication v))
    (history : ∀ path x, x ∈ outcomes path → Registry.Sound v (primitives m) root x.before ∧
      Valid v root x.before.current.session x.before.current.active)
    (laws : RefinesOutside m v)
    (live : ∀ path x, x ∈ outcomes path → ∃ replay, s.readback session path (rows path) = some replay ∧
      ∀ e ∈ x.entries, (rows path)[e.row.sequence]? = some e.row ∧
        replay.owner.issued.toList[e.row.sequence]? = some e.request)
    {δ μ : ℚ} (entropy : 0 ≤ δ) (transport : 0 ≤ μ) (coupling : s.Law δ μ) :
    s.pathProbability (fun path => IncorrectPublication (outcomes path) (BatchPublication.Authorized m root)) ≤
      min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ)) := by
  apply s.readback_publication_error_le session rows outcomes BatchPublication.events _ ?_ ?_ entropy transport coupling
  · intro path x seen
    obtain ⟨replay,ok,tickets⟩ := live path x seen
    exact ⟨replay,ok,replay.uses_of_positive_rows x.entries tickets x.entries_positive⟩
  · intro path x seen safe
    obtain ⟨registry,current⟩ := history path x seen
    exact x.sound registry current laws safe

/-- Process restarts do not upgrade predecessor evidence or reset the scope
of the probability claim. Join all used positives to their original sessions
on this same adaptive path, including any from retained common prefixes. -/
theorem batch_publication_lifetime_error_le {m root} {limits} (s : SequentialSessions limits)
    (outcomes : s.Coordinates → List (BatchPublication v))
    (history : ∀ path x, x ∈ outcomes path → Registry.Sound v (primitives m) root x.before ∧
      Valid v root x.before.current.session x.before.current.active)
    (laws : RefinesOutside m v)
    (live : ∀ path x, x ∈ outcomes path → ∀ o ∈ x.events, path.ReadbackContains o)
    (coupling : s.Law) :
    s.probability (fun path => IncorrectPublication (outcomes path) (BatchPublication.Authorized m root)) ≤
      min 1 (limits.map SessionLimits.errorCap).sum := by
  apply s.readback_publication_error_le outcomes BatchPublication.events _ live ?_ coupling
  intro path x seen safe
  obtain ⟨registry,current⟩ := history path x seen
  exact x.sound registry current laws safe

/-- On different coupled paths the observed validators can deliver different
answers to the same frozen request. Do not fix their realized results before
the experiment samples the coefficients. -/
abbrev RealizedPublication := Σ validators : Validators Id, BatchPublication validators

theorem adaptive_batch_publication_error_le {m root} {cap : Nat} (s : OwnedSession cap) (session : Nat)
    (rows : s.Coordinates → List TicketReadback) (outcomes : s.Coordinates → List RealizedPublication)
    (history : ∀ path x, x ∈ outcomes path → Registry.Sound x.1 (primitives m) root x.2.before ∧
      Valid x.1 root x.2.before.current.session x.2.before.current.active ∧ RefinesOutside m x.1)
    (live : ∀ path x, x ∈ outcomes path → ∃ replay, s.readback session path (rows path) = some replay ∧
      ∀ e ∈ x.2.entries, (rows path)[e.row.sequence]? = some e.row ∧
        replay.owner.issued.toList[e.row.sequence]? = some e.request)
    {δ μ : ℚ} (entropy : 0 ≤ δ) (transport : 0 ≤ μ) (coupling : s.Law δ μ) :
    s.pathProbability (fun path => IncorrectPublication (outcomes path) (fun x => x.2.Authorized m root)) ≤
      min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ)) := by
  apply s.readback_publication_error_le session rows outcomes (fun x => x.2.events) _ ?_ ?_ entropy transport coupling
  · intro path x seen
    obtain ⟨replay,ok,tickets⟩ := live path x seen
    exact ⟨replay,ok,replay.uses_of_positive_rows x.2.entries tickets x.2.entries_positive⟩
  · intro path x seen safe
    obtain ⟨registry,current,laws⟩ := history path x seen
    exact x.2.sound registry current laws safe

theorem adaptive_batch_publication_lifetime_error_le {m root limits} (s : SequentialSessions limits)
    (outcomes : s.Coordinates → List RealizedPublication)
    (history : ∀ path x, x ∈ outcomes path → Registry.Sound x.1 (primitives m) root x.2.before ∧
      Valid x.1 root x.2.before.current.session x.2.before.current.active ∧ RefinesOutside m x.1)
    (live : ∀ path x, x ∈ outcomes path → ∀ o ∈ x.2.events, path.ReadbackContains o)
    (coupling : s.Law) :
    s.probability (fun path => IncorrectPublication (outcomes path) (fun x => x.2.Authorized m root)) ≤
      min 1 (limits.map SessionLimits.errorCap).sum := by
  apply s.readback_publication_error_le outcomes (fun x => x.2.events) _ live ?_ coupling
  intro path x seen safe
  obtain ⟨registry,current,laws⟩ := history path x seen
  exact x.2.sound registry current laws safe

/-- Each fresh modern edge in a real IO replay has the source consequence for
its exact `Ready`, conditioned on predecessor fidelity. Historical edges
retain their existing indexed checked return. -/
inductive BatchSourceEdge (m : Meaning) (v : Validators IO) (c : Controller) (x : Request) : Image → Prop
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (checked : Returned (v.historical c.session (historicalParent c) x.block) (.ok ok)) :
      BatchSourceEdge m v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (checked : Returned (v.modern c.session (modernScope c x)) (.ok ok))
      (source : Preserves m (modernScope c x) ok.after) :
      BatchSourceEdge m v c x (extend c.active.image c.generation x.block.source ok)

private theorem ObservedEdge.batch_mono {v c x i} (h : ObservedEdge v c x i) :
    c.active.image.batch ⊆ i.batch := by
  cases h with
  | historical _ lane _ => simp [Image.batch,(route_old lane).1]
  | modern _ _ _ _ => exact fun _ found => List.mem_append_right _ found

private theorem ObservedEdge.batch_source {m v c x i} (h : ObservedEdge v c x i)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) →
      ∃ b, Returned (validateBatchM b q) (.ok out) ∧ Batch.FaithfulIO m q b)
    (safe : ¬ TranscriptBad i.batch) :
    BatchSourceEdge m v c x i := by
  cases h with
  | historical ok lane checked => exact .historical ok lane checked
  | modern ok lane _ checked =>
    obtain ⟨_, returned, honest⟩ := readback _ _ _ checked
    refine .modern ok lane checked fun faithful =>
      Batch.validateIO_sound honest faithful returned ?_
    rintro ⟨o,seen,bad⟩
    exact safe ⟨o,List.mem_append_left _ seen,bad⟩

private theorem Replayed.batch_mono {v : Validators IO} {c xs final}
    (h : Replayed (@install) (fun c x ok => ObservedEdge v c x ok.image) c xs final) :
    c.active.image.batch ⊆ final.active.image.batch := by
  induction h with
  | nil => exact fun _ mem => mem
  | cons _ edge _ ih => exact fun _ mem => ih (edge.batch_mono mem)

private theorem Replayed.batch_source {m v c xs final}
    (h : Replayed (@install) (fun c x ok => ObservedEdge v c x ok.image) c xs final)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) →
      ∃ b, Returned (validateBatchM b q) (.ok out) ∧ Batch.FaithfulIO m q b)
    (safe : ¬ TranscriptBad final.active.image.batch) :
    Replayed (@install) (fun c x ok => BatchSourceEdge m v c x ok.image) c xs final := by
  induction h with
  | nil => exact .nil
  | cons ok edge tail ih =>
    refine .cons ok (edge.batch_source readback ?_) (ih safe)
    rintro ⟨o,seen,bad⟩
    exact safe ⟨o,tail.batch_mono seen,bad⟩

/-- Apply the IO batch consequence to the fresh suffix that really published.
The readback premise links the successful worker wrapper to the precise
batch backend it ran; this may omit refused, cancelled and unreturned work,
which still counts in the probability experiment. Previously checked common
prefix records are not asserted to have been rerun. -/
theorem publishIO_batch_source {m v book key result}
    (ran : Returned (publishM v book key) result) (success : result.status = .published)
    (readback : ∀ session q out, Returned (v.modern session q) (.ok out) →
      ∃ b, Returned (validateBatchM b q) (.ok out) ∧ Batch.FaithfulIO m q b)
    (safe : ¬ TranscriptBad result.book.current.active.image.batch) :
    ∃ tip base next, winner book = some tip ∧ key = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      Replayed (@install) (fun c x ok => BatchSourceEdge m v c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next ∧
      result.book.current.active = next.active ∧ Matches result.book.current.active tip.path := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,selected,keyEq,cut,replayed,installed,agrees,_⟩ := publishIO executed success
  have same : result.book.current.active = next.active := by rw [installed]; split <;> rfl
  exact ⟨tip,base,next,(Registry.nomination selected).1,keyEq,cut,
    replayed.batch_source readback (by simpa only [same] using safe),same,agrees⟩

/-- Refusal at the actual IO publication boundary preserves both consensus
state and its exact active assurance spine. Independent owner effects,
including retained attempt debits, are not rolled back. -/
theorem publishIO_batch_refused {v book key result}
    (ran : Returned (publishM v book key) result) (failed : result.status ≠ .published) :
    result.book.current.active = book.current.active ∧ result.book.tips = book.tips := by
  obtain ⟨_,_,executed⟩ := ran
  unfold publishM at executed
  cases nominated : nominate book with
  | error f =>
    simp only [nominated] at executed
    cases executed
    exact ⟨rfl,rfl⟩
  | ok tip =>
    by_cases issued : key = ticket book tip
    · simp only [nominated,issued,↓reduceIte] at executed
      obtain ⟨out,_,_,finished⟩ := returned_bind executed
      cases finished
      cases refused : out.failure with
      | some e => simp [finish,refused]
      | none =>
        by_cases same : Matches out.published.active tip.path
        · exact (failed (by simp [finish,refused,same])).elim
        · simp [finish,refused,same]
    · simp only [nominated,issued,↓reduceIte] at executed
      cases executed
      exact ⟨rfl,rfl⟩

end Zcash.Experimental.NU8.Selection
