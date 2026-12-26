module

public import Zcash.Chain.Historical.Witness.ObserverExec
public import Zcash.Chain.Historical.CutProofs

@[expose] public section

namespace Zcash.Chain.Historical.Witness.Observer

open Branch
open Zcash.Validation.Historical.CheckedHistory (AcceptedOccurrence)

variable {α ι : Type} {p : ι} {b : Interpreters} {owner : Nat} {seed : α}
    {push : α → AcceptedOccurrence → Option α} {c : Controller}

private theorem extend_append (push : α → AcceptedOccurrence → Option α)
    (first rest : List AcceptedOccurrence) (prior : List α) :
    extendCheckpoints push prior (first ++ rest) =
      (extendCheckpoints push prior first >>= fun middle => extendCheckpoints push middle rest) := by
  induction first generalizing prior with
  | nil => rfl
  | cons x xs ih =>
    cases prior with
    | nil => rfl
    | cons h hs =>
      cases hp : push h x <;> simp [extendCheckpoints, hp, Option.bind, ih]

private theorem extend_frame {xs : List AcceptedOccurrence} {prior output : List α}
    (success : extendCheckpoints push prior xs = some output) :
    ∃ added, output = added ++ prior ∧ added.length = xs.length := by
  induction xs generalizing prior with
  | nil =>
    cases success
    exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    cases prior with
    | nil => simp [extendCheckpoints] at success
    | cons h hs =>
      cases hp : push h x with
      | none => simp [extendCheckpoints, hp] at success
      | some next =>
        obtain ⟨added, same, length⟩ := ih (by simpa [extendCheckpoints, hp] using success)
        exact ⟨added ++ [next], by simp [same, List.append_assoc], by simp [length]⟩

private theorem extend_head (push : α → AcceptedOccurrence → Option α)
    (xs : List AcceptedOccurrence) (h : α) (prior : List α) :
    (extendCheckpoints push (h :: prior) xs >>= List.head?) = reconstruct h push xs := by
  induction xs generalizing h prior with
  | nil => rfl
  | cons x xs ih =>
    cases hp : push h x <;> simp [extendCheckpoints, reconstruct, List.foldlM, hp, Option.bind] <;>
      exact ih _ _

/-- The suffix of the stack is exactly the stack at the earlier cut. -/
theorem checkpoints_drop {first rest : List AcceptedOccurrence} {output : List α}
    (success : checkpoints seed push (first ++ rest) = some output) :
    checkpoints seed push first = some (output.drop rest.length) := by
  simp only [checkpoints, extend_append] at success
  cases h : extendCheckpoints push [seed] first with
  | none => simp [h, Option.bind] at success
  | some middle =>
    rw [h] at success
    obtain ⟨added, same, length⟩ := extend_frame success
    simp only [checkpoints, h, same, ← length, List.drop_append_length]

private theorem newOccurrences_eq (count : Nat) (records : List Edge) (suffix : List AcceptedOccurrence) :
    newOccurrences count records suffix = (records.take count).reverse.map occurrence ++ suffix := by
  induction count generalizing records suffix with
  | zero => rfl
  | succ n ih =>
    cases records <;> simp [newOccurrences, ih, List.reverse_cons, List.map_append, List.append_assoc]

/-- A supplied cache has to represent the exact published occurrences under
the fixed updater. Neither the cut count nor an equal root is an invariant. -/
structure Exact (store : Store p owner seed push c) : Prop where
  cut_eq : store.tipCut = c.active.records.length
  replays : checkpoints seed push (occurrences c.active) = some store.checkpoints

theorem checkpoint_count {store : Store p owner seed push c} (exact : Exact store) :
    store.checkpoints.length = store.tipCut + 1 := by
  obtain ⟨added, same, length⟩ := extend_frame exact.replays
  simp [same, length, occurrences, exact.cut_eq]

theorem build_eq_some_iff {store : Store p owner seed push c} :
    build p owner seed push c = some store ↔ Exact store := by
  constructor
  · intro done
    unfold build at done
    cases h : checkpoints seed push (occurrences c.active) with
    | none => simp [h] at done
    | some cache =>
      have same := Option.some.inj (by simpa only [h, Option.map_some] using done)
      subst store
      exact ⟨rfl, h⟩
  · rintro ⟨cut, replay⟩
    cases store
    simp_all [build]

theorem build_available_iff :
    (build p owner seed push c).isSome = true ↔
      (reconstruct seed push (occurrences c.active)).isSome = true := by
  rw [← extend_head push (occurrences c.active) seed []]
  change (build p owner seed push c).isSome = true ↔
    ((checkpoints seed push (occurrences c.active)).bind List.head?).isSome = true
  cases h : checkpoints seed push (occurrences c.active) with
  | none => simp [build, h]
  | some output =>
    obtain ⟨added, same, _⟩ := extend_frame h
    subst output
    cases added <;> simp [build, h]

private theorem prefix_checkpoint {store : Store p owner seed push c} (exact : Exact store) (cut : Nat) :
    checkpoints seed push ((occurrences c.active).take cut) =
      some (store.checkpoints.drop (store.tipCut - cut)) := by
  let xs := occurrences c.active
  have split : checkpoints seed push (xs.take cut ++ xs.drop cut) = some store.checkpoints := by
    simpa [xs] using exact.replays
  have head := checkpoints_drop split
  have length : (xs.drop cut).length = store.tipCut - cut := by
    simp [xs, occurrences, exact.cut_eq]
  rw [length] at head
  exact head

/-- A supported cut is the independent fold of exactly its chronological
prefix. The bounds premise prevents `take` from saturating past the tip. -/
theorem select_eq_reconstruct {store : Store p owner seed push c} (exact : Exact store)
    {cut : Nat} (bound : cut ≤ c.active.records.length) :
    select store cut = reconstruct seed push ((occurrences c.active).take cut) := by
  have head := extend_head push ((occurrences c.active).take cut) seed []
  change (checkpoints seed push ((occurrences c.active).take cut) >>= List.head?) = _ at head
  rw [prefix_checkpoint exact cut] at head
  simpa [select, exact.cut_eq, bound] using head

theorem select_genesis {store : Store p owner seed push c} (exact : Exact store) :
    select store 0 = some seed := by
  simpa [reconstruct] using select_eq_reconstruct exact (Nat.zero_le c.active.records.length)

theorem select_out_of_range {store : Store p owner seed push c} (exact : Exact store)
    {cut : Nat} (bound : c.active.records.length < cut) : select store cut = none := by
  simp [select, exact.cut_eq, Nat.not_le.mpr bound]

/-- The original occurrence lists concatenate over an actual retained cut. -/
theorem extension_occurrences {base tip : Path} {edges : List Edge}
    (ext : Extension b base edges tip) : occurrences tip = occurrences base ++ edges.map occurrence := by
  simp [occurrences, ext.records, List.map_append]

theorem extension_profile {base tip : Path} {edges : List Edge}
    (ext : Extension b base edges tip) : tip.state.profile = base.state.profile := by
  induction ext with
  | here => rfl
  | next _ seen ih => exact (journal_of_source seen.source).profile_preserved.trans ih

/-- Prefix transport uses equality of accepted occurrences, not equality of
roots, heights, or even merely the original input bytes of an unverified tip. -/
theorem extension_prefix {base tip : Path} {edges : List Edge}
    (ext : Extension b base edges tip) :
    (occurrences tip).take base.records.length = occurrences base := by
  rw [extension_occurrences ext]
  exact List.take_left' (by simp [occurrences])

/-- Successful cuts are taken from the actual old keys and the published
alternative. The number of new records is the actual successful progress. -/
theorem switch_cut {check : Checker Id} (sound : Refines b check) {keys blocks}
    (history : Certified b c.active) (done : (switchM check c keys blocks).failure = none) :
    let answer := switchM check c keys blocks
    ∃ base old fresh,
      rewind c.generation c.active keys = .ok base ∧ Certified b base ∧
      Extension b base old c.active ∧ old.length = keys.length ∧
      Extension b base fresh answer.published.active ∧ fresh.length = answer.progress := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at done
  | ok base =>
    obtain ⟨certified, old, discarded, removed⟩ := rewind_cut history cut
    cases h : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, h, bind, pure, settle,
        Zcash.Chain.Retained.settle] at done
    | ok result =>
      obtain ⟨fresh, built, sources, _⟩ := rebuild_history sound (base := base) .here h
      simp only [List.nil_append] at built
      have added := congrArg List.length sources
      simp only [List.length_map] at added
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, h, bind, pure, settle,
        Zcash.Chain.Retained.settle]
      split <;> exact ⟨base, old, fresh, rfl, certified, discarded, removed, built, added⟩

/-- Whenever the old cache is exact, private suffix replay and independent
reconstruction give precisely the same result, including unavailability. -/
theorem follow_replacement {store : Store p owner seed push c} (exact : Exact store)
    {keys answer base old fresh} (done : answer.failure = none)
    (oldPath : Extension b base old c.active) (removed : old.length = keys.length)
    (newPath : Extension b base fresh answer.published.active) (added : fresh.length = answer.progress) :
    follow store keys answer = build p owner seed push answer.published := by
  have oldData := exact.replays
  rw [extension_occurrences oldPath] at oldData
  have retained := checkpoints_drop oldData
  simp only [List.length_map, removed] at retained
  have newRecords : (answer.published.active.records.take answer.progress).reverse.map occurrence =
      fresh.map occurrence := by
    have length : fresh.reverse.length = answer.progress := by simpa using added
    rw [newPath.records, ← length, List.take_append_length, List.reverse_reverse]
  have height : store.tipCut - keys.length + answer.progress =
      answer.published.active.records.length := by
    rw [exact.cut_eq, oldPath.records, newPath.records, List.length_append, List.length_append]
    simp [← removed, ← added]
    omega
  change extendCheckpoints push [seed] (occurrences base) =
    some (store.checkpoints.drop keys.length) at retained
  simp only [follow, done, newOccurrences_eq, List.append_nil, newRecords, height, build, extension_occurrences newPath,
    checkpoints, extend_append, retained]
  rfl

/-- Controller failure does not alter semantic certificates or the cut stack. -/
theorem follow_failure {store : Store p owner seed push c} {keys answer}
    (failed : answer.failure ≠ none) :
    ∃ next, follow store keys answer = some next ∧
      next.tipCut = store.tipCut ∧ next.checkpoints = store.checkpoints ∧
      ∀ cut, select next cut = select store cut := by
  cases status : answer.failure with
  | none => exact (failed status).elim
  | some reason => exact ⟨⟨store.tipCut, store.checkpoints⟩, by simp only [follow, status],
      rfl, rfl, fun _ => rfl⟩

private theorem follow_unchanged {store : Store p owner seed push c} (exact : Exact store)
    {keys answer} (failed : answer.failure ≠ none) (unchanged : answer.published.active = c.active) :
    follow store keys answer = build p owner seed push answer.published := by
  obtain ⟨next, output, cut, data, _⟩ := follow_failure (store := store) (keys := keys) failed
  rw [output, eq_comm, build_eq_some_iff]
  exact ⟨by rw [cut, unchanged, exact.cut_eq], by rw [unchanged, exact.replays, data]⟩

/-- Both successful publication and refusal agree with genesis replay of the
actual published path. The observer never influences the outcome. -/
theorem follow_switch {check : Checker Id} (sound : Refines b check)
    (history : Certified b c.active) {store : Store p owner seed push c} (exact : Exact store)
    (keys : List Handle) (blocks : List Candidate) :
    follow store keys (switchM check c keys blocks) =
      build p owner seed push (switchM check c keys blocks).published := by
  by_cases done : (switchM check c keys blocks).failure = none
  · obtain ⟨_, _, _, _, _, oldPath, removed, newPath, added⟩ := switch_cut sound history done
    exact follow_replacement exact done oldPath removed newPath added
  · exact follow_unchanged exact done (atomic_failure done)

/-- The accepted cut prefix is identical before and after a successful
replacement, and both endpoints keep the same validated deployment. -/
theorem switch_shared_prefix {check : Checker Id} (sound : Refines b check) {keys blocks}
    (history : Certified b c.active) (done : (switchM check c keys blocks).failure = none) :
    let next := (switchM check c keys blocks).published.active
    ∃ base, rewind c.generation c.active keys = .ok base ∧ Certified b base ∧
      base.records.length = c.active.records.length - keys.length ∧
      base.state.profile = c.active.state.profile ∧ base.state.profile = next.state.profile ∧
      (occurrences c.active).take base.records.length = occurrences base ∧
      (occurrences next).take base.records.length = occurrences base := by
  obtain ⟨base, old, fresh, restored, cert, oldPath, removed, newPath, _⟩ := switch_cut sound history done
  refine ⟨base, restored, cert, ?_, (extension_profile oldPath).symm,
    (extension_profile newPath).symm, extension_prefix oldPath, extension_prefix newPath⟩
  simp [oldPath.records, ← removed]

private theorem certified_cut {tip : Path} (history : Certified b tip) {cut : Nat}
    (bound : cut ≤ tip.records.length) :
    ∃ base old, Certified b base ∧ Extension b base old tip ∧ base.records.length = cut := by
  induction history with
  | genesis initialized =>
    have zero : cut = 0 := Nat.eq_zero_of_le_zero bound
    exact ⟨_, [], .genesis initialized, .here, zero.symm⟩
  | @step parent issued source result prior seen ih =>
    by_cases atTip : cut = parent.records.length + 1
    · exact ⟨_, [], .step prior seen, .here, atTip.symm⟩
    · change cut ≤ parent.records.length + 1 at bound
      obtain ⟨base, old, cert, ext, length⟩ := ih (by omega)
      exact ⟨base, _, cert, .next ext seen, length⟩

/-- An exact store has an available checkpoint at every retained cut. A
failed updater does not create an exact store for a longer branch. -/
theorem select_available {store : Store p owner seed push c} (exact : Exact store)
    {cut : Nat} (bound : cut ≤ c.active.records.length) : ∃ value, select store cut = some value := by
  have pref := prefix_checkpoint exact cut
  obtain ⟨added, same, _⟩ := extend_frame pref
  simp only [select, show cut ≤ store.tipCut by rwa [exact.cut_eq], ↓reduceIte]
  have atHead := List.head?_drop (l := store.checkpoints) (i := store.tipCut - cut)
  rw [same] at atHead
  cases added with
  | nil => exact ⟨seed, atHead.symm⟩
  | cons h hs => exact ⟨h, atHead.symm⟩

/-- Select an authenticated ancestor and reconstruct its snapshot from its
own exact originals, under the same runtime deployment and interpretation. -/
theorem select_certified (history : Certified b c.active)
    {store : Store p owner seed push c} (exact : Exact store) {cut : Nat}
    (bound : cut ≤ c.active.records.length) :
    ∃ base old value, Certified b base ∧ Extension b base old c.active ∧
      base.records.length = cut ∧ base.state.profile = c.active.state.profile ∧
      occurrences base = (occurrences c.active).take cut ∧
      select store cut = some value ∧ reconstruct seed push (occurrences base) = some value := by
  obtain ⟨base, old, cert, ext, length⟩ := certified_cut history bound
  obtain ⟨value, found⟩ := select_available exact bound
  have originals := (extension_prefix ext).symm
  rw [length] at originals
  refine ⟨base, old, value, cert, ext, length, (extension_profile ext).symm, originals, found, ?_⟩
  rwa [originals, ← select_eq_reconstruct exact bound]

/-- Every checkpoint wholly in the actual common prefix is independent of
the chosen suffix, including when a root repeats along either branch. -/
theorem select_shared {d : Controller} {base : Path} {old fresh : List Edge}
    {prior : Store p owner seed push c} {next : Store p owner seed push d}
    (oldExact : Exact prior) (newExact : Exact next)
    (oldPath : Extension b base old c.active) (newPath : Extension b base fresh d.active)
    {cut : Nat} (bound : cut ≤ base.records.length) : select next cut = select prior cut := by
  have left : cut ≤ c.active.records.length := by
    rw [oldPath.records, List.length_append]
    omega
  have right : cut ≤ d.active.records.length := by
    rw [newPath.records, List.length_append]
    omega
  have eqLeft := congrArg (List.take cut) (extension_prefix oldPath)
  have eqRight := congrArg (List.take cut) (extension_prefix newPath)
  simp only [List.take_take, Nat.min_eq_left bound] at eqLeft eqRight
  rw [select_eq_reconstruct oldExact left, select_eq_reconstruct newExact right, eqLeft, eqRight]

/-- Transport a selected checkpoint across the actual successful publication,
provided its whole source prefix lies at or before the rewind cut. -/
theorem select_switch_shared {check : Checker Id} (sound : Refines b check)
    (history : Certified b c.active) {keys blocks}
    {prior : Store p owner seed push c}
    {next : Store p owner seed push (switchM check c keys blocks).published}
    (exact : Exact prior) (done : (switchM check c keys blocks).failure = none)
    (observed : follow prior keys (switchM check c keys blocks) = some next)
    {cut : Nat} (bound : cut ≤ c.active.records.length - keys.length) :
    select next cut = select prior cut := by
  obtain ⟨base, _, _, _, _, oldPath, removed, newPath, _⟩ := switch_cut sound history done
  have newExact := build_eq_some_iff.mp ((follow_switch sound history exact keys blocks).symm.trans observed)
  apply select_shared exact newExact oldPath newPath
  simpa [oldPath.records, ← removed] using bound

/-- Explicit detach uses the same retained cut as the controller and never
runs the updater. A rejected detach leaves the semantic store unchanged. -/
theorem follow_detach (history : Certified b c.active) {store : Store p owner seed push c}
    (exact : Exact store) (keys : List Handle) :
    follow store keys (detach c keys) = build p owner seed push (detach c keys).published := by
  cases cut : rewind c.generation c.active keys with
  | error reason =>
    apply follow_unchanged exact <;> simp [detach, cut, retire]
  | ok base =>
    obtain ⟨_, old, ext, removed⟩ := rewind_cut history cut
    have success : (detach c keys).failure = none := by simp [detach, cut]
    have newPath : Extension b base [] (detach c keys).published.active := by
      simpa [detach, cut] using (Forward.here : Extension b base [] base)
    exact follow_replacement exact success ext removed newPath (by simp [detach, cut])

/-- A successful explicit detach simply drops one checkpoint per key.
No updater call or newly allocated source segment is needed. -/
theorem follow_detach_success {store : Store p owner seed push c} {keys base}
    (restored : rewind c.generation c.active keys = .ok base) :
    ∃ next, follow store keys (detach c keys) = some next ∧
      next.tipCut = store.tipCut - keys.length ∧ next.checkpoints = store.checkpoints.drop keys.length := by
  refine ⟨⟨store.tipCut - keys.length, store.checkpoints.drop keys.length⟩, ?_, rfl, rfl⟩
  simp [detach, restored, follow, newOccurrences, extendCheckpoints]

/-- A detached store exposes the ancestor's cuts, and refuses every later
cut rather than selecting the old tip or substituting a repeated root. -/
theorem select_detach (history : Certified b c.active) {keys base}
    {prior : Store p owner seed push c} {next : Store p owner seed push (detach c keys).published}
    (exact : Exact prior) (restored : rewind c.generation c.active keys = .ok base)
    (observed : follow prior keys (detach c keys) = some next) (cut : Nat) :
    select next cut = if cut ≤ base.records.length then select prior cut else none := by
  have newExact := build_eq_some_iff.mp ((follow_detach history exact keys).symm.trans observed)
  have active : (detach c keys).published.active = base := by simp [detach, restored]
  by_cases bound : cut ≤ base.records.length
  · have oldPath := (rewind_cut history restored).2
    obtain ⟨old, ext, _⟩ := oldPath
    have newPath : Extension b base [] (detach c keys).published.active := by rw [active]; exact .here
    rw [ite_eq_left bound]
    exact select_shared exact newExact ext newPath bound
  · rw [ite_eq_right bound]
    apply select_out_of_range newExact
    simpa [active] using Nat.lt_of_not_ge bound

/-- Extending by one accepted block uses its actual published occurrence. -/
theorem follow_advance (history : Certified b c.active) {store : Store p owner seed push c}
    (exact : Exact store) (candidate : Candidate) :
    follow store [] (advance b c candidate) = build p owner seed push (advance b c candidate).published :=
  follow_switch (validate_refines b) history exact [] [candidate]

/-- The successful one-block publication takes exactly one updater step
from the cached tip and shares the entire prior checkpoint stack. -/
theorem follow_install {store : Store p owner seed push c} {candidate : Candidate}
    (accepted : Checked c candidate) :
    follow store [] ⟨install accepted, none, 1⟩ =
      (store.checkpoints.head? >>= fun before =>
        (push before (occurrence (recorded accepted))).map fun after =>
          (⟨store.tipCut + 1, after :: store.checkpoints⟩ : Store p owner seed push (install accepted))) := by
  cases hs : store.checkpoints with
  | nil => simp [follow, install, newOccurrences, extendCheckpoints, hs]
  | cons h hs' =>
    cases update : push h (occurrence (recorded accepted)) <;>
      simp only [recorded] at update <;>
      simp [follow, install, newOccurrences, extendCheckpoints, hs, recorded, update]

/-- A common cut picked by work selection refers to the same retained
checkpoint as querying its cut directly, before attempting replacement. -/
theorem select_common_cut {book : Selection.Book} (history : Certified b book.current.active)
    {store : Store p owner seed push book.current} (exact : Exact store) (tip : Selection.Tip) :
    let cut := Selection.cut book.current.active tip.path
    ∃ base value, rewind book.current.generation book.current.active (Selection.handles book tip) = .ok base ∧
      Certified b base ∧ base.records.length = cut ∧ base.state.profile = book.current.active.state.profile ∧
      occurrences base = (occurrences book.current.active).take cut ∧
      select store cut = some value ∧ reconstruct seed push (occurrences base) = some value := by
  obtain ⟨base, old, restored, ext, length, _⟩ := Selection.common_cut history tip
  have bound := (Selection.cut_bounds book.current.active tip.path).1
  obtain ⟨value, found⟩ := select_available exact bound
  have originals := (extension_prefix ext).symm
  rw [length] at originals
  refine ⟨base, value, restored, (rewind_cut history restored).1, length, (extension_profile ext).symm,
    originals, found, ?_⟩
  rwa [originals, ← select_eq_reconstruct exact bound]

theorem sameOriginals_iff {inputs : List Input} {records : List Edge} :
    sameOriginals inputs records = true ↔ inputs = records.map Edge.source := by
  induction inputs generalizing records with
  | nil => cases records <;> simp [sameOriginals]
  | cons h hs ih => cases records <;> simp [sameOriginals, ih]

theorem live_iff {store : Store p owner seed push c} {key : LiveHandle p} :
    live store key = true ↔ key.owner = owner ∧ key.generation = c.generation ∧
      key.profile = c.active.state.profile ∧ key.originals = c.active.records.map Edge.source := by
  simp [live, sameOriginals_iff, and_assoc]

@[simp] theorem select_live_self (store : Store p owner seed push c) (cut : Nat) :
    selectLive store (liveHandle store cut) = select store cut := by
  simp [selectLive, live_iff, liveHandle]

theorem select_live_wrong_owner {store : Store p owner seed push c}
    {key : LiveHandle p} (wrong : key.owner ≠ owner) : selectLive store key = none := by
  simp [selectLive, live, wrong]

/-- An authentic old handle stays stale even if its exact original inputs,
profile and root are present again. Generations are unbounded. -/
theorem select_live_stale {d : Controller} {prior : Store p owner seed push c}
    {next : Store p owner seed push d} (newer : c.generation < d.generation) (cut : Nat) :
    selectLive next (liveHandle prior cut) = none := by
  simp [selectLive, live, liveHandle, Nat.ne_of_lt newer]

/-- An attempted switch retires old live handles on failure as well as on
success, permanently, while logical snapshots at old cuts can still agree. -/
theorem select_live_after_switch {check : Checker Id} {keys blocks} {d : Controller}
    {prior : Store p owner seed push c} {next : Store p owner seed push d}
    (future : Reachable (switchM check c keys blocks).published d) (cut : Nat) :
    selectLive next (liveHandle prior cut) = none :=
  select_live_stale (Nat.lt_of_lt_of_le (switch_fresh check c keys blocks) future.monotone) cut

/-- Even a live handle scoped to a checker call on the private alternative is
retired when that attempt settles, including the checker call that refused. -/
theorem select_live_after_attempt {check : Checker Id} {keys blocks base scope input} {d : Controller}
    {attempt : Store p owner seed push scope} {next : Store p owner seed push d}
    (restored : rewind c.generation c.active keys = .ok base)
    (issued : Issued check ⟨base, c.generation⟩ blocks scope input)
    (future : Reachable (switchM check c keys blocks).published d) (cut : Nat) :
    selectLive next (liveHandle attempt cut) = none :=
  select_live_stale
    (Nat.lt_of_lt_of_le (issued_before_publication restored issued) future.monotone) cut

theorem select_live_after_detach {keys} {d : Controller}
    {prior : Store p owner seed push c} {next : Store p owner seed push d}
    (future : Reachable (detach c keys).published d) (cut : Nat) :
    selectLive next (liveHandle prior cut) = none := by
  have newer : c.generation < (detach c keys).published.generation := by
    unfold detach
    split <;> simp [retire]
  exact select_live_stale (Nat.lt_of_lt_of_le newer future.monotone) cut

end Zcash.Chain.Historical.Witness.Observer
