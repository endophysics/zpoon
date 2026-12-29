module

public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Chain.Historical.SaplingLocalSelected
public import Zcash.Chain.Historical.SelectionProofs
import all Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical
open SaplingGroth16 UtxoProvenance
open CheckedHistory (AcceptedOccurrence)

/-- The selected edge owns the exact result, local inventory, bytes,
received time and interpreter. There is no separate extraction at selection. -/
theorem LocalObserved.localStep {p keys edge} (seen : LocalObserved p keys edge) :
    ∃ (accepted : LocalAccepted keys), accepted.result = edge.result ∧
      LocalStep p.sha p.blake p.pedersen edge.before edge.source.raw edge.source.receivedAt accepted := by
  obtain ⟨accepted, same, source, tree⟩ := seen
  exact ⟨accepted, same, source, by simpa only [same, Edge.after] using tree⟩

/-- A retained path can start with an already certified common prefix.
Subsequent edges carry their own receipt-independent acceptance proofs. -/
inductive RetainedLocal (p : Interpreters) (keys : Keys) : Path → Prop where
  | common : Certified p path → RetainedLocal p keys path
  | step {parent issued source result} : RetainedLocal p keys parent →
      LocalObserved p keys ⟨issued, source, parent.state, result⟩ →
      RetainedLocal p keys ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem RetainedLocal.sapling {p keys path} (retained : RetainedLocal p keys path) :
    LocalHistory p.sha p.blake p.pedersen keys (occurrences path) path.state := by
  induction retained with
  | common history => exact .common history.sapling
  | @step parent issued source result prior seen ih =>
    obtain ⟨accepted, same, step⟩ := seen.localStep
    simpa [same, occurrences, saplingRecord, occurrence, Edge.after, List.reverse_cons, List.map_append]
      using ih.step step

/-- Handles can only rewind the exact retained path, not an external copy of
a state or another branch selected by an equal Sapling root. -/
theorem RetainedLocal.rewind {p keys path generation handles base}
    (history : RetainedLocal p keys path) (success : rewind generation path handles = .ok base) :
    RetainedLocal p keys base := by
  induction handles generalizing path with
  | nil =>
    have eq := Except.ok.inj success
    exact eq ▸ history
  | cons handle rest ih =>
    cases history with
    | common prefixHistory => exact .common (rewind_cut prefixHistory success).1
    | @step parent issued input result prior seen =>
      by_cases good : applicable generation result.after ⟨issued, input, parent.state, result⟩ handle = true
      · simp only [Branch.rewind, Zcash.Chain.Retained.rewind, undo, good, ↓reduceIte] at success
        exact ih prior success
      · simp [Branch.rewind, Zcash.Chain.Retained.rewind, undo, good] at success
theorem Suffix.localHistory {p keys base fresh tip} (suffix : Suffix base fresh tip)
    (common : RetainedLocal p keys base) (checked : ∀ edge ∈ fresh, LocalObserved p keys edge) :
    RetainedLocal p keys tip := by
  induction suffix with
  | here => exact common
  | @next earlier parent issued source result _ ih =>
    exact .step (ih fun edge mem => checked edge (List.mem_append_left _ mem)) (checked _ (by simp))

/-- Lift the actual checked replacement suffix, with no premise on the
branch's aggregate Sapling proof/signature verdict. This proof accepts the
staged source refinement as well as the pure local checker. -/
theorem switchLocal_history_of {p localKeys c keys blocks} {check : Checker Id}
    (before : RetainedLocal p localKeys c.active)
    (sound : ∀ work input (ok : Checked work input), check work input = .ok ok → LocalObserved p localKeys (recorded ok))
    (success : (switchM check c keys blocks).failure = none) :
    let next := (switchM check c keys blocks).published.active
    RetainedLocal p localKeys next ∧
      ∃ base fresh, rewind c.generation c.active keys = .ok base ∧ Suffix base fresh next ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, LocalObserved p localKeys edge := by
  obtain ⟨base, fresh, cut, suffix, sources, checked⟩ := switch_observed_suffix sound success
  exact ⟨suffix.localHistory (before.rewind cut) checked, base, fresh, cut, suffix, sources, checked⟩

theorem switchLocal_history {p localKeys c keys blocks} (before : RetainedLocal p localKeys c.active)
    (success : (switchM (validateLocal localKeys p) c keys blocks).failure = none) :
    let next := (switchM (validateLocal localKeys p) c keys blocks).published.active
    RetainedLocal p localKeys next ∧
      ∃ base fresh, rewind c.generation c.active keys = .ok base ∧ Suffix base fresh next ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, LocalObserved p localKeys edge :=
  switchLocal_history_of before (fun _ _ _ done => validateLocal_source done) success

/-- A rejected private suffix keeps the original history certificate. A
healthy continuation runs under its own issued owner and appends exactly its
checked result to that unchanged active path. -/
theorem RetainedLocal.healthyAfterFailure {p localKeys c keys blocks input}
    (before : RetainedLocal p localKeys c.active)
    (failed : (switchM (validateLocal localKeys p) c keys blocks).failure ≠ none)
    {ok : Checked (switchM (validateLocal localKeys p) c keys blocks).published input}
    (healthy : validateLocal localKeys p (switchM (validateLocal localKeys p) c keys blocks).published input = .ok ok) :
    (switchM (validateLocal localKeys p) c keys blocks).published.active = c.active ∧
      RetainedLocal p localKeys (install ok).active := by
  obtain ⟨kept, done⟩ := healthy_after_failure failed healthy
  have retained : RetainedLocal p localKeys (switchM (validateLocal localKeys p) c keys blocks).published.active :=
    kept.symm ▸ before
  have succeeded := (switchLocal_history retained (keys := []) (blocks := [input])
    (by rw [done])).1
  rw [done] at succeeded
  exact ⟨kept, succeeded⟩

/-- Read a retained original ordinal. An inherited common-prefix edge is
classified separately; a local edge has the precise parent certificate and
the local acceptance facts needed to open the Spend/Output at that edge. -/
theorem RetainedLocal.atEdge {p keys path} (history : RetainedLocal p keys path)
    {n : Nat} {edge : Edge} (recordedAt : path.records.reverse[n]? = some edge) :
    (∃ common, Certified p common ∧ common.records.reverse[n]? = some edge) ∨
    (LocalHistory p.sha p.blake p.pedersen keys ((occurrences path).take n) edge.before ∧ LocalObserved p keys edge) := by
  induction history with
  | common old => exact .inl ⟨_, old, recordedAt⟩
  | @step parent issued source result prior seen ih =>
    simp only [List.reverse_cons] at recordedAt
    by_cases earlier : n < parent.records.reverse.length
    · rw [List.getElem?_append_left earlier] at recordedAt
      have fits : n ≤ (parent.records.reverse.map occurrence).length := by simpa using earlier.le
      simpa only [occurrences, List.reverse_cons, List.map_append, List.take_append_of_le_length fits] using ih recordedAt
    · have last : n = parent.records.reverse.length := by
        have lt := (List.getElem?_eq_some_iff.mp recordedAt).1
        simp only [List.length_append, List.length_singleton] at lt
        omega
      subst n
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at recordedAt
      subst edge
      have size : parent.records.reverse.length = (parent.records.reverse.map occurrence).length := by simp
      simp only [occurrences, List.reverse_cons, List.map_append]
      rw [List.take_append_of_le_length size.le, List.take_of_length_le size.ge]
      exact .inr ⟨prior.sapling, seen⟩

/-- Turn the indexed physical creator into the exact edge retained on this
branch. Equal commitments on sibling branches cannot select this edge. -/
theorem retainedSaplingOutputEdge {sha hash path blocks position leaf site}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (withinPath : blocks <+: occurrences path) :
    ∃ edge : Edge, path.records.reverse[site.blockIndex]? = some edge ∧ occurrence edge = site.block := by
  have within := (List.getElem?_eq_some_iff.mp origin.atBlock).1
  obtain ⟨suffix, same⟩ := withinPath
  have atBlock : (occurrences path)[site.blockIndex]? = some site.block := by
    rw [← same, List.getElem?_append_left within]
    exact origin.atBlock
  simp only [occurrences, List.getElem?_map] at atBlock
  cases owned : path.records.reverse[site.blockIndex]? with
  | none => simp [owned] at atBlock
  | some edge => exact ⟨edge, rfl, by simpa only [owned, Option.map_some, Option.some.injEq] using atBlock⟩

/-- Resolve the physical path origin to the creator's exact prepared edge and
branch-local parent history. Its prior/common classification prevents treating
a native-prefix receipt as locally checked authorization. -/
theorem RetainedLocal.creatorAt {p keys path blocks position leaf site}
    (retained : RetainedLocal p keys path)
    (origin : SaplingOutputAt p.sha p.blake blocks position leaf site)
    (withinPath : blocks <+: occurrences path) :
    ∃ edge : Edge, path.records.reverse[site.blockIndex]? = some edge ∧ occurrence edge = site.block ∧
      ((∃ common, Certified p common ∧ common.records.reverse[site.blockIndex]? = some edge) ∨
        ∃ (accepted : LocalAccepted keys), accepted.result = edge.result ∧
          saplingRecord edge.before edge.source.raw accepted.result = site.block ∧
          LocalHistory p.sha p.blake p.pedersen keys ((occurrences path).take site.blockIndex) edge.before ∧
          LocalStep p.sha p.blake p.pedersen edge.before edge.source.raw edge.source.receivedAt accepted) := by
  obtain ⟨edge, owned, same⟩ := retainedSaplingOutputEdge origin withinPath
  refine ⟨edge, owned, same, ?_⟩
  rcases retained.atEdge owned with common | ⟨prior, checked⟩
  · exact .inl common
  · obtain ⟨accepted, result, step⟩ := checked.localStep
    exact .inr ⟨accepted, result, by simpa only [result, saplingRecord, occurrence, Edge.after] using same, prior, step⟩

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Selection

open Branch

/-- Winning reapplication publishes exactly the locally checked path. It
does not import the stored contender's state or reuse its verifier transcript. -/
theorem publishLocal_history_of {p localKeys s key} {check : Checker Id}
    (before : RetainedLocal p localKeys s.current.active)
    (sound : ∀ work input (ok : Checked work input), check work input = .ok ok → LocalObserved p localKeys (recorded ok))
    (published : (publish check s key).status = .published) :
    let next := (publish check s key).book.current.active
    RetainedLocal p localKeys next ∧
      ∃ tip base fresh, key = ticket s tip ∧ nominate s = .ok tip ∧ Matches next tip.path ∧
        rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
        Suffix base fresh next ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
        ∀ edge ∈ fresh, LocalObserved p localKeys edge := by
  have live : plan s = .ok key := by
    apply Classical.byContradiction
    intro miss
    rw [stale miss] at published
    contradiction
  obtain ⟨tip, chosen, owned, ran⟩ := bound (check := check) live
  rw [ran] at published ⊢
  obtain ⟨done, matched, installed⟩ := finish_success published
  simp only [installed]
  obtain ⟨history, base, fresh, cut, suffix, originals, localEdges⟩ := switchLocal_history_of before sound done
  exact ⟨history, tip, base, fresh, owned, chosen, matched, cut, suffix, originals, localEdges⟩

theorem publishLocal_history {p localKeys s key}
    (before : RetainedLocal p localKeys s.current.active)
    (published : (publish (validateLocal localKeys p) s key).status = .published) :
    RetainedLocal p localKeys (publish (validateLocal localKeys p) s key).book.current.active :=
  (publishLocal_history_of before (fun _ _ _ done => validateLocal_source done) published).1

end Zcash.Chain.Historical.Selection
