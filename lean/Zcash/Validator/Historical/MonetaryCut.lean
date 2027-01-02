import Zcash.Validator.Historical.Proofs
import Zcash.Primitives.Sinsemilla.EmptyRoot

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical.Monetary
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Network.Historical Zcash.Upgrades.Historical

local notation "Concrete" => WorkerLocalExecution.interpretations

private theorem joinSuffix {a b c : Path} {xs ys : List Edge}
    (first : Suffix a xs b) (last : Suffix b ys c) : Suffix a (xs ++ ys) c := by
  induction last with
  | here => simpa only [List.append_nil] using first
  | next _ ih => simpa only [List.append_assoc] using Suffix.next ih

private theorem monetaryFounding {tip : Path} (accepted : CutAncestry Concrete tip) :
    ∃ genesis, Certified Concrete ⟨genesis, []⟩ ∧ Suffix ⟨genesis, []⟩ tip.records.reverse tip := by
  induction accepted with
  | genesis initialized => exact ⟨_, .genesis initialized, .here⟩
  | step _ _ ih =>
    obtain ⟨genesis, initial, spine⟩ := ih
    exact ⟨genesis, initial, by simpa only [List.reverse_cons] using Suffix.next spine⟩

/-- The selected secure cut lies on the registered incumbent. Its founding
certificate is for the same genesis as every checked contender. -/
theorem Registry.monetaryGenesis {sdk root i base primitives notes witnesses edges}
    (registry : Registry sdk root i) (cut : CertifiedCut Concrete primitives base notes witnesses)
    (incumbent : Suffix base edges i.book.current.active) : Certified Concrete ⟨root, []⟩ := by
  obtain ⟨genesis, certified, founding⟩ := monetaryFounding cut.accepted
  have all := joinSuffix founding incumbent
  have records := LocalHistory.records_of_suffix all
  have rooted := registry.active.source.records
  simp only [records, List.append_nil, List.reverse_reverse] at rooted
  have eq := (all.restore_all i.generation).symm.trans (rooted.restore_all i.generation)
  exact (Except.ok.inj eq) ▸ certified

/-- Read the actual ordered proof observations; no authorization of a
contender or incumbent is assumed as part of monetary security. -/
theorem CheckedPath.monetaryProofs {sdk p root path} (checked : CheckedPath sdk p root path)
    (genesis : Certified Concrete ⟨root, []⟩) :
    RetainedProofs Concrete LocalDecision.check .fullLocal p.localSapling path :=
  checked.source.records.localProofs (.common genesis) (fun e mem =>
    (checked.observed e (List.mem_reverse.mp mem)).1)

/-- Certify a registered cut from its founding state and ordered
observations, without supplying an independent accepted prefix. The
configured Sapling root and the private cut openings remain explicit. -/
theorem CheckedPath.monetaryCut {sdk p root path primitives notes witnesses}
    (checked : CheckedPath sdk p root path) (genesis : Certified Concrete ⟨root, []⟩)
    (saplingRoot : SaplingTreeValidation.InitialRootAgreement (Concrete).pedersen path.state.profile)
    (boundary : CutBoundary primitives path notes witnesses) : CertifiedCut Concrete primitives path notes witnesses :=
  CertifiedCut.ofRetained (checked.monetaryProofs genesis) saplingRoot Zcash.Primitives.Sinsemilla.initialRoot boundary

/-- Rewinding stays within the private inventory history exactly when the
selected ancestor is at or after its cut. -/
theorem monetaryWithinCut_iff {book : Selection.Book} {winner : Selection.Tip} {base edges}
    (incumbent : Suffix base edges book.current.active) :
    book.current.active.records.length - (Selection.ticket book winner).ancestor ≤ edges.length ↔
      base.records.length ≤ Selection.cut book.current.active winner.path := by
  have len := congrArg List.length (LocalHistory.records_of_suffix incumbent)
  simp only [List.length_append, List.length_reverse] at len
  change book.current.active.records.length - Selection.cut book.current.active winner.path ≤ edges.length ↔ _
  omega

/-- The configured retention floor is sufficient when it already protects
the private inventory cut; a particular nomination may reach a later ancestor. -/
theorem NominatedAt.monetaryAncestor {h i ticket winner} {base : Path}
    (nomination : NominatedAt h i ticket winner)
    (floor : base.records.length ≤ i.book.limits.retainedFrom) :
    base.records.length ≤ Selection.cut i.book.current.active winner.path := by
  have selected : winner ∈ Selection.eligible i.book :=
    (Selection.choose_best (Selection.nomination nomination.chosen).1).1
  exact floor.trans (Selection.eligible_iff.mp selected).2.2.1

/-- Starting with the first secure Action successor, independently of
whether the deployment schedules NU6.3 separately from configured NU7. -/
def MonetaryEraFrom (c : Consensus) (height : Nat) : Prop :=
  activeAt c.activations.nu6_3 height = true ∨ activeAt c.activations.nu7 height = true

private theorem activeLater {atHeight : Option Nat} {before after : Nat}
    (active : activeAt atHeight before = true) (order : before ≤ after) : activeAt atHeight after = true := by
  cases atHeight with
  | none => contradiction
  | some k =>
    have within : k ≤ before := of_decide_eq_true active
    exact decide_eq_true (within.trans order)

private theorem secureAdmission {c : Consensus} {height : Nat} {era : Era}
    (active : MonetaryEraFrom c (height + 1))
    (selected : sourceEraAt c (height + 1) = some era)
    (supported : SourceSupportedNext c height era) : era = .nu6_3 ∨ era = .nu7 := by
  rw [← eraAt_matches_source] at selected
  unfold eraAt at selected
  split at selected
  · contradiction
  split at selected
  · contradiction
  split at selected
  · split at selected
    · exact (supported.1 (Option.some.inj selected.symm)).elim
    · split at selected
      · exact .inr (Option.some.inj selected.symm)
      · contradiction
  · rename_i noNu7
    have nu63 := active.resolve_right noNu7
    exact .inl (Option.some.inj (by simpa only [nu63, ite_true] using selected.symm))

/-- The secure interval begins no earlier than the selected secure Action
activation. Later fresh edges inherit the profile from the actual suffix
and its admission; they need no separately asserted era tags. -/
theorem InstalledAt.monetaryEra {i j winner result base primitives notes witnesses
    subsequent priorEdges priorInventory chosen}
    (installed : InstalledAt i j winner result) (book : chosen.book = j.book)
    (cut : CertifiedCut Concrete primitives base notes witnesses)
    (incumbent : ExtractedSuffix Concrete primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) i.book.current.active priorEdges priorInventory)
    (ancestor : base.records.length ≤ Selection.cut i.book.current.active winner.path)
    (secure : MonetaryEraFrom base.state.profile.consensus (base.state.height + 1)) :
    ∀ e, ReplayScope i.book (Selection.ticket i.book winner) chosen e → ActionEra e.result.prepared := by
  obtain ⟨common, fresh, rewind, suffix, _, seen⟩ := installed.fresh
  have within := (monetaryWithinCut_iff (winner := winner) incumbent.history.suffix).2 ancestor
  have handlesCount : (Selection.handles i.book winner).length ≤ priorEdges.length := by
    change ((i.book.current.active.records.take
      (i.book.current.active.records.length - Selection.cut i.book.current.active winner.path)).map _).length ≤ _
    change i.book.current.active.records.length - Selection.cut i.book.current.active winner.path ≤ _ at within
    simpa only [List.length_map, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] using within
  obtain ⟨_, _, _, kept, _, _, _, _⟩ := incumbent.restrict handlesCount rewind
  have prefixPolicy {tip edges inventory} (h : History base (Inventory.initial notes) tip edges inventory) :
      base.state.height ≤ tip.state.height := by
    induction h with
    | here => exact Nat.le_refl _
    | @next parent _ _ issued input result _ _ step ih =>
      have nextHeight := step.installation.profile_height.2
      change result.after.height = parent.state.height + 1 at nextHeight
      change base.state.height ≤ result.after.height
      omega
  have follow {tip edges} (journal : Suffix common edges tip)
      (checked : ∀ e ∈ edges, Evidence j.provider e) :
      StateInvariant tip.state ∧ tip.state.profile = base.state.profile ∧ base.state.height ≤ tip.state.height ∧
      ∀ e ∈ edges, ActionEra e.result.prepared := by
    induction journal with
    | here => exact ⟨kept.history.stateInvariant cut.stateInvariant, kept.history.profile,
        prefixPolicy kept.history, by simp⟩
    | @next earlier parent issued input result _ ih =>
      let e : Edge := ⟨issued, input, parent.state, result⟩
      obtain ⟨inv, profile, height, eras⟩ := ih (fun edge mem => checked edge (List.mem_append_left _ mem))
      have installed := (checked e (by simp [e])).installation inv
      obtain ⟨nextProfile, nextHeight⟩ := installed.profile_height
      have active : MonetaryEraFrom e.before.profile.consensus (e.before.height + 1) := by
        change MonetaryEraFrom parent.state.profile.consensus (parent.state.height + 1)
        rw [profile]
        exact secure.imp (activeLater · (Nat.succ_le_succ height)) (activeLater · (Nat.succ_le_succ height))
      refine ⟨installed.invariant, nextProfile.trans profile, ?_, ?_⟩
      · change result.after.height = parent.state.height + 1 at nextHeight
        change base.state.height ≤ result.after.height
        omega
      · intro edge mem
        rcases List.mem_append.mp mem with old | new
        · exact eras edge old
        · cases List.mem_singleton.mp new
          exact secureAdmission active installed.admission.eraSelected installed.admission.supportedNext
  intro e member
  exact (follow suffix seen).2.2.2 e
    (member.on_suffix rfl rewind (book.symm ▸ suffix))

end Zcash.Validator.Historical.Proofs
