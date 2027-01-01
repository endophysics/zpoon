module

public import Zcash.Chain.Historical.LocalState
public import Zcash.Validation.Historical.DifficultyAuthority
public import Zcash.Validation.Historical.LocalHeaderGenesisProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Network.Historical
open Zcash.Header.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical (Block)

/-- The chronological header records of one completed chain, apart from the
new candidate's time. A correctly sized caller-supplied array alone is not
a certificate that it was obtained this way. -/
structure RetainedDifficulty (profile : Profile) (state : State) (history : List HeaderRecord) : Prop where
  sameProfile : state.profile = profile
  deployment : validDeployment profile = true
  derived : ∀ time, (⟨state.height, state.headers.toList, time⟩ : DifficultyContext).DerivedFrom history

/-- The exact record whose fields the historical completion installs. -/
def difficultyRecord (block : Block) : HeaderRecord :=
  ⟨block.hash, block.time, block.nBits, (workFor block.nBits).getD 0⟩

theorem RetainedDifficulty.ofGenesis {profile block state} (origin : GenesisOrigin profile block state) :
    RetainedDifficulty profile state [difficultyRecord block] := by
  obtain ⟨same, height, _, _, _, _, valid, work, found, _, retained, _⟩ := origin
  exact ⟨same, valid, fun _ => ⟨by simp [height], by simp [retained, difficultyRecord, found, recent,
    historicalHeaderCapacity, postNu7AveragingWindow, medianTimeWindow]⟩⟩

/-- Raw local genesis supplies the deployment and original header for the
initial one-record difficulty cache. -/
theorem initializeGenesis_retainedDifficulty {profile raw state}
    (ok : LocalHeader.initializeGenesis profile raw = .ok state) :
    ∃ block, GenesisOrigin profile block state ∧ RetainedDifficulty profile state [difficultyRecord block] := by
  obtain ⟨block, genesis⟩ := LocalHeader.initializeGenesis_origin ok
  exact ⟨block, genesis, RetainedDifficulty.ofGenesis genesis⟩

/-- Completion preserves the deployment and extends the complete chronology
by the exact candidate (while keeping only the newest 113 records). -/
theorem RetainedDifficulty.extend {profile prepared completion after history}
    (prior : RetainedDifficulty profile prepared.before history)
    (effects : SourceCompletionEffects prepared completion after) :
    RetainedDifficulty profile after (history ++ [difficultyRecord prepared.block]) := by
  obtain ⟨profileEq, height, _, _, headers, _⟩ := effects
  have cache : after.headers = retainHeaders prepared.before.headers (difficultyRecord prepared.block) := by
    simpa only [retainHeaders, difficultyRecord, apply_ite] using headers
  refine ⟨profileEq.trans prior.sameProfile, prior.deployment, fun time => ?_⟩
  have derived := prior.derived time
  have size := derived.wellSized
  have bounded : prepared.before.headers.size ≤ historicalHeaderCapacity := by
    change prepared.before.headers.toList.length = _ at size
    rw [Array.length_toList] at size
    rw [size]
    exact Nat.min_le_right _ _
  refine ⟨by simp [height, derived.1], ?_⟩
  rw [cache]
  exact retainHeaders_extends_derived_history prepared.before.headers _ _ history rfl derived bounded

/-- The complete chronological source claim, with the bound established by the
validated deployment rather than supplied as a success or target premise. -/
theorem RetainedDifficulty.full {profile state history block}
    (prior : RetainedDifficulty profile state history) (check : CandidateDifficulty state block) :
    SourceDifficulty profile.consensus ⟨state.height, history, block.time⟩ (some block.nBits) := by
  let input := candidateDifficultyInput state block
  have fit := validDeployment_sourceAveragingWindow_fits_capacity state.profile (state.height + 1) check.deployment
  have source := (input.calculate_derivedFrom_iff state.profile.consensus history (some block.nBits)
    (prior.derived block.time) fit).mp check.calculated
  simpa only [input, DifficultyInput.sourceContext, prior.sameProfile] using source

/-- Apply the exact agreement/short-window theorems at the real prepared
original candidate. The same source proof is used by sequential and retained
local preparation, independent of which later jobs were locally computed. -/
theorem LocalStateObserved.difficulty {p state authorization edge}
    (observed : LocalStateObserved p state authorization edge) (prior : StateInvariant edge.before) :
    CandidateDifficulty edge.before edge.result.commitments.projection.block :=
  observed.original.difficulty prior

/-- For one actual locally installed edge, recover the full-history threshold
and carry the profile/cache into the resulting state. -/
theorem LocalStateObserved.difficultyStep {p state authorization edge profile history}
    (observed : LocalStateObserved p state authorization edge)
    (prior : RetainedDifficulty profile edge.before history) :
    SourceDifficulty profile.consensus
      ⟨edge.before.height, history, edge.result.commitments.projection.block.time⟩
      (some edge.result.commitments.projection.block.nBits) ∧
    RetainedDifficulty profile edge.after (history ++ [difficultyRecord edge.result.commitments.projection.block]) := by
  have resultSource := observed.original
  obtain ⟨_, _, _, _, done, _⟩ := observed
  have blockEq : edge.result.prepared.block = edge.result.commitments.projection.block := resultSource.binding.2.1
  have header := resultSource.admission.header
  obtain ⟨_, _, _, _, _, _, _, _, difficulty⟩ := header
  have valid : validDeployment edge.before.profile = true := prior.sameProfile ▸ prior.deployment
  have checked : CandidateDifficulty edge.before edge.result.commitments.projection.block :=
    ⟨valid, (prior.derived _).wellSized, (candidateDifficultyInput _ _).calculate_complete _ difficulty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := done.rules
  have beforeEq : edge.result.prepared.before = edge.before := resultSource.binding.1
  have next := RetainedDifficulty.extend (prepared := edge.result.prepared) (beforeEq ▸ prior) effects
  exact ⟨prior.full checked, by simpa only [blockEq, Edge.after] using next⟩

/-- On the replacement suffix returned by the real selection machinery, the
retained deployment and exactly the common-prefix header chronology flow
through all freshly observed local installations. -/
theorem Suffix.localDifficultyHistory {p state authorization base fresh tip profile history}
    (suffix : Suffix base fresh tip) (seen : ∀ edge ∈ fresh, LocalStateObserved p state authorization edge)
    (prior : RetainedDifficulty profile base.state history) :
    RetainedDifficulty profile tip.state
      (history ++ fresh.map fun edge => difficultyRecord edge.result.commitments.projection.block) := by
  induction suffix with
  | here => simpa using prior
  | @next _ _ _ _ _ _ ih =>
    have base := ih (fun edge mem => seen edge (List.mem_append_left _ mem))
    have step := seen _ (List.mem_append_right _ (List.mem_singleton_self _))
    simpa only [List.map_append, List.map_singleton, ← List.append_assoc, Edge.after] using
      (step.difficultyStep base).2

/-- The actual local path retains the witness at every rewind point. Using
only a terminal cache would lose information evicted before a replacement. -/
inductive LocalDifficultyPath (p : Interpreters) (mode : LocalState.Mode)
    (authorization : MixedBlockValidation.ReceiptMode) (profile : Profile) : Path → Prop where
  | genesis {block state} : GenesisOrigin profile block state →
      LocalDifficultyPath p mode authorization profile ⟨state, []⟩
  | step {parent issued source result} : LocalDifficultyPath p mode authorization profile parent →
      LocalStateObserved p mode authorization ⟨issued, source, parent.state, result⟩ →
      LocalDifficultyPath p mode authorization profile
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem LocalDifficultyPath.initialize {p mode authorization profile raw state}
    (ok : LocalHeader.initializeGenesis profile raw = .ok state) :
    LocalDifficultyPath p mode authorization profile ⟨state, []⟩ := by
  obtain ⟨_, genesis⟩ := LocalHeader.initializeGenesis_origin ok
  exact .genesis genesis

theorem LocalDifficultyPath.retained {p mode authorization profile path}
    (localPath : LocalDifficultyPath p mode authorization profile path) :
    ∃ history, RetainedDifficulty profile path.state history := by
  induction localPath with
  | genesis origin => exact ⟨_, RetainedDifficulty.ofGenesis origin⟩
  | step _ observed ih =>
    obtain ⟨_, prior⟩ := ih
    exact ⟨_, (observed.difficultyStep prior).2⟩

theorem LocalDifficultyPath.rewind {p mode authorization profile path generation handles cut}
    (localPath : LocalDifficultyPath p mode authorization profile path)
    (rewound : Branch.rewind generation path handles = .ok cut) :
    LocalDifficultyPath p mode authorization profile cut := by
  induction handles generalizing path with
  | nil => exact Except.ok.inj rewound ▸ localPath
  | cons handle rest ih =>
    cases localPath with
    | genesis origin => simp [Branch.rewind, undo] at rewound
    | @step parent issued source result earlier observed =>
      by_cases good : applicable generation result.after ⟨issued, source, parent.state, result⟩ handle = true
      · exact ih earlier (by simpa [Branch.rewind, undo, good, restore] using rewound)
      · simp [Branch.rewind, undo, good] at rewound

/-- Apply the exact rewind and append from an actual selection result. Its
common prefix and newly checked edges preserve one deployment, including when
replacement re-enters an activation or window boundary. -/
theorem LocalDifficultyPath.replace {p mode authorization profile path generation handles cut fresh tip}
    (localPath : LocalDifficultyPath p mode authorization profile path)
    (rewound : Branch.rewind generation path handles = .ok cut)
    (suffix : Suffix cut fresh tip)
    (seen : ∀ edge ∈ fresh, LocalStateObserved p mode authorization edge) :
    LocalDifficultyPath p mode authorization profile tip := by
  have base := localPath.rewind rewound
  induction suffix with
  | here => exact base
  | next _ ih =>
    exact .step (ih fun edge mem => seen edge (List.mem_append_left _ mem))
      (seen _ (List.mem_append_right _ (List.mem_singleton_self _)))

end Zcash.Chain.Historical.Branch
