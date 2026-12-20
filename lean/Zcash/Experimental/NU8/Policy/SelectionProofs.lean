module

public import Zcash.Experimental.NU8.Policy.SelectionExec
public import Zcash.Experimental.NU8.Zip219.RuleProofs
public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Network.Historical

theorem select_iff (d : Deployment) (source : Cursor) (h : Zcash.Header.Wire.View) (c : Context) :
    select d source h = .ok c ↔ Selected d source h c := by
  cases a : d.retained.profile.consensus.activations.nu8 <;>
    cases s : d.stop <;> cases r : d.retained.history <;>
    simp [select, Selected, a, s, r, Bool.or_eq_true, ← Zip219.validProfile_iff]
  all_goals repeat' (split at * <;> simp_all [Nat.not_lt, Nat.not_le, and_left_comm, and_comm])
  all_goals try (apply Iff.intro <;> intro k <;> exact k.symm)
  all_goals intros
  all_goals try simp_all
  all_goals omega

theorem selected_stable_refusal {d : Deployment} {source : Cursor}
    {h : Zcash.Header.Wire.View} {c : Context} (selected : Selected d source h c) :
    Zcash.Upgrades.Historical.selectAt d.retained.profile.consensus
      ⟨⟨d.retained.height⟩, d.retained.height + 1⟩ = .unsupportedNu8 := by
  obtain ⟨⟨valid, _⟩, active, _⟩ := selected
  have va : validActivations d.retained.profile.consensus.activations = true := by
    simp only [validDeployment, Bool.and_eq_true] at valid
    repeat' first | exact valid.2 | obtain ⟨valid, _⟩ := valid
  have ac : activeAt d.retained.profile.consensus.activations.nu8 (d.retained.height + 1) = true := by
    cases a : d.retained.profile.consensus.activations.nu8 with
    | none => simp [a] at active
    | some start => simpa [activeAt, a] using active
  exact Zcash.Upgrades.Historical.selectAt_nu8_unsupported _ _ va ac

/-- The actual component selector does not alter the stable refusal boundary. -/
theorem select_stable_refusal {d : Deployment} {source : Cursor}
    {h : Zcash.Header.Wire.View} {c : Context} (ok : select d source h = .ok c) :
    Zcash.Upgrades.Historical.selectAt d.retained.profile.consensus
      ⟨⟨d.retained.height⟩, d.retained.height + 1⟩ = .unsupportedNu8 :=
  selected_stable_refusal ((select_iff _ _ _ _).mp ok)

/-- Construct the component selection on the exact configured half-open interval.
A missing cutoff denotes the explicitly open configured schedule. -/
theorem select_interval (d : Deployment) (source : Cursor) (h : Zcash.Header.Wire.View)
    (start : Nat) (root : Zcash.Types.Hash32)
    (valid : Zip219.Deployment d.retained.profile)
    (scheduled : d.retained.profile.consensus.activations.nu8 = some start)
    (lower : start ≤ d.retained.height + 1)
    (ordered : match d.stop with | none => True | some stop => start < stop ∧ stop < UInt32.size)
    (upper : match d.stop with | none => True | some stop => d.retained.height + 1 < stop)
    (bounded : d.retained.height + 1 < UInt32.size)
    (sourceValid : source.Valid) (headerSource : h.cursor = source)
    (parent : h.parentHash = d.retained.tip) (history : d.retained.history = some root) :
    select d source h = .ok (selectedContext d source h root) := by
  apply (select_iff _ _ _ _).mpr
  cases s : d.stop <;>
    simp_all [Selected]

theorem select_before_activation (d : Deployment) (source : Cursor)
    (h : Zcash.Header.Wire.View) (start : Nat)
    (valid : Zip219.Deployment d.retained.profile)
    (scheduled : d.retained.profile.consensus.activations.nu8 = some start)
    (ordered : match d.stop with | none => True | some stop => start < stop ∧ stop < UInt32.size)
    (before : d.retained.height + 1 < start) :
    select d source h = .error .before := by
  have checked := (Zip219.validProfile_iff _).mpr valid
  cases s : d.stop <;> simp_all [select, Nat.not_le]

/-- The selected retained projection makes the real stable full-validation
entrypoint refuse before decoding or requesting any receipt. -/
theorem select_full_stable_refusal
    {state : Zcash.Validation.Historical.State} {d : Deployment} {source : Cursor}
    {h : Zcash.Header.Wire.View} {c : Context}
    (retained : d.retained = Retained.ofState state)
    (ok : select d source h = .ok c)
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Zcash.Primitives.Historical.Receipt) :
    Zcash.Validation.Historical.MixedBlockValidation.validateExact sha blake sinsemilla pedersen
      state source receivedAt receipts = .error (.prepare (.unsupported .nu8)) := by
  have selected := (select_iff _ _ _ _).mp ok
  have valid := selected.1.1
  have active := selected.2.1
  rw [retained] at valid active
  have va : validActivations state.profile.consensus.activations = true := by
    simp only [Retained.ofState, validDeployment, Bool.and_eq_true] at valid
    repeat' first | exact valid.2 | obtain ⟨valid, _⟩ := valid
  have ac : activeAt state.profile.consensus.activations.nu8 (state.height + 1) = true := by
    cases a : state.profile.consensus.activations.nu8 with
    | none => simp [Retained.ofState, a] at active
    | some start => simpa [Retained.ofState, activeAt, a] using active
  have boundary : Zcash.Validation.Historical.MixedBlockValidation.nu8Preflight state = true := by
    simp [Zcash.Validation.Historical.MixedBlockValidation.nu8Preflight,
      Zcash.Upgrades.Historical.nu8CutoffAt, ac, va]
  simp [Zcash.Validation.Historical.MixedBlockValidation.validateExact,
    Zcash.Validation.Historical.MixedBlockValidation.prepare_nu8 sha blake state source receivedAt boundary,
    bind, Except.bind]

/-- A historical candidate continues to use the unchanged historical selector;
this component provides no pre-activation replacement policy. -/
theorem historical_selector_preserved (d : Deployment) :
    Zcash.Upgrades.Historical.selectAt d.retained.profile.consensus
      ⟨⟨d.retained.height⟩, d.retained.height + 1⟩ =
    match Zcash.Upgrades.Historical.eraAt d.retained.profile.consensus (d.retained.height + 1) with
    | some .unsupportedNu7 => .unsupportedNu7
    | some era => .selected (Zcash.Upgrades.Historical.policy d.retained.profile.consensus
        (d.retained.height + 1) era)
    | none => if validActivations d.retained.profile.consensus.activations &&
        activeAt d.retained.profile.consensus.activations.nu8 (d.retained.height + 1)
      then .unsupportedNu8 else .invalidDeployment :=
  Zcash.Upgrades.Historical.selectAt_next _ _

/-- All consumers see the retained parent, original header time and root,
including on an epoch-reset candidate. -/
theorem selected_bindings {d : Deployment} {source : Cursor}
    {h : Zcash.Header.Wire.View} {c : Context} (selected : Selected d source h c) :
    c.deployment = d ∧ c.source = source ∧ c.time = h.time.toNat ∧
    c.height = d.retained.height + 1 ∧ c.profile = d.retained.profile ∧
    c.branch = Zcash.Network.NU8.branchId.toNat ∧
    c.block.cut.parent = d.retained.height ∧
    c.block.cut.parentId = d.retained.tip.toWireBytes ∧
    c.block.cut.activation = d.retained.profile.consensus.activations.nu8 ∧
    c.block.cut.revision = Fees.revision ∧ c.block.mode = .historyAuthorization ∧
    d.retained.history = some c.block.history := by
  obtain ⟨_, _, _, _, _, _, _, _, history⟩ := selected
  cases r : d.retained.history with
  | none => simp [r] at history
  | some root =>
    simp [r] at history
    subst c
    simp [selectedContext, Context.height, Context.profile, Context.branch]

/-- The selected cut satisfies the fee owner's field-binding relation. This
does not authenticate subsidy entitlements or an accepted chain. -/
theorem selected_fees_cut {d : Deployment} {source : Cursor}
    {h : Zcash.Header.Wire.View} {c : Context} (selected : Selected d source h c) :
    Fees.Selected c.profile c.block.cut := by
  obtain ⟨_, _, _, _, _, _, _, history⟩ := selected.2
  cases r : d.retained.history with
  | none => simp [r] at history
  | some root =>
    simp [r] at history
    subst c
    simp [Fees.Selected, selectedContext, Context.profile, Zcash.Types.Hash32.toWireBytes_size]

/-- A checked retained/history certificate can be passed directly to the
selector projection without manufacturing an accepted block or a root. -/
theorem certified_selector {hash blocks state r} (cert : CertifiedRetained hash blocks state r)
    (stop : Option Nat) (source : Cursor) (h : Zcash.Header.Wire.View) (c : Context) :
    select ⟨r, stop⟩ source h = .ok c ↔
      Selected ⟨Retained.ofState state, stop⟩ source h c := by
  rcases cert with ⟨rfl, _, _⟩
  exact select_iff _ _ _ _

/-- Selection obtains profile validity from an actual retained invariant while
history authenticity remains the separately supplied ancestry certificate. -/
theorem certified_retained_history {hash blocks state r}
    (cert : CertifiedRetained hash blocks state r) :
    Zcash.Validation.Historical.CheckedHistory.HistoryOf hash blocks state ∧
    r.history = state.history.map (·.root) := by
  obtain ⟨rfl, _, history⟩ := cert
  exact ⟨history, rfl⟩

theorem retained_certificate_profile {hash blocks state r}
    (cert : CertifiedRetained hash blocks state r) :
    r = Retained.ofState state ∧ validDeployment r.profile = true := by
  obtain ⟨rfl, invariant, _⟩ := cert
  exact ⟨rfl, invariant.profile⟩

/-- No transaction field participates in the selected rule tuple. -/
theorem selected_rules {d : Deployment} {source : Cursor}
    {h : Zcash.Header.Wire.View} {c : Context} (_selected : Selected d source h c) :
    c.formats = [5, 6, 7] ∧ c.bundlePairs = Zcash.Network.NU8.activeBundleIds ∧
    c.signatureVariants = Zcash.Network.NU8.activeSighashVariants ∧
    c.orchardCircuit = .postNu63 ∧ c.ironwoodActive = true ∧
    c.maxBlockBytes = 2_000_000 ∧ c.maxSigops = 20_000 := by
  repeat' constructor

end Zcash.Experimental.NU8.Policy
