module

public import Zcash.Chain.Historical.BranchExec
public import Zcash.Validation.Historical.NoteTreeCompleteness
public import Zcash.Validation.Historical.SaplingTreeCompleteness

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical.Branch (Interpreters)
open Zcash.Validation.Historical
open Zcash.Pools.Orchard.NoteTree (Plan)

private theorem decodeLeaves {α β κ : Type} (value : α → κ) (encode : β → κ)
    (decode : α → Except ε β) (round : ∀ a b, encode b = value a → decode a = .ok b)
    {xs : List α} {ys : List β} (same : ys.map encode = xs.map value) :
    xs.mapM decode = .ok ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => simp at same
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      obtain ⟨first, rest⟩ := List.cons.inj same
      simp [List.mapM_cons, round _ _ first, ih rest, bind, Except.bind, pure, Except.pure]

private theorem notePool {pool prep proj input}
    (active : NoteTreeValidation.Pool.active pool prep = true)
    (source : NoteTreeValidation.InputSource pool prep proj input) :
    NoteTreeValidation.preparePool pool prep proj = .ok (some input) := by
  open NoteTreeValidation Zcash.Pools.Orchard.NoteTree Zcash.Pools.Orchard.Statement in
  obtain ⟨owner, parent, activation, format, count, commitments, needed, capacity⟩ := source
  let p := Pool.parent pool prep.before
  change input.parent = p.current at parent
  have notActivation : ¬(p.active = false ∧ p.current ≠ emptyOrchardState.current) :=
    fun ⟨off, notEmpty⟩ => notEmpty (parent ▸ activation off)
  rw [parent] at format count commitments
  have parentOK : checkParent pool p = .ok input.frontier := by
    simp [checkParent, notActivation, Codec.decode_iff.mpr format, count, bind, Except.bind, Except.mapError, pure, Except.pure]
  let occurrences := NoteTreeOccurrences.fromOriginal pool p.current.leafCount proj
  have words : input.leaves.map encodeBase = occurrences.map NoteTreeOccurrences.Occurrence.value := by
    simpa only [occurrences, NoteTreeOccurrences.fromOriginal_ordered] using commitments
  have leaves := decodeLeaves NoteTreeOccurrences.Occurrence.value encodeBase decodeLeaf
    (fun a b same => by simp [decodeLeaf, ← same, decodeBase_encodeBase]) words
  have length : occurrences.length = input.leaves.length := by simpa using congrArg List.length words.symm
  have bounded : ¬ Pool.commitments pool prep + input.frontier.count >
      Zcash.Pools.Orchard.NoteTree.capacity depth := by omega
  obtain ⟨ip, pt, fr, ls⟩ := input
  dsimp only at *
  simp [preparePool, active, show Pool.parent pool prep.before = p from rfl, parentOK,
    ← show occurrences = NoteTreeOccurrences.fromOriginal pool p.current.leafCount proj from rfl,
    length.trans needed, bounded, leaves, parent, owner, bind, Except.bind, pure, Except.pure]

private theorem saplingInput {prep proj input}
    (source : SaplingTreeValidation.InputSource prep proj input)
    (budget : prep.saplingCommitments ≤ SaplingTreeStaged.maxCommitments) :
    SaplingTreeValidation.prepare prep proj = .ok input := by
  open SaplingTreeValidation Zcash.Pools.Sapling.NoteTree Zcash.Pools.Sapling.Statement in
  obtain ⟨parent, initial, activation, inactive, format, count, commitments, needed, capacity⟩ := source
  let p := prep.before.sapling
  change input.parent = p.current at parent
  rw [parent] at format count commitments
  have notActivation : ¬(p.active = false ∧ p.current ≠ initialTree prep.before.profile) :=
    fun ⟨off, notEmpty⟩ => notEmpty (parent ▸ activation off)
  have parentOK : checkParent prep.before.profile p = .ok input.frontier := by
    simp [checkParent, notActivation, Codec.decode_iff.mpr format, count,
      bind, Except.bind, Except.mapError, pure, Except.pure]
  let occurrences := SaplingTreeOccurrences.fromOriginal p.current.leafCount proj
  have words : input.leaves.map encodeBase = occurrences.map SaplingTreeOccurrences.Occurrence.value := by
    simpa only [occurrences, SaplingTreeOccurrences.fromOriginal_ordered] using commitments
  have leaves := decodeLeaves SaplingTreeOccurrences.Occurrence.value encodeBase decodeLeaf
    (fun a b same => by simp [decodeLeaf, ← same, decodeBase_encodeBase]) words
  have length : occurrences.length = input.leaves.length := by simpa using congrArg List.length words.symm
  have bounded : ¬ prep.saplingCommitments + input.frontier.count >
      Zcash.Pools.Orchard.NoteTree.capacity depth := by omega
  have beforeActive : (!prep.effective.sapling.active && p.active) = false := by
    cases active : prep.effective.sapling.active with
    | false => simpa using (inactive active).1
    | true => rfl
  have newLeaves : (!prep.effective.sapling.active && !input.leaves.isEmpty) = false := by
    cases active : prep.effective.sapling.active <;> simp [active, (fun off => (inactive off).2)]
  obtain ⟨pt, fr, ls, ir⟩ := input
  dsimp only at parent initial newLeaves leaves parentOK bounded needed length
  simp [prepare, Nat.not_lt_of_ge budget, show prep.before.sapling = p from rfl, beforeActive, parentOK,
    ← show occurrences = SaplingTreeOccurrences.fromOriginal p.current.leafCount proj from rfl,
    length.trans needed, bounded, leaves, newLeaves, parent, ← initial, bind, Except.bind, pure, Except.pure]

/-- Canonical source fields and the represented previous/next tree, separately
for each active Orchard-format pool. No checked plan or computed tree is supplied. -/
structure NoteSource (m : Interpreters) (prep : Prepared) (proj : MixedBlockProjection.Projection)
    (completion : Completion) : Prop where
  initial : NoteTreeValidation.InitialRootAgreement m.sinsemilla
  orchard : NoteTreeValidation.Pool.active .orchard prep = true → ∃ input old,
    NoteTreeValidation.InputSource .orchard prep proj input ∧
    NoteTreeValidation.TreeRepresents m.sinsemilla old input.parent ∧
    ∀ built, NoteTreeValidation.TreeRepresents m.sinsemilla (old ++ input.leaves) built → completion.orchard = built
  ironwood : NoteTreeValidation.Pool.active .ironwood prep = true → ∃ input old,
    NoteTreeValidation.InputSource .ironwood prep proj input ∧
    NoteTreeValidation.TreeRepresents m.sinsemilla old input.parent ∧
    ∀ built, NoteTreeValidation.TreeRepresents m.sinsemilla (old ++ input.leaves) built → completion.ironwood = built

/-- Sapling always preflights its retained serialization, even before activation
or on an empty append. The source provider is compared byte-for-byte. -/
structure SaplingSource (m : Interpreters) (prep : Prepared) (proj : MixedBlockProjection.Projection)
    (completion : Completion) : Prop where
  initial : SaplingTreeValidation.InitialRootAgreement m.pedersen prep.before.profile
  input : ∃ input old,
    SaplingTreeValidation.InputSource prep proj input ∧
    SaplingTreeValidation.TreeRepresents m.pedersen old input.parent ∧
    ∀ built, SaplingTreeValidation.TreeRepresents m.pedersen (old ++ input.leaves) built → completion.sapling = built

theorem NoteSource.complete {m prep proj completion} (source : NoteSource m prep proj completion)
    (blockSize : proj.block.rawSize ≤ Zcash.Types.maxBlockBytes)
    (actionBytes : 820 * (prep.orchardCommitments + prep.ironwoodCommitments) ≤ proj.block.rawSize) :
    ∃ inputs, NoteTreeValidation.prepare prep proj = .ok inputs ∧
      Plan.eval (Zcash.Pools.Orchard.NoteTree.combine m.sinsemilla)
        (NoteTreeValidation.plan inputs completion) = .ok completion := by
  open NoteTreeValidation in
  have each (pool) (native) (evidence : Pool.active pool prep = true → ∃ input old,
      InputSource pool prep proj input ∧ TreeRepresents m.sinsemilla old input.parent ∧
      ∀ built, TreeRepresents m.sinsemilla (old ++ input.leaves) built → native = built) :
      ∃ choice, preparePool pool prep proj = .ok choice ∧
        (∀ i, choice = some i → InputSource pool prep proj i) ∧
        ∀ i, choice = some i → ∃ old, TreeRepresents m.sinsemilla old i.parent ∧
          ∀ built, TreeRepresents m.sinsemilla (old ++ i.leaves) built → native = built := by
    cases picked : Pool.active pool prep with
    | false =>
      refine ⟨none, by simp [preparePool, picked, pure, Except.pure], ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
    | true =>
      obtain ⟨i, old, input, parent, compare⟩ := evidence picked
      refine ⟨some i, notePool picked input, ?_, ?_⟩
      · intro j same; cases same; exact input
      · intro j same; cases same; exact ⟨old, parent, compare⟩
  obtain ⟨o, oOk, oSource, oCompare⟩ := each .orchard completion.orchard source.orchard
  obtain ⟨i, iOk, iSource, iCompare⟩ := each .ironwood completion.ironwood source.ironwood
  have budget : prep.orchardCommitments + prep.ironwoodCommitments ≤ NoteTreeStaged.maxCommitments := by
    have extent := actionBytes.trans blockSize
    change 820 * (prep.orchardCommitments + prep.ironwoodCommitments) ≤ 2000000 at extent
    change prep.orchardCommitments + prep.ironwoodCommitments ≤ 2000000 / 820
    omega
  refine ⟨⟨o, i⟩, by simp [NoteTreeValidation.prepare, Nat.not_lt_of_ge budget, oOk, iOk,
    bind, Except.bind, pure, Except.pure], ?_⟩
  exact NoteTreeValidation.plan_construct m.sinsemilla ⟨o, i⟩ completion source.initial
    (fun j h => ⟨(oSource j h).format, (oSource j h).capacity⟩)
    (fun j h => ⟨(iSource j h).format, (iSource j h).capacity⟩) oCompare iCompare

theorem SaplingSource.complete {m prep proj completion} (source : SaplingSource m prep proj completion)
    (blockSize : proj.block.rawSize ≤ Zcash.Types.maxBlockBytes)
    (outputBytes : 756 * prep.saplingCommitments ≤ proj.block.rawSize) :
    ∃ input, SaplingTreeValidation.prepare prep proj = .ok input ∧
      Plan.eval (Zcash.Pools.Sapling.NoteTree.combine m.pedersen)
        (SaplingTreeValidation.plan prep proj) = .ok completion.sapling := by
  obtain ⟨input, old, fields, parent, compare⟩ := source.input
  have budget : prep.saplingCommitments ≤ SaplingTreeStaged.maxCommitments := by
    have extent := outputBytes.trans blockSize
    change 756 * prep.saplingCommitments ≤ 2000000 at extent
    change prep.saplingCommitments ≤ 2000000 / 756
    omega
  have prepared := saplingInput fields budget
  obtain ⟨built, evaluated, represented⟩ := SaplingTreeValidation.plan_exists m.pedersen prep proj input old
    prepared parent source.initial
  exact ⟨input, prepared, (compare built represented).symm ▸ evaluated⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
