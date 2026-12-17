module

public import Zcash.Validation.Historical.PoolStateEffectsSpec

@[expose] public section

namespace Zcash.Validation.Historical.PoolStateEffects

open Zcash.Primitives.Historical
open Zcash.Upgrades.Historical

private def modernAppend (job : Job) : Bool :=
  match job.kind with
  | .orchardAppend | .ironwoodAppend => true
  | _ => false

private def orchardJob (prepared : Prepared) : Job :=
  { semanticBaseJob prepared.before prepared.block .orchardAppend 0 0 []
      ByteArray.empty ByteArray.empty [] none with
    orchardFrontier := prepared.before.orchard.current.frontier }

private def ironwoodJob (prepared : Prepared) : Job :=
  { semanticBaseJob prepared.before prepared.block .ironwoodAppend 0 0 []
      ByteArray.empty ByteArray.empty [] none with
    ironwoodFrontier := prepared.before.ironwood.current.frontier }

private theorem filterOptional (p : Prop) [Decidable p] (job : Job) :
    (if p then [job] else []).filter modernAppend =
      if p ∧ modernAppend job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : modernAppend job <;> simp [chosen, kept]

private theorem filterOptionalElse (p : Prop) [Decidable p] (job : Job) :
    (if p then [] else [job]).filter modernAppend =
      if ¬p ∧ modernAppend job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : modernAppend job <;> simp [chosen, kept]

private theorem joinSplitProofs_not_append (state : State) (block : Block) (era : Era)
    (txIndex index : Nat) (splits : List Zcash.Pools.Sprout.JoinSplit) :
    (semanticJoinSplitProofJobs state block era txIndex index splits).filter modernAppend = [] := by
  induction splits generalizing index with
  | nil => rfl
  | cons _ rest ih =>
      cases era <;> simp only [semanticJoinSplitProofJobs, List.filter_cons, modernAppend,
        semanticBaseJob, Bool.false_eq_true, ite_false, ih]

private theorem joinSplits_not_append (state : State) (block : Block) (era : Era)
    (index : Nat) (tx : Transaction) :
    (semanticJoinSplitJobs state block era index tx).filter modernAppend = [] := by
  cases splits : tx.joinSplits <;>
    simp only [semanticJoinSplitJobs, splits, List.filter_nil, List.filter_cons,
      modernAppend, semanticBaseJob, Bool.false_eq_true, ite_false, joinSplitProofs_not_append]

private theorem transactionJobs_not_append (state : State) (block : Block) (era : Era)
    (context : List (List Output)) (index : Nat) (txs : List Transaction) :
    (semanticTransactionJobs state block era context index txs).filter modernAppend = [] := by
  induction txs generalizing context index with
  | nil => rfl
  | cons _ _ ih =>
      simp only [semanticTransactionJobs, List.filter_append, List.filter_cons, filterOptional,
        joinSplits_not_append, ih, modernAppend, semanticBaseJob, Bool.false_eq_true, and_false,
        ite_false, List.nil_append, List.append_nil]

private theorem canonicalAppendJobs {prepared : Prepared} (canonical : CanonicalPlan prepared) :
    prepared.jobs.filter modernAppend =
      (if prepared.era.hasOrchard then [orchardJob prepared] else []) ++
      (if prepared.era.hasIronwood then [ironwoodJob prepared] else []) := by
  rw [canonical]
  simp only [CanonicalNativePlan, List.filter_append, List.filter_cons, List.filter_nil,
    transactionJobs_not_append, filterOptional, filterOptionalElse, modernAppend, semanticBaseJob,
    Bool.false_eq_true, and_false, ite_false, List.nil_append, List.append_nil, orchardJob, ironwoodJob, and_true]

private theorem orchardOwner {prepared : Prepared} (canonical : CanonicalPlan prepared)
    {job : Job} (member : job ∈ prepared.jobs) (kind : job.kind = .orchardAppend) :
    job = orchardJob prepared := by
  have found : job ∈ prepared.jobs.filter modernAppend :=
    List.mem_filter.mpr ⟨member, by simp [modernAppend, kind]⟩
  rw [canonicalAppendJobs canonical] at found
  cases orchard : prepared.era.hasOrchard <;> cases ironwood : prepared.era.hasIronwood <;>
    simp [orchard, ironwood] at found
  all_goals
    first
    | exact found
    | rcases found with same | same
      · exact same
      · simp [same, ironwoodJob, semanticBaseJob] at kind
    | simp [found, ironwoodJob, semanticBaseJob] at kind

private theorem ironwoodOwner {prepared : Prepared} (canonical : CanonicalPlan prepared)
    {job : Job} (member : job ∈ prepared.jobs) (kind : job.kind = .ironwoodAppend) :
    job = ironwoodJob prepared := by
  have found : job ∈ prepared.jobs.filter modernAppend :=
    List.mem_filter.mpr ⟨member, by simp [modernAppend, kind]⟩
  rw [canonicalAppendJobs canonical] at found
  cases orchard : prepared.era.hasOrchard <;> cases ironwood : prepared.era.hasIronwood <;>
    simp [orchard, ironwood] at found
  all_goals
    first
    | exact found
    | rcases found with same | same
      · simp [same, orchardJob, semanticBaseJob] at kind
      · exact same
    | simp [found, orchardJob, semanticBaseJob] at kind

private theorem pairedJob {jobs : List Job} {receipts : List Receipt} {job : Job} {receipt : Receipt}
    (member : (job, receipt) ∈ jobs.zip receipts) : job ∈ jobs := by
  induction jobs generalizing receipts with
  | nil => simp at member
  | cons head jobs ih =>
      cases receipts with
      | nil => simp at member
      | cons reply receipts =>
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at member
          rcases member with ⟨rfl, _⟩ | rest
          · simp
          · exact List.mem_cons_of_mem _ (ih rest)

/-- Read the result that actually wrote the completion's Orchard field. The
first Orchard append job in the fold supplies both fields, not just a
same-width root somewhere among the receipts. -/
private theorem orchardResult {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    {sigops : Nat} {completion : Completion}
    (done : SourceReceiptCompletion prepared jobs receipts sigops completion)
    (present : ∃ job ∈ jobs, job.kind = .orchardAppend) :
    ∃ job receipt, (job, receipt) ∈ jobs.zip receipts ∧ job.kind = .orchardAppend ∧
      SourceReceiptShape prepared job receipt ∧ receipt.orchardRoot = some completion.orchard.root ∧
        receipt.orchardFrontier = some completion.orchard.frontier := by
  induction jobs generalizing receipts sigops completion with
  | nil => simp at present
  | cons job jobs ih =>
      cases receipts with
      | nil => simp [SourceReceiptCompletion] at done
      | cons receipt receipts =>
          obtain ⟨shape, tail, folded, chosen⟩ := done
          by_cases owns : job.kind = .orchardAppend
          · rw [owns] at chosen
            obtain ⟨_, _, root, frontier, rfl⟩ := chosen
            exact ⟨job, receipt, by simp, owns, shape, root, frontier⟩
          · have kept : completion.orchard = tail.orchard := by
              cases kind : job.kind <;> simp [kind] at owns <;> simp only [kind] at chosen
              all_goals first
                | subst completion; rfl
                | obtain ⟨_, _, rfl⟩ := chosen; rfl
                | obtain ⟨_, _, _, _, rfl⟩ := chosen; rfl
            obtain ⟨selected, member, kind⟩ := present
            have later : selected ∈ jobs := (List.mem_cons.mp member).resolve_left (by
              intro same; exact owns (same ▸ kind))
            obtain ⟨owner, result, paired, role, bound, root, frontier⟩ := ih folded ⟨selected, later, kind⟩
            exact ⟨owner, result, List.mem_cons_of_mem _ paired, role, bound,
              by simpa only [kept] using root, by simpa only [kept] using frontier⟩

/-- Ironwood's completion field reads a different job and a different pair of
receipt fields even when their bytes equal the Orchard values. -/
private theorem ironwoodResult {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    {sigops : Nat} {completion : Completion}
    (done : SourceReceiptCompletion prepared jobs receipts sigops completion)
    (present : ∃ job ∈ jobs, job.kind = .ironwoodAppend) :
    ∃ job receipt, (job, receipt) ∈ jobs.zip receipts ∧ job.kind = .ironwoodAppend ∧
      SourceReceiptShape prepared job receipt ∧ receipt.ironwoodRoot = some completion.ironwood.root ∧
        receipt.ironwoodFrontier = some completion.ironwood.frontier := by
  induction jobs generalizing receipts sigops completion with
  | nil => simp at present
  | cons job jobs ih =>
      cases receipts with
      | nil => simp [SourceReceiptCompletion] at done
      | cons receipt receipts =>
          obtain ⟨shape, tail, folded, chosen⟩ := done
          by_cases owns : job.kind = .ironwoodAppend
          · rw [owns] at chosen
            obtain ⟨_, _, root, frontier, rfl⟩ := chosen
            exact ⟨job, receipt, by simp, owns, shape, root, frontier⟩
          · have kept : completion.ironwood = tail.ironwood := by
              cases kind : job.kind <;> simp [kind] at owns <;> simp only [kind] at chosen
              all_goals first
                | subst completion; rfl
                | obtain ⟨_, _, rfl⟩ := chosen; rfl
                | obtain ⟨_, _, _, _, rfl⟩ := chosen; rfl
            obtain ⟨selected, member, kind⟩ := present
            have later : selected ∈ jobs := (List.mem_cons.mp member).resolve_left (by
              intro same; exact owns (same ▸ kind))
            obtain ⟨owner, result, paired, role, bound, root, frontier⟩ := ih folded ⟨selected, later, kind⟩
            exact ⟨owner, result, List.mem_cons_of_mem _ paired, role, bound,
              by simpa only [kept] using root, by simpa only [kept] using frontier⟩

theorem orchard_append_readback {prepared : Prepared} {receipts : List Receipt} {completion : Completion}
    (canonical : CanonicalPlan prepared) (active : prepared.era.hasOrchard = true)
    (done : SourceReceiptCompletion prepared prepared.jobs receipts 0 completion) :
    SourceOrchardAppendOwner prepared completion receipts := by
  have present : orchardJob prepared ∈ prepared.jobs := by
    have filtered : orchardJob prepared ∈ prepared.jobs.filter modernAppend := by
      rw [canonicalAppendJobs canonical]
      simp [active]
    exact (List.mem_filter.mp filtered).1
  obtain ⟨owner, receipt, pair, kind, shape, root, frontier⟩ := orchardResult done ⟨_, present, rfl⟩
  have exactJob := orchardOwner canonical (pairedJob pair) kind
  exact ⟨owner, receipt, pair, kind, by simp [exactJob, BoundNativeJob, orchardJob, semanticBaseJob],
    by simp [exactJob, orchardJob], shape, root, frontier⟩

theorem ironwood_append_readback {prepared : Prepared} {receipts : List Receipt} {completion : Completion}
    (canonical : CanonicalPlan prepared) (active : prepared.era.hasIronwood = true)
    (done : SourceReceiptCompletion prepared prepared.jobs receipts 0 completion) :
    SourceIronwoodAppendOwner prepared completion receipts := by
  have present : ironwoodJob prepared ∈ prepared.jobs := by
    have filtered : ironwoodJob prepared ∈ prepared.jobs.filter modernAppend := by
      rw [canonicalAppendJobs canonical]
      simp [active]
    exact (List.mem_filter.mp filtered).1
  obtain ⟨owner, receipt, pair, kind, shape, root, frontier⟩ := ironwoodResult done ⟨_, present, rfl⟩
  have exactJob := ironwoodOwner canonical (pairedJob pair) kind
  exact ⟨owner, receipt, pair, kind, by simp [exactJob, BoundNativeJob, ironwoodJob, semanticBaseJob],
    by simp [exactJob, ironwoodJob], shape, root, frontier⟩

end Zcash.Validation.Historical.PoolStateEffects
