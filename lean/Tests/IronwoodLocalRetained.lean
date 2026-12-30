import Zcash.Chain.Historical.Ironwood.LocalAcceptance

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Ironwood Zcash.Validation.Historical.UtxoProvenance
open Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical.ActionAuthorization (Pool)

private theorem emptySuffix {base fresh tip} (path : Suffix base fresh tip) (empty : fresh.length = 0) : tip = base := by
  cases path with
  | here => rfl
  | next => simp at empty

private theorem twoSteps {base fresh tip} (path : Suffix base fresh tip) (two : fresh.length = 2) :
    ∃ middle first second, Suffix base [first] middle ∧ Suffix middle [second] tip ∧ fresh = [first, second] := by
  cases path with
  | here => simp at two
  | @next earlier middle issued input result path =>
    have one : earlier.length = 1 := by simpa using two
    cases path with
    | here => simp at one
    | @next preceding parent firstIssued firstInput firstResult pre =>
      have same := emptySuffix pre (by simpa using one)
      have empty : preceding = [] := by simpa using one
      subst preceding
      subst parent
      exact ⟨_, _, _, .next .here, .next .here, rfl⟩

/-- The selected replacement is actually revalidated and published. The
first local completion is then the owning parent of the second, and both
carry their Script, recovery, JoinSplit, and fixed-tree checks. -/
example {p keys backend script localSprout s} {ticketKey : Ticket}
    (exchanges : LocalProofExchanges p backend)
    (active : RetainedProofs p LocalDecision.check .localOnly (some keys) s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check .localOnly (some keys) tip.path)
    (two : ticketKey.selected.length - ticketKey.ancestor = 2)
    (done : (publish (validateWithLocalIronwoodM (some keys) backend script localSprout) s ticketKey).status = .published)
    (modern : NoteTreeValidation.InitialRootAgreement p.sinsemilla) :
    let next := (publish (validateWithLocalIronwoodM (some keys) backend script localSprout) s ticketKey).book.current.active
    ∃ tip base middle first second, Greatest s.tips s.limits s.current.active tip ∧
      Suffix base [first] middle ∧ Suffix middle [second] next ∧
      RetainedProofs p LocalDecision.check .localOnly (some keys) middle ∧
      (∀ pool, CheckedTree p.sinsemilla pool (occurrences middle) middle.state) ∧
      (∀ pool, ShieldedHistory.Inventory pool (occurrences next) next.state) ∧
      (SaplingTreeValidation.InitialRootAgreement p.pedersen next.state.profile →
        SaplingTreeAt p.pedersen (occurrences next) next.state) ∧
      MixedBlockValidation.InstalledChecks p.blake p.sinsemilla p.pedersen first.result ∧
      MixedBlockValidation.InstalledChecks p.blake p.sinsemilla p.pedersen second.result := by
  obtain ⟨next, tip, base, fresh, owned, best, _, cut, suffix, originals, checked⟩ :=
    publishLocalIronwood exchanges active contenders done
  have length := congrArg List.length originals
  simp only [List.length_map] at length
  rw [owned] at two
  have selectedLength : (replacement s tip).length = 2 := by
    simpa only [replacement, ticket, Zcash.Chain.Historical.Selection.originals,
      List.length_map, List.length_drop] using two
  rw [selectedLength] at length
  obtain ⟨middle, first, second, earlier, later, items⟩ := twoSteps suffix length
  have firstDone := checked first (by simp [items])
  have secondDone := checked second (by simp [items])
  have parent := earlier.localProofs (active.rewind cut) (fun edge mem => by
    simp only [List.mem_singleton] at mem
    exact mem.symm ▸ firstDone)
  exact ⟨tip, base, middle, first, second, best, earlier, later, parent,
    fun pool => (parent.modernTrees modern pool).1, fun pool => (next.modernTrees modern pool).2,
    next.saplingTree, firstDone.checks, secondDone.checks⟩

/-- A common certified prefix followed by two local edges needs no native
certificate for the first local creator or for the second edge's parent.
The creator's original proof and the spender's old leaf keep their own
occurrences and the spender's actual installed nullifier. -/
example {h : Interpreters} {keys} {base : Path} {issued input first} {nextIssued nextInput next}
    {algorithms : ActionAuthorization.Algorithms} {p : Primitives} {site : LocalSite next}
    {f : Family (Zcash.Validation.Historical.Ironwood.input site.source site.plan)} {ws tx bundle index action}
    (common : Certified h base)
    (create : LocalProofObserved h LocalDecision.check .localOnly (some keys) ⟨issued, input, base.state, first⟩)
    (spend : LocalProofObserved h LocalDecision.check .localOnly (some keys) ⟨nextIssued, nextInput, first.after, next⟩)
    (creatorSite : Lifecycle.Site ⟨issued, input, base.state, first⟩ site.source.pool)
    (revision : site.source.pool.revision first.prepared.era = some .postNu63)
    (opened : LocalOpened first.after nextInput.raw nextInput.receivedAt site algorithms f p ws tx bundle)
    (atAction : bundle.actions[index]? = some action)
    (firstAnchor : ShieldedHistory.registration site.source.pool first.after.profile.consensus
      (occurrence ⟨issued, input, base.state, first⟩) = some bundle.anchor)
    (initial : NoteTreeValidation.InitialRootAgreement h.sinsemilla)
    (compress : Lifecycle.CompressionAgreement h.sinsemilla p) :
    let parent : Path := ⟨first.after, ⟨issued, input, base.state, first⟩ :: base.records⟩
    let tip : Path := ⟨next.after, ⟨nextIssued, nextInput, first.after, next⟩ :: parent.records⟩
    (ShieldedHistory.poolState site.source.pool tip.state).nullifiers[action.nullifier]? = some action.nullifier ∧
    CheckedTree h.sinsemilla site.source.pool (occurrences tip) tip.state ∧
    (∃ (out : Finished LocalDecision.check), out.result = first ∧
      out.Completed .localOnly (some keys) h.sha h.blake h.sinsemilla h.pedersen base.state
        ⟨input.raw, 0, input.raw.size⟩ input.receivedAt ∧
      ∃ inventory, out.action = some inventory ∧ ∃ proofSite ∈ inventory.val,
        proofSite.source.pool = site.source.pool ∧ proofSite.source.job.txIndex = creatorSite.txIndex ∧
        (Zcash.Validation.Historical.Ironwood.input proofSite.source proofSite.plan).Accepted postNu63) ∧
    Lifecycle.RetainedCut h LocalDecision.check .localOnly (some keys) parent site.source.pool bundle.anchor
      parent.records.length ∧
      ∃ use w, LocalActionAt site p algorithms nextInput.raw ws index bundle action use w ∧
        (w.oldValue ≠ 0 →
          (∃ creator, Lifecycle.RetainedEarlier h LocalDecision.check .localOnly (some keys) parent
            site.source.pool parent.records.length w creator) ∨
          Lifecycle.OriginFailure h p parent site.source.pool parent.records.length w) := by
  intro parent tip
  have prior : RetainedProofs h LocalDecision.check .localOnly (some keys) base := .common common
  have parentHistory : RetainedProofs h LocalDecision.check .localOnly (some keys) parent := .step prior create
  let creator : Lifecycle.Creator site.source.pool := ⟨base.records.length, _, creatorSite⟩
  obtain ⟨out, same, completion, inventory, found, proofSite, mem, pool, ord, _, verified⟩ :=
    localCreatorProof (creator := creator) prior rfl create revision
  obtain ⟨_, _, _, inserted⟩ := (opened.lifecycle (parentHistory.modernTrees initial site.source.pool).2 atAction).2.2.1
  have policy : Lifecycle.AnchorPolicy parent site.source.pool bundle.anchor parent.records.length := by
    refine .inr ⟨base.records.length, occurrence ⟨issued, input, base.state, first⟩, rfl, ?_, firstAnchor⟩
    rw [List.take_of_length_le (by simp [occurrences])]
    simp [occurrences, parent]
  have cut := Lifecycle.select_retained_cut parentHistory initial (Nat.le_refl _) policy
  have seen : LocalProofObserved h LocalDecision.check .localOnly (some keys)
      ⟨nextIssued, ⟨nextInput.raw, nextInput.receivedAt⟩, first.after, next⟩ := spend
  obtain ⟨tipHistory, origin⟩ := opened.retainedOriginAtCut atAction parentHistory seen cut compress
  exact ⟨inserted, (tipHistory.modernTrees initial site.source.pool).1,
    ⟨out, same, completion, inventory, found, proofSite, mem, pool, ord, verified⟩, cut, origin⟩

private theorem missingScriptNotCollected {projection prepared : _} {receipt : Receipt}
    (scriptJob : receipt.job.kind = .scripts) (pre suffix : List Receipt) (work : List ScriptExecution.Work) :
    ScriptExecution.collect projection prepared (pre ++ { receipt with scriptExecution := none } :: suffix) ≠ .ok work := by
  induction pre generalizing work with
  | nil =>
    have erased : ∃ e, ScriptExecution.inspect projection prepared { receipt with scriptExecution := none } = .error e := by
      cases selected : ScriptExecution.selected projection prepared receipt.job <;>
        simp [ScriptExecution.inspect, selected, scriptJob]
    obtain ⟨e, erased⟩ := erased
    simp only [List.nil_append, ScriptExecution.collect, erased]
    split <;> simp
  | cons head pre ih =>
    intro success
    simp only [List.cons_append, ScriptExecution.collect] at success
    split at success
    next => split at success <;> contradiction
    next =>
      simp only [bind, Except.bind] at success
      split at success
      next => contradiction
      next done collected => exact ih done collected

/-- Erase just one attached transcript from an actually observed mixed
local edge. The receipt job, returned state, and both proof inventories
can be unchanged: the altered record is not a selected local observation. -/
example {h keys edge} {receipt : Receipt} {pre suffix : List Receipt}
    (genuine : LocalProofObserved h LocalDecision.check .localOnly (some keys) edge)
    (scriptJob : receipt.job.kind = .scripts)
    (layout : edge.result.receipts = pre ++ receipt :: suffix) :
    let altered := { edge with result := { edge.result with receipts :=
      pre ++ { receipt with scriptExecution := none } :: suffix } }
    receipt.scriptExecution.isSome = true ∧
      ¬ LocalProofObserved h LocalDecision.check .localOnly (some keys) altered := by
  intro altered
  have rejected (hash : Blake2b256.Interpretation) : ScriptExecution.check hash edge.result.commitments.projection
      edge.result.prepared (pre ++ { receipt with scriptExecution := none } :: suffix) ≠ .ok () := by
    unfold ScriptExecution.check
    cases checked : ScriptExecution.collect edge.result.commitments.projection edge.result.prepared
        (pre ++ { receipt with scriptExecution := none } :: suffix) with
    | error e =>
      cases e <;> simp
      split <;> simp
    | ok work => exact False.elim (missingScriptNotCollected scriptJob pre suffix work checked)
  refine ⟨?_, fun invalid => rejected _ invalid.checks.scripts⟩
  cases transcript : receipt.scriptExecution with
  | some _ => rfl
  | none =>
    exfalso
    apply rejected h.blake
    have ok := genuine.checks.scripts
    have same : { receipt with scriptExecution := none } = receipt := by cases receipt; simp_all
    simpa only [same, layout] using ok
