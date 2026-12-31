import Zcash.Runtime.NU8MonetaryCharges

open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch
open Zcash.Runtime.NU8MonetaryPublication
open Zcash.Chain.Historical.Monetary (Inventory)

/-- An accepted public result is read at its exact returned state, with
measurements from its own source rows. Availability of openings is not
inferred from a successful provider reply. -/
example {m p base notes initialWitness subsequent past historicalEdges atActivation choice c keys inputs s t out recent live}
    {check : Retained.Checker IO}
    (cut : Zcash.Chain.Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes initialWitness)
    (history : Prefix m p base notes initialWitness subsequent past historicalEdges atActivation)
    (activation : AtActivation past)
    (ran : Retained.switchM check c keys inputs s = .ok out t)
    (prior : RetainedOpenings m p past atActivation choice
      (Zcash.Chain.Historical.Monetary.cutAuthority notes initialWitness subsequent)
      (historic := history.openingAt) c.active recent live)
    (rules : ∀ hit ∈ (LivePath.switch_trace ran).choose,
      ModernOpenRule m p past atActivation choice
        (Zcash.Chain.Historical.Monetary.cutAuthority notes initialWitness subsequent) hit.ready) :
    ∃ opened,
      assetValue out.published.active.state.view opened +
          (Zcash.Chain.Historical.Monetary.skippedValue historicalEdges + retainedSkipped out.published.active.records) =
        assetValue (embed base.state) (Inventory.initial notes) +
          scheduled (embed base.state) out.published.active.state.view +
          (Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus out.published.active.state.view.height -
            Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus base.state.height) := by
  obtain ⟨_,opened,⟨used⟩⟩ := (switched ran prior rules).1
  have accounting := used.accounting cut history activation
  exact ⟨opened,by simpa only [accounting.lossZero,Int.add_zero] using accounting.exactAssets⟩

/-- A selected branch and an eligible competitor get different statements,
each about its own typed entries and selected shielded opens. -/
example {m p v book key result s t} (boundary : Boundary m p)
    (rules : SelectionLaws boundary v (publicationInputs book))
    (current : SelectedSpine boundary book.current.session book.current.active)
    (competitors : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (ran : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    {other : Selection.Tip} (eligible : other ∈ Selection.eligible book) :
    (∃ winner : Selection.Tip, Selection.Matches result.book.current.active winner.path) ∧
      (∃ published : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay v book key result current published ∧
        ImageAccounting boundary result.book.current.active.image published.live) ∧
      (∃ inventory, ImageAccounting boundary other.path.image inventory) := by
  obtain ⟨⟨winner,_,_,agreement⟩,⟨published,trace⟩,retained⟩ :=
    selectedPublication rules current competitors ran success safe
  obtain ⟨competing⟩ := retained other eligible
  exact ⟨⟨winner,agreement⟩,⟨published,trace,published.accounting⟩,⟨competing.live,competing.accounting⟩⟩

section HistoricalSelection
open Zcash.Chain.Historical.Monetary (SaplingFamily SelectedFamily)
open Zcash.Validation.Historical.SaplingAuthorization (Witnesses)

private def changeSaplingTail {edge : Zcash.Chain.Historical.Branch.Edge} (row : SaplingFamily edge)
    (tail : Option Witnesses) : SaplingFamily edge where
  selected i := if i < edge.result.commitments.projection.block.transactions.length then row.selected i else tail
  valid := by
    intro i tx hit
    simpa only [ite_eq_left (List.getElem?_eq_some_iff.mp hit).1] using row.valid hit

private theorem changeSaplingTail_at {edge i tx} (hit : edge.result.commitments.projection.block.transactions[i]? = some tx)
    (row : SaplingFamily edge) (tail : Option Witnesses) :
    (changeSaplingTail row tail).selected i = row.selected i := by
  simp only [changeSaplingTail,ite_eq_left (List.getElem?_eq_some_iff.mp hit).1]

private def changeFamilyTail {p prim edge} (family : SelectedFamily p prim edge)
    (tail : Option Witnesses) : SelectedFamily p prim edge where
  SaplingSite := family.SaplingSite
  ActionSite := family.ActionSite
  authorized := {
    openings := ⟨changeSaplingTail family.authorized.openings.sapling tail,family.authorized.openings.actions⟩
    saplingSite := by
      intro i tx hit present
      obtain ⟨w,selected,verified⟩ := family.authorized.saplingSite hit present
      exact ⟨w,(changeSaplingTail_at hit _ tail).trans selected,verified⟩
    actionSite := family.authorized.actionSite }

-- Opposite arbitrary values at the first unallocated ordinal were enough
-- to defeat whole-lookup equality. They no longer affect selection.
example {m p edge} (b : Boundary m p) (family : SelectedFamily (Selection.primitives m) p edge) :
    let a := changeFamilyTail family none
    let c := changeFamilyTail family (some ⟨[],[]⟩)
    let endOrdinal := edge.result.commitments.projection.block.transactions.length
    (historicalRowChoices a endOrdinal).sapling ≠ (historicalRowChoices c endOrdinal).sapling ∧
      (b.Chosen a ↔ b.Chosen c) := by
  dsimp only
  constructor
  · simp [historicalRowChoices,changeFamilyTail,changeSaplingTail]
  · apply b.chosen_congr
    intro i tx hit
    simp only [historicalRowChoices,changeFamilyTail,changeSaplingTail_at hit]

private def changeUnused {m p} (b : Boundary m p) (e : Zcash.Chain.Historical.Branch.Edge)
    (replacement : HistoricalRowChoices) : Boundary m p :=
  {b with historicalChoice := fun original i =>
    if i = e.result.commitments.projection.block.transactions.length then replacement
    else b.historicalChoice original i}

example {m p issued source result} (b : Boundary m p)
    (pedersen : m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (interpreted : HistoricalOpenRule b (Boundary.Prefix.here b) ⟨issued,source,b.base.state,result⟩)
    (replacement : HistoricalRowChoices) :
    let edge : Zcash.Chain.Historical.Branch.Edge := ⟨issued,source,b.base.state,result⟩
    ∃ live, ∃ installed : (changeUnused b edge replacement).Prefix
      ⟨result.after,edge :: b.base.records⟩ [edge] live,
      installed.extracted.trace.map (·.edge) = [edge] := by
  dsimp only
  obtain ⟨live,installed,_,_,_⟩ := b.historicalNext (Boundary.Prefix.here b) pedersen interpreted
  let reuse := installed.rechooseUnused (changeUnused b ⟨issued,source,b.base.state,result⟩ replacement).historicalChoice
    (by
      intro e member i tx hit
      cases List.mem_singleton.mp member
      simp [changeUnused,Nat.ne_of_lt (List.getElem?_eq_some_iff.mp hit).1])
  exact ⟨live,reuse,reuse.extracted.trace_edges⟩

/-- A one-edge historical suffix reaches the actual activation predecessor.
Changing the choice at its end ordinal preserves the entire reached lookup
and the ability to publish. The first result supplies the incumbent for
another reorg; neither application asks for a replacement inventory. -/
example {m p v past live book first second s t u key₁ key₂} (b : Boundary m p)
    (edge : Zcash.Chain.Historical.Branch.Edge) (replacement : HistoricalRowChoices)
    (historical : b.Prefix past [edge] live) (activation : AtActivation past)
    (root : book.current.active = ⟨⟨past,[]⟩,[]⟩)
    (rules₁ : SelectionLaws (changeUnused b edge replacement) v (publicationInputs book))
    (rules₂ : SelectionLaws (changeUnused b edge replacement) v (publicationInputs first.book))
    (candidates₁ : ∀ tip ∈ Selection.eligible book,
      Nonempty (SelectedSpine (changeUnused b edge replacement) book.current.session tip.path))
    (candidates₂ : ∀ tip ∈ Selection.eligible first.book,
      Nonempty (SelectedSpine (changeUnused b edge replacement) first.book.current.session tip.path))
    (ran₁ : Selection.publishM v book key₁ s = .ok first t)
    (published₁ : first.status = .published)
    (crossed : first.book.current.active.image.recent ≠ [])
    (historicalTip : first.book.current.active.image.past = past)
    (safe₁ : ¬ TranscriptBad ((Selection.LiveBook.entries book first).map OwnedEntry.observation))
    (ran₂ : Selection.publishM v first.book key₂ t = .ok second u)
    (published₂ : second.status = .published)
    (safe₂ : ¬ TranscriptBad ((Selection.LiveBook.entries first.book second).map OwnedEntry.observation)) :
    AtActivation past ∧ first.book.current.active.image.recent ≠ [] ∧ first.book.current.active.image.past ≠ b.base ∧
    ∃ reused : (changeUnused b edge replacement).Prefix past [edge] live,
      reused.extracted.openingAt = historical.extracted.openingAt ∧
      ∃ (current : SelectedSpine (changeUnused b edge replacement) book.current.session book.current.active)
        (accepted : SelectedReadback (changeUnused b edge replacement) first.book.current.session first.book.current.active)
        (later : SelectedReadback (changeUnused b edge replacement) second.book.current.session second.book.current.active),
        PublicationReplay v book key₁ first current accepted ∧
        PublicationReplay v first.book key₂ second accepted.spine later := by
  let reused := historical.rechooseUnused (changeUnused b edge replacement).historicalChoice (by
    intro e member i tx hit
    cases List.mem_singleton.mp member
    have inRange := (List.getElem?_eq_some_iff.mp hit).1
    simp [changeUnused, Nat.ne_of_lt inRange])
  let current : SelectedSpine (changeUnused b edge replacement) book.current.session book.current.active :=
    root.symm ▸ .start (.historical reused)
  obtain ⟨_,⟨accepted,trace₁⟩,_⟩ := selectedPublication rules₁ current candidates₁ ran₁ published₁ safe₁
  obtain ⟨_,⟨later,trace₂⟩,_⟩ := selectedPublication rules₂ accepted.spine candidates₂ ran₂ published₂ safe₂
  have count {tip edges} (suffix : Zcash.Chain.Historical.Branch.Suffix b.base edges tip) :
      tip.records.length = b.base.records.length + edges.length := by
    induction suffix with
    | here => simp
    | next _ ih => simp [ih,Nat.add_assoc]
  have nonempty : first.book.current.active.image.past ≠ b.base := by
    rw [historicalTip]
    intro same
    have length := count historical.extracted.history.suffix
    rw [same] at length
    simp at length
  exact ⟨activation,crossed,nonempty,reused,rfl,current,accepted,later,trace₁,trace₂⟩

/-- Reissued owner generations and a different proof transcript do not
select another opening or another creator origin for an original row. -/
example {p} (choice : OpeningChoices p) (e : Acceptance.SaplingLifecycle.SuffixOccurrence) :
    let replay := { e with
      request := { e.request with input := { e.request.input with job := e.request.input.job + 1 } }
      shielded := [] }
    e.request.input.job ≠ replay.request.input.job ∧
    originalIdentity replay = originalIdentity e ∧
    choice.atOccurrence replay = choice.atOccurrence e ∧ choice.originAt replay = choice.originAt e := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change e.request.input.job ≠ e.request.input.job + 1
  omega

end HistoricalSelection

/-- Full-local authorization and strict audit expose the original installed
step without any probabilistic hypothesis. -/
example {p check m session handle q out} (owner : p.batch = some handle)
    {a : Zcash.Runtime.NU8BatchPublication.BatchReadback p session handle q out (some (check,.strict))}
    (ran : Zcash.Runtime.NU8BatchPublication.Reached a)
    (laws : Zcash.Runtime.NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    ReturnedSource (ActionLocal.meaning check p.localSapling m) out ∧ out.batch = [] :=
  strictActionSource owner ran laws prior

section Charged

open Zcash.Runtime.NU8BatchPublication

/-- A refused command keeps exactly the prior inventory, even though its
actual reached calls still debit the same owner's attempt budget. -/
example {d m root p past initial choice authority c xs u s t vs keys inputs out recent live}
    {historic : Zcash.Chain.Historical.Monetary.OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : Execution d m root (.acceptance c) xs u s vs) (log : IO.Ref (Array Lean.Json))
    (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t)
    (refused : out.failure ≠ none)
    (incumbent : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (closed : Closed d path) (frames : VisitFrames (vs ++ switchVisits d log c keys inputs s))
    (remaining : (d.lock.state t).Continues (d.lock.state d.last)) :
    Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) out.published.active recent live) ∧
    ∃ cs, (d.lock.state u).Charges (d.lock.state t) cs := by
  obtain ⟨inventory,cs,_,charged,_⟩ := chargedRefusal prior log ran refused incumbent closed frames remaining
  exact ⟨inventory,cs,charged⟩

end Charged

section WorkerMonetary

open Zcash.Runtime.NU8BatchPublication
open Zcash.Runtime.NU8LocalAction

/-- Install one actual default-worker success, so the accepted command has
one reached call rather than an optionally empty trace. The native SHA law
comes from the configured backend; only reached header, answer, and tree
laws and the original source openings are supplied. -/
example {providers m p base initialWitness subsequent past historicalEdges atActivation choice c session log
    source s t recent live} {ready : Ready (scope c.active.state.view c.generation source)}
    (unowned : providers.batch = none) (unmodified : providers.redpallas = none) (sha : m.sha = Digest.sha)
    (native : ∀ {session q out} (seen : OrdinaryReturn providers session q out), seen.NativeLaws m)
    (cut : Zcash.Chain.Historical.Monetary.CertifiedCut (Selection.primitives m) p base choice.boundary initialWitness)
    (history : Prefix m p base choice.boundary initialWitness subsequent past historicalEdges atActivation)
    (activation : AtActivation past)
    (ran : selectedAttempt providers session log (scope c.active.state.view c.generation source) s = .ok (.ok ready) t)
    (prior : RetainedOpenings m p past atActivation choice
      (Zcash.Chain.Historical.Monetary.cutAuthority choice.boundary initialWitness subsequent)
      (historic := history.openingAt) c.active recent live)
    (openings : AcceptedOpeningLaws m p past atActivation choice
      (Zcash.Chain.Historical.Monetary.cutAuthority choice.boundary initialWitness subsequent) ready
      (workerSource (session := session) (traces := log) ⟨s,t,ran⟩
        (WorkerExchanges.unowned unowned (OrdinaryExchanges.native sha unmodified native)))) :
    ∃ opened, AccountingResult (embed base.state) (Inventory.initial choice.boundary) ready.after opened
      (Zcash.Chain.Historical.Monetary.skippedValue historicalEdges +
        retainedSkipped (RetainedCore.install (c := c) (x := source) ready).active.records)
      (Zcash.Chain.Historical.Monetary.permittedLoss historicalEdges)
      (Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus ready.after.height -
        Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus base.state.height) := by
  let published := RetainedCore.install (c := c) (x := source) ready
  let hit : LivePath.CheckReturn (selectedAttempt providers session log) := ⟨_,ready,s,t,ran⟩
  have reached : LivePath.Command (selectedAttempt providers session log) c [] [source] s t
      ⟨published,none,1⟩ [hit] := .accepted rfl (.cons ready ran .nil) rfl rfl rfl
  obtain ⟨_,opened,⟨used⟩⟩ := defaultAcceptance reached prior unowned (OrdinaryExchanges.native sha unmodified native)
    (by intro seen mem; cases List.mem_singleton.mp mem; exact openings)
  exact ⟨opened,used.accounting cut history activation⟩

/-- A published branch crosses from the certified cut, through a nonempty
historical suffix, into the locally authorized NU8 worker. Historical
readback comes from the same invoked validator, not a second acceptance. -/
example {d check m root p book xs u s t vs key result}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (boundary : Boundary (selectedMeaning d.providers check m) p)
    (i : Invocation) (prior : LocalExecution d check m root i.old i.memo (.selection book) xs u s vs)
    (frame : Invocation.ActionTraceFrame d i check book)
    (ran : Selection.publishM (i.actionValidators d check book) book key s = .ok result t)
    (laws : PublicationLaws i.old d.providers check m i.memo)
    (calls : ∀ call a w
      (hit : Selection.LiveBook.PublishCall (i.actionValidators d check book) book key s t call a w),
      CallFrame d check i book call a w hit.returns)
    (history : JointHistoricalLaws (book := book) i laws boundary)
    (openings : SelectedOpeningLaws boundary (i.actionValidators d check book) (actionSelectedReader laws.modern))
    (start : book.current.active = ⟨⟨boundary.base,[]⟩,[]⟩)
    (extended : result.book.current.active.image.past ≠ boundary.base)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (success : result.status = .published)
    (closed : Closed d path) (frames : ActionVisitFrames (vs ++ actionPublishVisits d i check book key s))
    (remaining : OwnerContinues d t d.last)
    (safe : ¬ TranscriptBad (Publication.events (.selection book key result)))
    {ordinal : Nat} {edge : RetainedCore.Edge}
    (site : result.book.current.active.image.recent[ordinal]? = some edge) :
    let current : SelectedSpine boundary book.current.session book.current.active :=
      start.symm ▸ .start (.historical (Boundary.Prefix.here boundary))
    (∃ installed : SelectedReadback boundary result.book.current.session result.book.current.active,
      ImageAccounting boundary result.book.current.active.image installed.live ∧
      PublicationReplay (i.actionValidators d check book) book key result current installed) ∧
    (∃ historical, historical ≠ [] ∧ Zcash.Chain.Historical.Branch.Suffix boundary.base historical
      result.book.current.active.image.past) ∧
    AtActivation result.book.current.active.image.past ∧
    (∃ work replies, ActionLocalSelection.Used edge.checked book.current.session work replies ∧
      ActionLocalSelection.UsedSapling edge.checked (some history.keys) book.current.session work replies) ∧
    ∃ cs, ActionVisitCharges d check (vs ++ actionPublishVisits d i check book key s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs := by
  intro current
  obtain ⟨valid,money,cs,visits,charged,_⟩ :=
    chargedActionSelection i prior frame ran laws calls history openings current contenders success closed frames remaining safe
  obtain ⟨installed,replay⟩ := money.winner
  obtain ⟨historical,suffix,_⟩ := installed.accounting.totals
  have emptySuffix {base edges tip} (h : Zcash.Chain.Historical.Branch.Suffix base edges tip)
      (empty : edges = []) : tip = base := by
    cases h with
    | here => rfl
    | next _ => simp at empty
  have nonempty : historical ≠ [] := fun empty => extended (emptySuffix suffix empty)
  have modern : result.book.current.active.image.recent ≠ [] := by
    intro empty
    simp [empty] at site
  obtain ⟨_,_,_,_,facts,_⟩ := valid
  obtain ⟨_,_,_,source⟩ := facts.edge site
  obtain ⟨_,_,work,replies,_,_,_,_,action,_,sapling,_⟩ := source
  exact ⟨⟨installed,installed.accounting,replay⟩,⟨historical,nonempty,suffix⟩,installed.activation modern,
    ⟨work.plan,replies.shielded,action,history.configured ▸ sapling⟩,cs,visits,charged⟩

/-- Refusal preserves the incumbent exactly. The next actual switch extends
its retained openings and uses later tickets on the same closed owner. -/
example {d check m root old memo p base initialWitness subsequent past historicalEdges atActivation choice
    c xs u s v w t vs failedKeys failedInputs failed retryKeys retryInputs accepted recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs)
    (log : IO.Ref (Array Lean.Json))
    (first : Retained.switchM (actionCheck d check log) c failedKeys failedInputs s = .ok failed v)
    (refused : failed.failure ≠ none) (between : OwnerContinues d v w)
    (retry : Retained.switchM (actionCheck d check log) failed.published retryKeys retryInputs w = .ok accepted t)
    (success : accepted.failure = none) (laws : Exchanges d.providers check m)
    (reached : ∀ hit ∈ (LivePath.switch_trace retry).choose, ActionInterpreted (d := d) hit.returned)
    (cut : Zcash.Chain.Historical.Monetary.CertifiedCut (Selection.primitives (selectedMeaning d.providers check m))
      p base choice.boundary initialWitness)
    (history : Prefix (selectedMeaning d.providers check m) p base choice.boundary initialWitness subsequent
      past historicalEdges atActivation)
    (activation : AtActivation past)
    (incumbent : RetainedOpenings (selectedMeaning d.providers check m) p past atActivation choice
      (Zcash.Chain.Historical.Monetary.cutAuthority choice.boundary initialWitness subsequent)
      (historic := history.openingAt) c.active recent live)
    (openings : ∀ hit ∈ (LivePath.switch_trace retry).choose,
      AcceptedOpeningLaws (selectedMeaning d.providers check m) p past atActivation choice
        (Zcash.Chain.Historical.Monetary.cutAuthority choice.boundary initialWitness subsequent) hit.ready
        (actionWorkerSource (session := d.handle.session) (traces := log) ⟨hit.before,hit.after,hit.returned⟩ laws))
    (safe : ¬ TranscriptBad (LivePath.batch accepted.published.active)) (closed : Closed d path)
    (frames : ActionVisitFrames ((vs ++ workerSwitchVisits d (ActionWorker d check) log c failedKeys failedInputs s) ++
      workerSwitchVisits d (ActionWorker d check) log failed.published retryKeys retryInputs w))
    (remaining : OwnerContinues d t d.last) :
    failed.published.active = c.active ∧
    (∃ opened, AccountingResult (embed base.state) (Inventory.initial choice.boundary)
      accepted.published.active.state.view opened
      (Zcash.Chain.Historical.Monetary.skippedValue historicalEdges + retainedSkipped accepted.published.active.records)
      (Zcash.Chain.Historical.Monetary.permittedLoss historicalEdges)
      (Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus accepted.published.active.state.view.height -
        Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus base.state.height)) ∧
    (∃ cs, (d.lock.state u).Charges (d.lock.state t) cs) ∧
    ∃ cs₁ cs₂,
      ActionVisitCharges d check (workerSwitchVisits d (ActionWorker d check) log c failedKeys failedInputs s) cs₁ ∧
      ActionVisitCharges d check (workerSwitchVisits d (ActionWorker d check) log failed.published retryKeys retryInputs w) cs₂ ∧
      ∀ a ∈ cs₁, ∀ b ∈ cs₂, a.ticket.sequence < b.ticket.sequence := by
  obtain ⟨same,_,⟨_,opened,⟨used⟩⟩,_,⟨cs,_,charged,_⟩,ordered⟩ :=
    chargedActionRetry prior log first refused between retry success laws reached incumbent openings safe closed frames remaining
  exact ⟨same,⟨opened,used.accounting cut history activation⟩,⟨cs,charged⟩,ordered⟩

end WorkerMonetary
