import Zcash.Runtime.NU8CapacityMoney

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
    (rules : OpeningAt (m := m) (choice := choice) (historic := history.openingAt)
      (authority := Zcash.Chain.Historical.Monetary.cutAuthority notes initialWitness subsequent)
      (past := past) (initial := atActivation) (CommandSite c keys (LivePath.switch_trace ran).choose)
      (fun parent ok _ => OpenedReturn parent.selected ok)) :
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

/-- Empty replacement installs only the certified common ancestor; no
opening law for either worker route or for any sibling is needed. -/
example {m p book key result s t} {v : Selection.Validators IO} (boundary : Boundary m p)
    (pedersen : m.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (current : SelectedSpine boundary book.current.session book.current.active)
    (empty : publicationInputs book = [])
    (ran : Selection.publishM v book key s = .ok result t)
    (published : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
      ImageAccounting boundary result.book.current.active.image out.live := by
  obtain ⟨out,_⟩ := (selectedWinner (empty.symm ▸ SelectionLaws.empty pedersen) current ran published safe).2
  exact ⟨out,out.accounting⟩

/-- Only the single reached replacement source needs openings; a sibling
can be eligible without its opening certificate being an input. -/
example {m p v book key result s t chosen} (boundary : Boundary m p)
    (current : SelectedSpine boundary book.current.session book.current.active)
    (winnerInputs : publicationInputs book = [chosen])
    (chosenLaws : SelectionLaws boundary v [chosen])
    (ran : Selection.publishM v book key s = .ok result t)
    (published : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out ∧
        ImageAccounting boundary result.book.current.active.image out.live := by
  obtain ⟨out,replay⟩ := (selectedWinner (winnerInputs.symm ▸ chosenLaws) current ran published safe).2
  exact ⟨out,replay,out.accounting⟩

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

/-- Open one actual default-worker success at its certified predecessor.
The native SHA law comes from the configured backend; only reached header,
answer, and tree laws and the original source openings are supplied. -/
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
    (openings : AcceptedOpeningLaws prior.selected ready
      (workerSource (session := session) (traces := log) ⟨s,t,ran⟩
        (WorkerExchanges.unowned unowned (OrdinaryExchanges.native sha unmodified native)))) :
    ∃ opened, AccountingResult (embed base.state) (Inventory.initial choice.boundary) ready.after opened
      (Zcash.Chain.Historical.Monetary.skippedValue historicalEdges +
        retainedSkipped (RetainedCore.install (c := c) (x := source) ready).active.records)
      (Zcash.Chain.Historical.Monetary.permittedLoss historicalEdges)
      (Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus ready.after.height -
        Zcash.Chain.Historical.storedNsmSeedCredit base.state.profile.consensus base.state.height) := by
  obtain ⟨_,⟨used⟩⟩ := prior.openReady ready
    (defaultWorkerOpenRule prior.selected ⟨s,t,ran⟩ unowned (OrdinaryExchanges.native sha unmodified native) openings)
  exact ⟨_,used.accounting cut history activation⟩

private def selectedCut {m p} {book : Selection.Book} (boundary : Boundary m p)
    (start : book.current.active = ⟨⟨boundary.base,[]⟩,[]⟩) :
    SelectedSpine boundary book.current.session book.current.active :=
  start.symm ▸ .start (.historical (Boundary.Prefix.here boundary))

private theorem crossedHistory {m p session path} {boundary : Boundary m p}
    (used : SelectedReadback boundary session path)
    (extended : path.image.past ≠ boundary.base) (modern : path.image.recent ≠ []) :
    (∃ historical, historical ≠ [] ∧ Zcash.Chain.Historical.Branch.Suffix boundary.base historical path.image.past) ∧
      AtActivation path.image.past := by
  obtain ⟨historical,suffix,_⟩ := used.accounting.totals
  have emptySuffix {base edges tip} (h : Zcash.Chain.Historical.Branch.Suffix base edges tip)
      (empty : edges = []) : tip = base := by
    cases h with
    | here => rfl
    | next _ => simp at empty
  exact ⟨⟨historical,fun empty => extended (emptySuffix suffix empty),suffix⟩,used.activation modern⟩

/-- The actual native/default `publishM` call uses an ordinary worker, not
a batch deployment. Its nonempty historical suffix and activation crossing
are read from the returned monetary spine. -/
example {providers : Zcash.Runtime.NU8Acceptance.Providers} {m p book key result s t}
    (i : Invocation) (boundary : Boundary m p)
    (unowned : providers.batch = none) (ordinary : OrdinaryExchanges providers m)
    (ran : Selection.publishM
      (Zcash.Runtime.NU8Selection.authorizedValidators i.old providers none i.log id (fun _ => none) i.memo
        (book.current.generation + i.budget)) book key s = .ok result t)
    (history : NativeHistoricalLaws (providers := providers) (book := book) boundary i)
    (openings : SelectedOpeningLaws boundary (nativeSelectionValidators i providers book) (publicationInputs book)
      (nativeSelectedReader (WorkerExchanges.unowned unowned ordinary)))
    (start : book.current.active = ⟨⟨boundary.base,[]⟩,[]⟩)
    (extended : result.book.current.active.image.past ≠ boundary.base)
    (modern : result.book.current.active.image.recent ≠ [])
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (published : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ installed : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay (nativeSelectionValidators i providers book) book key result (selectedCut boundary start) installed ∧
      ImageAccounting boundary result.book.current.active.image installed.live ∧
      (∃ historical, historical ≠ [] ∧ Zcash.Chain.Historical.Branch.Suffix boundary.base historical
        result.book.current.active.image.past) ∧
      AtActivation result.book.current.active.image.past := by
  rw [← nativeSelectionValidators_authorized i providers book] at ran
  have selected := nativeSelection i ran history (WorkerExchanges.unowned unowned ordinary)
    openings (selectedCut boundary start) contenders published safe
  obtain ⟨installed,replay⟩ := selected.winner
  exact ⟨installed,replay,installed.accounting,crossedHistory installed extended modern⟩

/-- The receipt-free Action/Sapling route also crosses from the actual
historical worker into the ordinary NU8 worker, with no batch owner and
no second validation or transition supplied by the caller. -/
example {providers : Zcash.Runtime.NU8Acceptance.Providers} {check m p book key result s t} (i : Invocation)
    (boundary : Boundary (selectedMeaning providers check m) p)
    (unowned : providers.batch = none) (ordinary : OrdinaryJointExchanges providers check m i)
    (ran : Selection.publishM
      (Zcash.Runtime.NU8Selection.authorizedValidators i.old providers (some check) i.log id (fun _ => none) i.memo
        (book.current.generation + i.budget)) book key s = .ok result t)
    (history : JointHistoricalLaws (book := book) i (ordinary.publication unowned) boundary)
    (openings : SelectedOpeningLaws boundary (jointSelectionValidators i providers check book) (publicationInputs book)
      (actionSelectedReader (ordinary.publication unowned).modern))
    (start : book.current.active = ⟨⟨boundary.base,[]⟩,[]⟩)
    (extended : result.book.current.active.image.past ≠ boundary.base)
    (modern : result.book.current.active.image.recent ≠ [])
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (published : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    ∃ installed : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay (jointSelectionValidators i providers check book) book key result (selectedCut boundary start) installed ∧
      ImageAccounting boundary result.book.current.active.image installed.live ∧
      (∃ historical, historical ≠ [] ∧ Zcash.Chain.Historical.Branch.Suffix boundary.base historical
        result.book.current.active.image.past) ∧
      AtActivation result.book.current.active.image.past := by
  rw [← jointSelectionValidators_authorized i providers check book] at ran
  have selected := jointSelection i ran (ordinary.publication unowned) history
    openings (selectedCut boundary start) contenders published safe
  obtain ⟨installed,replay⟩ := selected.winner
  exact ⟨installed,replay,installed.accounting,crossedHistory installed extended modern⟩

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
    (openings : SelectedOpeningLaws boundary (i.actionValidators d check book) (publicationInputs book)
      (actionSelectedReader laws.modern))
    (start : book.current.active = ⟨⟨boundary.base,[]⟩,[]⟩)
    (extended : result.book.current.active.image.past ≠ boundary.base)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (success : result.status = .published)
    (closed : Closed d path) (frames : ActionVisitFrames (vs ++ actionPublishVisits d i check book key s))
    (remaining : OwnerContinues d t d.last)
    (safe : ¬ TranscriptBad (Publication.events (.selection book key result)))
    {ordinal : Nat} {edge : RetainedCore.Edge}
    (site : result.book.current.active.image.recent[ordinal]? = some edge) :
    let current := selectedCut boundary start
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
  have modern : result.book.current.active.image.recent ≠ [] := by
    intro empty
    simp [empty] at site
  obtain ⟨_,_,_,_,facts,_⟩ := valid
  obtain ⟨_,_,_,source⟩ := facts.edge site
  obtain ⟨_,_,work,replies,_,_,_,_,action,_,sapling,_⟩ := source
  obtain ⟨crossed,activation⟩ := crossedHistory installed extended modern
  exact ⟨⟨installed,installed.accounting,replay⟩,crossed,activation,
    ⟨work.plan,replies.shielded,action,history.configured ▸ sapling⟩,cs,visits,charged⟩

/-- Refusal preserves the incumbent exactly. The next switch uses its own
trace reference and later tickets on the same closed owner. -/
example {d check m root old memo p base initialWitness subsequent past historicalEdges atActivation choice
    c xs u s v w t vs failedKeys failedInputs failed retryKeys retryInputs accepted recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs)
    (failedLog retryLog : IO.Ref (Array Lean.Json))
    (first : Retained.switchM (actionCheck d check failedLog) c failedKeys failedInputs s = .ok failed v)
    (refused : failed.failure ≠ none) (between : OwnerContinues d v w)
    (retry : Retained.switchM (actionCheck d check retryLog) failed.published retryKeys retryInputs w = .ok accepted t)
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
    (openings :
      let unchanged := (LivePath.switch_trace first).choose_spec.refusal refused
      AcceptedCommandOpenings (c := failed.published) (unchanged.symm ▸ incumbent) retryKeys
        (LivePath.switch_trace retry).choose (fun returned =>
          actionWorkerSource (session := d.handle.session) (traces := retryLog) returned laws))
    (safe : ¬ TranscriptBad (LivePath.batch accepted.published.active)) (closed : Closed d path)
    (frames : ActionVisitFrames ((vs ++ workerSwitchVisits d (ActionWorker d check) failedLog c failedKeys failedInputs s) ++
      workerSwitchVisits d (ActionWorker d check) retryLog failed.published retryKeys retryInputs w))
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
      ActionVisitCharges d check (workerSwitchVisits d (ActionWorker d check) failedLog c failedKeys failedInputs s) cs₁ ∧
      ActionVisitCharges d check (workerSwitchVisits d (ActionWorker d check) retryLog failed.published retryKeys retryInputs w) cs₂ ∧
      ∀ a ∈ cs₁, ∀ b ∈ cs₂, a.ticket.sequence < b.ticket.sequence := by
  obtain ⟨same,_,⟨_,opened,⟨used⟩⟩,_,⟨cs,_,charged,_⟩,ordered⟩ :=
    chargedActionRetry prior failedLog retryLog first refused between retry success laws reached incumbent openings safe closed
      frames remaining
  exact ⟨same,⟨opened,used.accounting cut history activation⟩,⟨cs,charged⟩,ordered⟩

end WorkerMonetary

section ServedEconomicSource
open Zcash.Runtime.NU8Capacity.Selection

/-- Consume the source and monetary evidence of `publish_recorded_money`
at the actually installed session. The winner's openings are not used to
account for a retained competing image. -/
example {m p recipes root e replay installed ss line invocation key budget s}
    {boundary : Boundary m p}
    (served : ServedSelection e replay installed ss line invocation key budget s (fun result _ =>
      SourceSpine m recipes root result.book.current.active ∧
      (∃ opened : SelectedReadback boundary result.book.current.session result.book.current.active,
        ImageAccounting boundary result.book.current.active.image opened.live) ∧
      ∀ other ∈ Selection.eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live)) :
    Zcash.Runtime.NU8Capacity.At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      (∀ child, next.book.current.active.image.phase = .modern child →
        ∃ (frame : Selection.Frame) (i : SourceHistory.Input),
          next.book.current.active.frames.head? = some frame ∧
          SourceHistory.Facts m frame.before.phase.view frame.generation frame.request.block.source i ∧
          Coins.AssessmentSource frame.before.phase.view.profile frame.before.phase.view.parent.economics
            i.proposal.economics.funding i.proposal.rows i.proposal.economics ∧
          child.balances = i.proposal.economics.after ∧
          child.nsmValueBalance = i.proposal.economics.change.child) ∧
      (∃ live, ImageAccounting boundary next.book.current.active.image live) ∧
      ∀ other ∈ Selection.eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live) := by
  apply served.weaken
  rintro _ _ ⟨_,_,_,rfl,_,spine,⟨opened,assets⟩,retained⟩
  refine ⟨?_,⟨opened.live,assets⟩,retained⟩
  intro child phase
  obtain ⟨frame,_,i,stack,_,source,economic,balances,reserve⟩ := spine.latestLedger phase
  exact ⟨frame,i,by simp [stack],source,economic,balances,reserve⟩

end ServedEconomicSource
