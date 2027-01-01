import Zcash.Runtime.NU8SelectionSessionLocal

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Runtime.Historical

/-- After H1 succeeds privately and H2 reaches the historical quota
diagnostic, the same old ticket cannot replay anything. The fresh plan
uses the retired generation, not a reset controller or replacement of
the source registry. Only that reached world needs retry services. -/
theorem LocalSelectorReplacement.historicalQuotaRetry {e m recipes deterministic live host book tip paid root line
    s h1 h2} {profile : LocalSelectorProfile m e} {effects : NU8AttemptCapacity.Effects e.providers live}
    (stop : LocalSelectorReplacement e m recipes profile deterministic effects host book tip 1 paid root line s)
    (planned : stop.intent = .interrupted .historicalQuota 1)
    (originals : replacement book.current.active tip.path = [h1,h2])
    (prior : SelectorHistory m recipes root paid book) (nominated : nominate book = .ok tip) (initial : live s)
    (retrySpool : Report.Attempts) (retryLine : String)
    (retry : ∀ t, publishM (e.validators (book.current.generation + 1)) book (ticket book tip) s =
        .ok ⟨historicalQuotaBook book,.blocked,1⟩ t → live t →
      ∃ source : LocalSelectorReplacement {e with attempts := retrySpool} m recipes
        (profile.withAttempts retrySpool) deterministic effects host (historicalQuotaBook book) tip 2 paid root retryLine t,
        source.intent = .complete) :
    ∃ (stopped accepted : Result) (afterStop afterRetry : World),
      publishM (e.validators (book.current.generation + 1)) book (ticket book tip) s = .ok stopped afterStop ∧
      HistoricalQuotaAfterOne e m recipes root paid book tip h1 h2 s afterStop stopped ∧
      publishM (({e with attempts := retrySpool} : Endpoint).validators (stopped.book.current.generation + 2))
        stopped.book (ticket book tip) afterStop = .ok ⟨stopped.book,.stale,0⟩ afterStop ∧
      plan stopped.book = .ok (ticket stopped.book tip) ∧ ticket stopped.book tip ≠ ticket book tip ∧
      publishM (({e with attempts := retrySpool} : Endpoint).validators (stopped.book.current.generation + 2))
        stopped.book (ticket stopped.book tip) afterStop = .ok accepted afterRetry ∧
      accepted.status = .published ∧ accepted.progress = 2 ∧ Matches accepted.book.current.active tip.path ∧
      accepted.book.current.active.image.phase = tip.path.image.phase ∧
      Chain.Historical.Selection.Best score Tip.rank (eligible stopped.book) tip ∧
      SourceSpine m recipes root accepted.book.current.active := by
  obtain ⟨stopped,t,ran,alive,seen⟩ := stop.historicalQuotaAfterOne planned originals prior nominated initial
  have observed := seen
  rcases seen with ⟨rfl,_⟩
  let next := historicalQuotaBook book
  have nextNomination : nominate next = .ok tip := nominated
  have newOwner : (ticket book tip).owner.generation ≠ next.current.generation := by
    change book.current.generation ≠ book.current.generation + 2
    omega
  have stale := selector_stale_generation (book := next) (key := ticket book tip) (s := t)
    (v := (({e with attempts := retrySpool} : Endpoint).validators (next.current.generation + 2))) newOwner
  obtain ⟨fresh,complete⟩ := retry t ran alive
  obtain ⟨accepted,u,reran,_,published,matched,phase,best,source⟩ :=
    fresh.publishes complete (prior.retireTo (book.current.generation + 2)) nextNomination alive
  obtain ⟨winner,_,_,found,_,_,_,_,_,progress⟩ := publishIO reran published
  cases Except.ok.inj (found.symm.trans nextNomination)
  change accepted.progress = (replacement book.current.active tip.path).length at progress
  rw [originals] at progress
  refine ⟨_,accepted,t,u,ran,observed,stale,?_,?_,reran,published,progress,matched,phase,best,source⟩
  · change Except.map (ticket next) (nominate next) = .ok (ticket next tip)
    rw [nextNomination]
    rfl
  · intro eq
    exact newOwner (congrArg (fun (t : Ticket) => t.owner.generation) eq.symm)

/-- Interpret the worker-generated four-turn prefix. Source plans are
needed only at the two real spool entries. The old submission is stale
before dispatch, and the intervening `plan` saves the new owner's ticket. -/
theorem historicalQuotaRetryTurns {old modern action replay installed reader m recipes paid deterministic live host}
    {invocation : Nat} {start stopped stale replanned returned : NU8Selection.Session} {s a b c exit : World}
    {tip : Tip} {h1 h2 : Request}
    {stopLine staleLine planLine retryLine stopBytes staleBytes planBytes retryBytes f1 f2 f3 f4}
    (first : SelectorTurn old modern action replay installed reader
      ⟨stopLine,stopBytes,owner start.book,f1,.publish (ticket start.book tip).owner 1⟩
      invocation start s stopped a (selectorSourceObservations m recipes replay.controller.active paid))
    (oldTicket : SelectorTurn old modern action replay installed reader
      ⟨staleLine,staleBytes,owner (historicalQuotaBook start.book),f2,.publish (ticket start.book tip).owner 2⟩
      (invocation+1) stopped a stale b (selectorSourceObservations m recipes replay.controller.active paid))
    (newTicket : SelectorTurn old modern action replay installed reader
      ⟨planLine,planBytes,owner (historicalQuotaBook start.book),f3,.plan⟩
      (invocation+2) stale b replanned c (selectorSourceObservations m recipes replay.controller.active paid))
    (last : SelectorTurn old modern action replay installed reader
      ⟨retryLine,retryBytes,owner (historicalQuotaBook start.book),f4,
        .publish (ticket (historicalQuotaBook start.book) tip).owner 2⟩
      (invocation+3) replanned c returned exit (selectorSourceObservations m recipes replay.controller.active paid))
    (nominated : nominate start.book = .ok tip)
    (originals : replacement start.book.current.active tip.path = [h1,h2])
    (prior : SelectorHistory m recipes replay.controller.active paid start.book)
    (saved : start.saved = some (ticket start.book tip))
    (room : ¬ start.capacityRefused (ticket start.book tip))
    (retryRoom :
      let book := historicalQuotaBook start.book
      let fresh := ticket book tip
      ¬ ({start with book := book, saved := some fresh} : NU8Selection.Session).capacityRefused fresh)
    (initial : live first.line.entry) (retryLive : live last.line.entry)
    (stopSource : ∃ (profile : LocalSelectorProfile m ⟨old,modern,action,first.attempts,none⟩)
        (effects : NU8AttemptCapacity.Effects modern live)
        (p : LocalSelectorReplacement ⟨old,modern,action,first.attempts,none⟩ m recipes profile deterministic effects
          host start.book tip 1 paid replay.controller.active stopLine first.line.entry),
        p.intent = .interrupted .historicalQuota 1)
    (retrySource : ∃ (profile : LocalSelectorProfile m ⟨old,modern,action,last.attempts,none⟩)
        (effects : NU8AttemptCapacity.Effects modern live)
        (p : LocalSelectorReplacement ⟨old,modern,action,last.attempts,none⟩ m recipes profile deterministic effects
          host (historicalQuotaBook start.book) tip 2 paid replay.controller.active retryLine last.line.entry),
        p.intent = .complete) :
    first.line.notice.status = .blocked ∧ first.line.notice.progress = 1 ∧
    first.line.notice.committed = false ∧
    HistoricalQuotaAfterOne ⟨old,modern,action,first.attempts,none⟩ m recipes replay.controller.active paid
      start.book tip h1 h2 first.line.entry first.line.terminal ⟨historicalQuotaBook start.book,.blocked,1⟩ ∧
    oldTicket.line.notice.status = .stale ∧ oldTicket.line.entry = oldTicket.line.terminal ∧ stale = stopped ∧
    newTicket.line.notice.status = .checked ∧
    last.line.notice.status = .published ∧ last.line.notice.progress = 2 ∧ last.line.notice.committed = true ∧
    Matches returned.book.current.active tip.path ∧ returned.book.current.active.image.phase = tip.path.image.phase ∧
    Chain.Historical.Selection.Best score Tip.rank (eligible stopped.book) tip := by
  obtain ⟨_,_,plan,planned⟩ := stopSource
  obtain ⟨r,ran,next,status,_,progress,committed,_⟩ :=
    first.line.enteredPublish rfl saved rfl room
  obtain ⟨r',t,ran',_,qualified⟩ := plan.historicalQuotaAfterOne planned originals prior nominated initial
  obtain ⟨sameResult,sameWorld⟩ := EST.Out.ok.inj (ran.symm.trans ran')
  subst r' t
  have observed := qualified
  rcases qualified with ⟨rfl,_⟩
  subst stopped
  obtain ⟨kept,staleStatus,noDispatch⟩ := oldTicket.line.staleTicket (.inl rfl)
  subst stale
  have nomination : nominate (historicalQuotaBook start.book) = .ok tip := nominated
  have freshPlan : Zcash.Experimental.NU8.Selection.plan (historicalQuotaBook start.book) =
      .ok (ticket (historicalQuotaBook start.book) tip) := by
    unfold Zcash.Experimental.NU8.Selection.plan
    rw [nomination]
    rfl
  obtain ⟨savedFresh,plannedStatus,_,_⟩ := newTicket.line.planned rfl freshPlan
  subst replanned
  obtain ⟨_,_,fresh,complete⟩ := retrySource
  obtain ⟨r,replayed,installed,statusFresh,_,progressFresh,committedFresh,_⟩ :=
    last.line.enteredPublish rfl rfl rfl retryRoom
  obtain ⟨r',t,replayed',_,published,matched,exactPhase,best,_⟩ :=
    fresh.publishes complete (prior.retireTo (start.book.current.generation + 2)) nomination retryLive
  obtain ⟨sameResult,sameWorld⟩ := EST.Out.ok.inj (replayed.symm.trans replayed')
  subst r' t
  subst returned
  obtain ⟨_,_,_,found,_,_,_,_,_,count⟩ := publishIO replayed published
  cases Except.ok.inj (found.symm.trans nomination)
  change r.progress = (replacement start.book.current.active tip.path).length at count
  rw [originals] at count
  exact ⟨status,progress,committed,observed,staleStatus,noDispatch,rfl,plannedStatus,
    statusFresh.trans published,progressFresh.trans count,by simp [committedFresh,published],
    matched,exactPhase,best⟩

end Zcash.Runtime.NU8Capacity.Selection
