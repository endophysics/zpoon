module

public import Zcash.Chain.Historical.SeedIssuanceSpec
public import Zcash.Chain.Historical.SeedSpec
public import Zcash.Chain.Historical.LedgerProofs

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Historical (balance)
open Zcash.Chain.Historical.PoolLedger

/-- The arithmetic expression is exactly the independently checked complete coinbase. -/
theorem Entry.checked_claim (e : Entry)
    (step : SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after) :
    ∃ coinbase ordinary, e.block.transactions = coinbase :: ordinary ∧
      SourceCheckedCoinbaseStages e.before.profile.consensus coinbase e.claim ∧
      SourceCheckedCoinbaseClaim e.before.profile.consensus (e.before.height + 1)
        e.claim e.prepared.feeTotal e.before.nsmValueBalance := by
  obtain ⟨cb, rest, claimed, _, txs, _, _, _, _, _, stages, _, checked⟩ := step.coinbaseAccounting
  have value : e.claim = claimed := by
    simp [Entry.claim, txs, stages.value]
  rw [value]
  exact ⟨cb, rest, txs, stages, checked⟩

/-- The existential loss of the existing ledger theorem is this occurrence's loss. -/
theorem Entry.ledger (e : Entry)
    (step : SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after) :
    0 ≤ e.loss ∧
    trackedLedgerValue e.after - trackedLedgerValue e.before =
      sourceBlockSubsidy e.before.profile.consensus (e.before.height + 1) +
      sourceAdditionalBlockSubsidy e.before.profile.consensus (e.before.height + 1)
        e.before.nsmValueBalance -
      sourceNsmFeeContribution e.before.profile.consensus (e.before.height + 1) e.prepared.feeTotal - e.loss ∧
    (sourceActiveAt e.before.profile.consensus.activations.nu6 (e.before.height + 1) = true → e.loss = 0) := by
  obtain ⟨cb, rest, claimed, loss, txs, checked, _, lossEq, nonneg, issued, _, zero⟩ := step.ledgerDelta
  have claim : e.claim = claimed := by
    have stages := coinbase_checked_iff.mp checked
    simp [Entry.claim, txs, stages.value]
  have same : e.loss = loss := by
    rw [Entry.loss, claim, step.admission.deferredNetChange_eq, step.admission.totalSubsidy_eq, lossEq]
  rw [same]
  exact ⟨nonneg, issued, zero⟩

theorem Trace.profile {start finish : State} {xs : List Entry} (t : Trace start xs finish) :
    finish.profile = start.profile := by
  induction t with
  | nil => rfl
  | snoc e prior parent step ih =>
      have p := step.nsm_installation.1
      rw [parent] at p
      exact p.trans ih

theorem Trace.length {start finish : State} {xs : List Entry} (t : Trace start xs finish) :
    finish.height = start.height + xs.length := by
  induction t with
  | nil => simp
  | snoc e prior parent step ih =>
      have h := step.nsm_installation.2.1
      rw [parent, ih] at h
      simpa [Nat.add_assoc] using h

theorem Trace.append {a b c : State} {xs ys : List Entry}
    (left : Trace a xs b) (right : Trace b ys c) : Trace a (xs ++ ys) c := by
  induction right with
  | nil => simpa using left
  | snoc e prior parent step ih =>
      simpa [List.append_assoc] using Trace.snoc e ih parent step

private theorem trace_unsnoc {a c : State} {all ys : List Entry} {e : Entry}
    (t : Trace a all c) (eq : all = ys ++ [e]) :
    ∃ b, Trace a ys b ∧ e.before = b ∧
      SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after ∧ c = e.after := by
  cases t with
  | nil => simp at eq
  | snoc entry prior parent step =>
      have parts := List.concat_inj.mp (by simpa only [List.concat_eq_append] using eq)
      obtain ⟨rfl, rfl⟩ := parts
      exact ⟨_, prior, parent, step, rfl⟩

theorem Trace.split {a c : State} {xs ys : List Entry} (t : Trace a (xs ++ ys) c) :
    ∃ b, Trace a xs b ∧ Trace b ys c := by
  have aux : ∀ zs : List Entry, ∀ (c : State), Trace a (xs ++ zs.reverse) c →
      ∃ b, Trace a xs b ∧ Trace b zs.reverse c := by
    intro zs
    induction zs with
    | nil =>
        intro c t
        exact ⟨c, by simpa using t, Trace.nil c⟩
    | cons e zs ih =>
        intro c t
        have eq : xs ++ (e :: zs).reverse = (xs ++ zs.reverse) ++ [e] := by
          simp [List.reverse_cons, List.append_assoc]
        obtain ⟨mid, prior, parent, step, rfl⟩ := trace_unsnoc t eq
        obtain ⟨b, left, right⟩ := ih _ prior
        exact ⟨b, left, by simpa [List.reverse_cons] using Trace.snoc e right parent step⟩
  have result := aux ys.reverse c (by simpa using t)
  simpa using result

/-- Each position has its own connected source edge, even for equal blocks or losses. -/
theorem Trace.occurrence {start finish : State} {xs ys : List Entry} {e : Entry}
    (t : Trace start (xs ++ e :: ys) finish) :
    ∃ before, Trace start xs before ∧ e.before = before ∧
      SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after ∧
      Trace e.after ys finish ∧ e.before.height = start.height + xs.length ∧
      e.before.profile = start.profile := by
  have t' : Trace start ((xs ++ [e]) ++ ys) finish := by
    simpa [List.append_assoc] using t
  obtain ⟨mid, head, tail⟩ := Trace.split t'
  obtain ⟨before, pre, parent, step, eq⟩ := trace_unsnoc head rfl
  subst mid
  exact ⟨before, pre, parent, step, tail, by rw [parent, pre.length],
    by rw [parent, pre.profile]⟩

/-- Conversely a connected checked occurrence between two exact traces belongs
at that position of the combined trace. -/
theorem Trace.insert_occurrence {start before finish : State} {xs ys : List Entry} (e : Entry)
    (pre : Trace start xs before) (parent : e.before = before)
    (step : SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after)
    (suffix : Trace e.after ys finish) : Trace start (xs ++ e :: ys) finish := by
  simpa [List.append_assoc] using (Trace.snoc e pre parent step).append suffix

/-- Checked stages have a unique value for the same source coinbase. -/
theorem Entry.claim_unique (e : Entry)
    (step : SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after)
    {coinbase : Transaction} {ordinary : List Transaction} {claimed : Int}
    (txs : e.block.transactions = coinbase :: ordinary)
    (checked : SourceCheckedCoinbaseStages e.before.profile.consensus coinbase claimed) :
    claimed = e.claim := by
  obtain ⟨cb, rest, shape, stages, _⟩ := e.checked_claim step
  have same := (List.cons.inj (shape.symm.trans txs)).1
  subst cb
  have a := coinbase_checked_iff.mpr stages
  have b := coinbase_checked_iff.mpr checked
  rw [b] at a
  exact Option.some.inj a

/-- The existing delta's checked existential cannot choose a different loss. -/
theorem Entry.loss_unique (e : Entry)
    (step : SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after)
    {coinbase : Transaction} {ordinary : List Transaction} {claimed loss : Int}
    (txs : e.block.transactions = coinbase :: ordinary)
    (checked : sourceCoinbaseOutputValue e.before.profile.consensus coinbase = some claimed)
    (equation : loss = sourceTotalBlockSubsidy e.before.profile.consensus (e.before.height + 1)
        e.before.nsmValueBalance +
      sourceMinerFees e.before.profile.consensus (e.before.height + 1) e.prepared.feeTotal -
      claimed - sourceDeferredNetChange e.before.profile.consensus (e.before.height + 1)
        (sourceTotalBlockSubsidy e.before.profile.consensus (e.before.height + 1)
          e.before.nsmValueBalance)) :
    loss = e.loss := by
  have claim := e.claim_unique step txs (coinbase_checked_iff.mp checked)
  rw [equation, claim, Entry.loss, step.admission.deferredNetChange_eq,
    step.admission.totalSubsidy_eq]

/-- Source genesis is height zero and has neither issued value nor stored
reserve, so the inclusive genesis zero is not an omitted positive edge. -/
theorem Origin.genesis_zero {state : State} (origin : Origin state) :
    state.height = 0 ∧ trackedLedgerValue state = 0 ∧ state.nsmValueBalance = 0 := by
  obtain ⟨_, _, genesis⟩ := origin
  exact ⟨genesis.2.1, GenesisOrigin.trackedLedgerValue_zero genesis,
    GenesisOrigin.nsmValueBalance_zero genesis⟩

/-- The inclusive loss inventory has a zero opening shortfall. This alone
does not identify the literal inclusive sum of the subsidy function. -/
theorem genesis_inclusive {g s xs} (origin : Origin g) (t : Trace g xs s) :
    let opening := scheduledTotal (sourceBlockSubsidy g.profile.consensus) g.height -
      (trackedLedgerValue g + g.nsmValueBalance)
    (opening :: losses xs).length = s.height + 1 ∧ (opening :: losses xs).sum = (losses xs).sum := by
  obtain ⟨height, issued, stored⟩ := origin.genesis_zero
  simp [t.length, height, issued, stored, scheduledTotal, losses]

theorem Trace.nonnegative {start finish : State} {xs : List Entry} (t : Trace start xs finish) :
    ∀ l ∈ losses xs, 0 ≤ l := by
  induction t with
  | nil => simp [losses]
  | snoc e prior parent step ih =>
      intro l member
      simp only [losses, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at member
      rcases member with member | rfl
      · exact ih l member
      · exact (e.ledger step).1

theorem Trace.sum_nonnegative {start finish : State} {xs : List Entry} (t : Trace start xs finish) :
    0 ≤ (losses xs).sum := by
  induction t with
  | nil => simp [losses]
  | snoc e prior parent step ih =>
      have nonneg := (e.ledger step).1
      simp only [losses, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Int.add_zero] at ih ⊢
      omega

theorem Trace.sum_append {a b c : State} {xs ys : List Entry}
    (_left : Trace a xs b) (_right : Trace b ys c) :
    (losses (xs ++ ys)).sum = (losses xs).sum + (losses ys).sum := by
  simp [losses, List.map_append, List.sum_append]

theorem Trace.monotone {a b c : State} {xs ys : List Entry}
    (left : Trace a xs b) (right : Trace b ys c) :
    (losses xs).sum ≤ (losses (xs ++ ys)).sum := by
  rw [Trace.sum_append left right]
  have := right.sum_nonnegative
  omega

theorem Trace.sum_zero {start finish : State} {xs : List Entry} (t : Trace start xs finish)
    (active : sourceActiveAt start.profile.consensus.activations.nu6 (start.height + 1) = true) :
    (losses xs).sum = 0 := by
  induction t with
  | nil => simp [losses]
  | snoc e prior parent step ih =>
      have earlier := ih
      have prof := prior.profile
      have height := prior.length
      have nextActive : sourceActiveAt e.before.profile.consensus.activations.nu6
          (e.before.height + 1) = true := by
        rw [parent, prof, height]
        cases activation : start.profile.consensus.activations.nu6 with
        | none => simp [sourceActiveAt, activation] at active
        | some n => simp [sourceActiveAt, activation] at active ⊢; omega
      have zero := (e.ledger step).2.2 nextActive
      simp only [losses, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Int.add_zero]
      change (losses _).sum + e.loss = 0
      omega

private theorem scheduled_next (amount : Nat → Int) (height : Nat) :
    scheduledTotal amount (height + 1) = scheduledTotal amount height + amount (height + 1) := by
  simp [scheduledTotal, List.range_succ, List.map_append, List.sum_append]

theorem inclusiveSchedule_next (amount : Nat → Int) (height : Nat) :
    inclusiveSchedule amount (height + 1) = inclusiveSchedule amount height + amount (height + 1) := by
  simp [inclusiveSchedule, List.range_succ, List.map_append, List.sum_append, Int.add_assoc]

/-- ZIP 237's inclusive ordinal schedule under the modeled zero-genesis
convention equals the existing positive-height schedule at every height. -/
theorem modeled_inclusive_schedule (c : Consensus) (height : Nat) :
    inclusiveSchedule (modeledIssuance c) height =
      scheduledTotal (sourceBlockSubsidy c) height := by
  induction height with
  | zero => simp [inclusiveSchedule, modeledIssuance, scheduledTotal]
  | succ h ih =>
      rw [inclusiveSchedule_next, scheduled_next, ih]
      rfl

/-- For an unmodified schedule, the inclusive sum differs by exactly its
height-zero value. -/
theorem literal_inclusive_schedule (amount : Nat → Int) (height : Nat) :
    inclusiveSchedule amount height = amount 0 + scheduledTotal amount height := by
  induction height with
  | zero => simp [inclusiveSchedule, scheduledTotal]
  | succ h ih =>
      rw [inclusiveSchedule_next, scheduled_next, ih]
      omega

theorem literal_inclusive_schedule_iff (amount : Nat → Int) (height : Nat) :
    inclusiveSchedule amount height = scheduledTotal amount height ↔ amount 0 = 0 := by
  rw [literal_inclusive_schedule]
  omega

/-- A positive slow-start half interval makes the literal genesis subsidy
zero; no such conclusion is made for all supported configurations. -/
theorem literal_inclusive_of_slow_start (c : Consensus) (height : Nat)
    (positive : 0 < c.subsidy.slowStartInterval / 2) :
    inclusiveSchedule (sourceBlockSubsidy c) height =
      scheduledTotal (sourceBlockSubsidy c) height := by
  apply (literal_inclusive_schedule_iff _ _).2
  simp [sourceBlockSubsidy, positive]

theorem Trace.conservation {start finish : State} {xs : List Entry} (t : Trace start xs finish)
    (origin : Origin start) :
    trackedLedgerValue finish + finish.nsmValueBalance =
      scheduledTotal (sourceBlockSubsidy finish.profile.consensus) finish.height +
        storedNsmSeedCredit finish.profile.consensus finish.height - (losses xs).sum := by
  induction t with
  | nil =>
      obtain ⟨p, b, genesis⟩ := origin
      obtain ⟨ls, len, _, law⟩ := GenesisOrigin.monetary genesis
      have empty : ls = [] := by
        have height := genesis.2.1
        apply List.eq_nil_of_length_eq_zero
        omega
      simpa [losses, empty] using law
  | snoc e prior parent step ih =>
      have earlier := ih
      have issued := (e.ledger step).2.1
      have reserve := step.stored_nsm_delta
      have prof := step.nsm_installation.1
      have height := step.nsm_installation.2.1
      rw [parent] at issued reserve prof height
      rw [prof, height, scheduled_next]
      simp only [losses, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Int.add_zero] at earlier ⊢
      omega

/-- The normalized inclusive schedule, zero opening loss, and conservation
refer to the same genesis-derived checked occurrence sequence. -/
theorem Trace.modeled_inclusive_conservation {g s : State} {xs : List Entry}
    (t : Trace g xs s) (origin : Origin g) :
    let opening := scheduledTotal (sourceBlockSubsidy g.profile.consensus) g.height -
      (trackedLedgerValue g + g.nsmValueBalance)
    (opening :: losses xs).length = s.height + 1 ∧
    trackedLedgerValue s + s.nsmValueBalance =
      inclusiveSchedule (modeledIssuance s.profile.consensus) s.height +
        storedNsmSeedCredit s.profile.consensus s.height - (opening :: losses xs).sum := by
  obtain ⟨len, sum⟩ := genesis_inclusive origin t
  exact ⟨len, by rw [sum, modeled_inclusive_schedule]; exact t.conservation origin⟩

theorem SourceTrace.trace {p : HistoricalPrimitives} {start finish : State} {xs : List Entry}
    (t : SourceTrace p start xs finish) : Trace start xs finish := by
  induction t with
  | genesis => exact Trace.nil _
  | snoc e prior parent projection step meanings ih => exact Trace.snoc e ih parent step

/-- Every retained occurrence retains its own original projection and native meanings. -/
theorem SourceTrace.original {p : HistoricalPrimitives} {start finish : State} {xs : List Entry}
    (t : SourceTrace p start xs finish) (e : Entry) (member : e ∈ xs) :
    FaithfulBlockProjection p e.raw e.block ∧
      SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after ∧
      ExactNativeMeanings p (nextNativeContext e.raw e.before e.block e.prepared.era)
        e.prepared e.prepared.jobs e.receipts := by
  induction t with
  | genesis => simp at member
  | snoc entry prior parent projection step meanings ih =>
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact ih member
      · exact ⟨projection, step, meanings⟩

theorem SourceTrace.origin {p : HistoricalPrimitives} {start finish : State} {xs : List Entry}
    (t : SourceTrace p start xs finish) : Origin start := by
  induction t with
  | genesis raw profile block receipt state origin projection provider => exact ⟨profile, block, origin⟩
  | snoc _ _ _ _ _ _ ih => exact ih

theorem SourceTrace.height {p : HistoricalPrimitives} {start finish : State} {xs : List Entry}
    (t : SourceTrace p start xs finish) : finish.height = xs.length := by
  obtain ⟨_, _, genesis⟩ := t.origin
  have height := t.trace.length
  simpa [genesis.2.1] using height

theorem SourceTrace.conservation {p : HistoricalPrimitives} {start finish : State} {xs : List Entry}
    (t : SourceTrace p start xs finish) :
    trackedLedgerValue finish + finish.nsmValueBalance =
      scheduledTotal (sourceBlockSubsidy finish.profile.consensus) finish.height +
        storedNsmSeedCredit finish.profile.consensus finish.height - (losses xs).sum :=
  t.trace.conservation t.origin

theorem SourceTrace.accepted {p : HistoricalPrimitives} {start finish : State} {xs : List Entry}
    (t : SourceTrace p start xs finish) : SourceAcceptedHistory p finish := by
  induction t with
  | genesis raw profile block receipt state origin projection provider =>
      exact .genesis raw profile block receipt state origin projection provider
  | snoc e prior parent projection step meanings ih =>
      cases parent
      exact .step e.raw e.before e.block e.receivedAt e.receipts e.after ih
        ⟨projection, e.prepared, step, meanings⟩

/-- NU6-and-later extension preserves the exact accumulated total. -/
theorem Trace.nu6_constant {a b c : State} {xs ys : List Entry}
    (pre : Trace a xs b) (suffix : Trace b ys c)
    (active : sourceActiveAt b.profile.consensus.activations.nu6 (b.height + 1) = true) :
    (losses (xs ++ ys)).sum = (losses xs).sum := by
  rw [Trace.sum_append pre suffix, suffix.sum_zero active, Int.add_zero]

theorem SourceAcceptedHistory.sourceTrace {p : HistoricalPrimitives} {finish : State}
    (h : SourceAcceptedHistory p finish) : ∃ start xs, SourceTrace p start xs finish := by
  induction h with
  | genesis raw profile block receipt state origin projection provider =>
      exact ⟨state, [], .genesis raw profile block receipt state origin projection provider⟩
  | step raw before block receivedAt receipts after history transition ih =>
      obtain ⟨start, xs, trace⟩ := ih
      obtain ⟨projection, prepared, step, meanings⟩ := transition
      let e : Entry := ⟨raw, receivedAt, before, block, prepared, receipts, after⟩
      exact ⟨start, xs ++ [e], .snoc e trace rfl projection step meanings⟩

/-- Endpoint acceptance is equivalent to existence of an indexed trace. The
indexed witness itself retains occurrences, not merely their hashes. -/
theorem sourceAccepted_iff_sourceTrace (p : HistoricalPrimitives) (finish : State) :
    SourceAcceptedHistory p finish ↔ ∃ start xs, SourceTrace p start xs finish := by
  constructor
  · exact SourceAcceptedHistory.sourceTrace
  · rintro ⟨_, _, trace⟩
    exact trace.accepted

end Zcash.Chain.Historical.Seed
