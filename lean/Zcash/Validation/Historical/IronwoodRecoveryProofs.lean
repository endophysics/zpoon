module

public import Zcash.Validation.Historical.IronwoodRecoveryExec
public import Zcash.Pools.Orchard.Recovery.ReplayProofs

@[expose] public section

namespace Zcash.Validation.Historical.IronwoodRecovery

open Zcash.Primitives.Historical Zcash.Pools.Orchard Zcash.Types Zcash.Upgrades.Historical

theorem checkRows_sound {p : Recovery.Primitives} {raw : ByteArray} {digest : Hash32}
    {branch start : Nat} {actions : List WireV5.Action.View} {traces : List Recovery.Trace}
    {outputs : List RecoveredOutput} (truth : ∀ t ∈ traces, Recovery.Truthful p t.calls)
    (ok : checkRows raw digest branch start actions traces outputs = .ok ()) :
    traces.length = actions.length ∧ outputs.length = actions.length ∧
      ∀ {i : Nat} {a}, actions[i]? = some a →
        ∃ t o n, traces[i]? = some t ∧ outputs[i]? = some o ∧ Entry p raw digest branch (start + i) a t o n := by
  induction actions generalizing start traces outputs with
  | nil => cases traces <;> cases outputs <;> simp [checkRows] at ok ⊢
  | cons a actions ih =>
    cases traces with
    | nil => cases outputs <;> simp [checkRows] at ok
    | cons t traces =>
      cases outputs with
      | nil => simp [checkRows] at ok
      | cons o outputs =>
        rw [checkRows] at ok
        split at ok
        · next bound =>
          cases ran : Recovery.check (a.materialize raw) t.calls with
          | error e => simp [ran] at ok
          | ok n =>
            rw [ran] at ok
            simp only at ok
            split at ok
            · contradiction
            · next sdk =>
              split at ok
              · contradiction
              · next summary =>
                obtain ⟨lenT, lenO, atIndex⟩ := ih (fun u mem => truth u (List.mem_cons_of_mem _ mem)) ok
                refine ⟨by simp [lenT], by simp [lenO], ?_⟩
                intro i act found
                cases i with
                | zero =>
                  have eq : a = act := Option.some.inj found
                  subst act
                  obtain ⟨block, epoch, ordinal, bytes⟩ := bound
                  exact ⟨t, o, n, rfl, rfl, block, epoch, ordinal, bytes,
                    Recovery.check_sound (truth t (by simp)) ran, Decidable.not_not.mp sdk,
                    Decidable.not_not.mp summary⟩
                | succ i =>
                  obtain ⟨u, v, note, atU, atV, entry⟩ := atIndex (i := i) found
                  exact ⟨u, v, note, atU, atV, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using entry⟩
        · contradiction

theorem selected_some {projection : MixedBlockProjection.Projection} {v : Zcash.Transaction.V6.View} :
    selected projection = some v ↔
      projection.view.transactions.head? = some (.v6 v) ∧ v.ironwood.actions ≠ [] := by
  unfold selected
  cases projection.view.transactions.head? with
  | none => simp
  | some tx =>
    cases tx <;> simp
    constructor
    · rintro ⟨nonempty, rfl⟩
      exact ⟨rfl, nonempty⟩
    · rintro ⟨rfl, nonempty⟩
      exact ⟨nonempty, rfl⟩

/-- The gate cannot ignore a suffix or return a projection from another job. -/
theorem present {p : Recovery.Primitives} {projection : MixedBlockProjection.Projection}
    {prepared : Prepared} {receipts : List Receipt} {outputs : List RecoveredOutput}
    {v : Zcash.Transaction.V6.View} (truth : Truthful p receipts)
    (ok : check projection prepared receipts outputs = .ok ()) (active : selected projection = some v) :
    prepared.era.hasIronwood = true ∧ v.branchId.toNat = branchId prepared.era ∧
      ∃ r : Receipt, jobs prepared = [r.job] ∧ responses receipts = [r] ∧
        r.job = expected prepared ∧ r.ok = true ∧ r.recoveredOutputs = outputs ∧
        Inventory p v prepared.block.rawSha256 r.ironwoodRecovery outputs := by
  unfold check at ok
  rw [active] at ok
  split at ok
  · contradiction
  · cases replies : responses receipts with
    | nil => simp [replies] at ok
    | cons r rs =>
      cases rs with
      | cons s rest => simp [replies] at ok
      | nil =>
        rw [replies] at ok
        simp only at ok
        split at ok
        · next bound =>
          obtain ⟨era, branch, scheduled, same, success, summary⟩ := bound
          have mem : r ∈ receipts := (List.mem_filter.mp (show r ∈ responses receipts by simp [replies])).1
          have kind : r.job.kind = .ironwoodCoinbaseRecovery := by rw [same]; rfl
          obtain ⟨traceCount, outputCount, aligned⟩ := checkRows_sound (truth r mem kind) ok
          exact ⟨era, branch, r, scheduled, rfl, same, success, summary, traceCount, outputCount,
            fun {i a} found => by simpa only [Nat.zero_add] using aligned found⟩
        · contradiction

theorem absent {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {receipts : List Receipt} {outputs : List RecoveredOutput}
    (ok : check projection prepared receipts outputs = .ok ()) (empty : selected projection = none) :
    jobs prepared = [] ∧ responses receipts = [] ∧ outputs = [] := by
  simp only [check, empty] at ok
  split at ok
  · contradiction
  · split at ok <;> first | assumption | contradiction

end Zcash.Validation.Historical.IronwoodRecovery
