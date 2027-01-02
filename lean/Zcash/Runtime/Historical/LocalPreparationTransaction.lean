module

public import Zcash.Runtime.Historical.LocalDecisionDomainRules
import all Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Validation.Historical
open Zcash.Accounting.Historical
open Zcash.Pools.Orchard.Historical (Bundle Action SourceBundle SourceCanonicalProofLength
  validBundle_iff canonicalProofLengthValid_iff actionCount balance)
open Zcash.Transaction.Historical (Format expiryHeightInRange expired)

/-- Two distinct positions in the same source list carry the same entry. -/
def RepeatedEntry {α : Type} (entries : List α) : Prop :=
  ∃ (first second : Nat) (entry : α), first < second ∧
    entries[first]? = some entry ∧ entries[second]? = some entry

private theorem repeatedEntry_of_not_nodup {α : Type} {entries : List α}
    (failed : ¬ entries.Nodup) : RepeatedEntry entries := by
  classical
  rw [List.nodup_iff_getElem?_ne_getElem?] at failed
  push Not at failed
  obtain ⟨first, second, earlier, inside, same⟩ := failed
  have found := List.getElem?_eq_getElem (l := entries) inside
  exact ⟨first, second, entries[second], earlier, same.trans found, found⟩

private theorem RepeatedEntry.not_nodup {α : Type} {entries : List α}
    (repeated : RepeatedEntry entries) : ¬ entries.Nodup := by
  rintro unique
  obtain ⟨first, second, entry, earlier, left, right⟩ := repeated
  exact List.nodup_iff_getElem?_ne_getElem?.mp unique first second earlier
    (List.getElem?_eq_some_iff.mp right).1 (left.trans right.symm)

/-- Transaction-local nullifiers use the source's serialized lists, including
both nullifiers of each JoinSplit and nullifiers of disabled Actions. -/
inductive TransactionNullifierFault (orchard : Bool) (tx : Transaction) : Prop where
  | sprout (repeated : RepeatedEntry (tx.joinSplits.flatMap fun js =>
      [js.nullifiers.1, js.nullifiers.2]))
  | sapling (repeated : RepeatedEntry (tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier))
  | orchard (applicable : orchard = true) {bundle : Bundle} (present : tx.orchard = some bundle)
      (repeated : RepeatedEntry (bundle.actions.map Action.nullifier))
  | ironwood {bundle : Bundle} (present : tx.ironwood = some bundle)
      (repeated : RepeatedEntry (bundle.actions.map Action.nullifier))

/-- At the selected era, a local duplicate violates the source uniqueness
obligation, not the freshness obligation against the parent's pool. -/
theorem TransactionNullifierFault.not_source {era tx}
    (fault : TransactionNullifierFault era.hasOrchard tx) : ¬ SourceNullifierDomain era tx := by
  intro source
  cases fault with
  | sprout repeated => exact repeated.not_nodup source.1
  | sapling repeated => exact repeated.not_nodup source.2.1
  | orchard applicable present repeated =>
      exact source.2.2.1.elim (fun disabled => by simp [applicable] at disabled)
        (fun unique => repeated.not_nodup (unique _ present))
  | ironwood present repeated => exact repeated.not_nodup (source.2.2.2 _ present)

/-- Header and Sapling layout obligations for the actual policy fields. The
worker accepts a `Policy` directly, so these do not assume it was selected. -/
def SourcePolicyTransactionFormat (selected : Policy) (tx : Transaction) : Prop :=
  (match selected.format with
  | .legacy => tx.overwintered = false ∧ 0 < tx.version ∧ tx.version < 2147483648 ∧
      tx.versionGroupId = 0 ∧ tx.expiryHeight = 0
  | .overwinteredV3 => tx.overwintered = true ∧ tx.version = 3 ∧ tx.versionGroupId = 0x03c48270
  | .overwinteredV4 => tx.overwintered = true ∧ tx.version = 4 ∧ tx.versionGroupId = 0x892f2085
  | .nu5 => tx.overwintered = true ∧
      ((tx.version = 4 ∧ tx.versionGroupId = 0x892f2085) ∨
        (tx.version = 5 ∧ tx.versionGroupId = 0x26a7270a))
  | .nu6_3 => tx.overwintered = true ∧
      ((tx.version = 4 ∧ tx.versionGroupId = 0x892f2085) ∨
        (tx.version = 5 ∧ tx.versionGroupId = 0x26a7270a) ∨
        (tx.version = 6 ∧ tx.versionGroupId = 0xd884b698))
  | .nu7 => tx.overwintered = true ∧
      ((tx.version = 5 ∧ tx.versionGroupId = 0x26a7270a) ∨
        (tx.version = 6 ∧ tx.versionGroupId = 0xd884b698))) ∧
  (selected.sapling.active = true ∨
    (tx.saplingBalance = 0 ∧ tx.saplingSpends = [] ∧ tx.saplingCommitments = []))

def SourcePolicyExpiry (selected : Policy) (height : Nat) (tx : Transaction) : Prop :=
  if isCoinbase tx = true ∧ selected.orchard = true then tx.expiryHeight = height
  else (tx.overwintered = false ∨ tx.expiryHeight < 500_000_000) ∧
    (selected.format = .legacy ∨ isCoinbase tx = true ∨ tx.expiryHeight = 0 ∨ height ≤ tx.expiryHeight)

def SourceTransactionFinality (height time : Nat) (tx : Transaction) : Prop :=
  tx.lockTime = 0 ∨ (∀ input ∈ tx.inputs, input.sequence = 0xffffffff) ∨
    (if tx.lockTime < 500_000_000 then tx.lockTime < height else tx.lockTime < time)

/-- A reason-indexed failure of a specific source transaction obligation.
These are transaction-local rules, before any lookups in the parent state. -/
inductive TransactionFault (consensus : Consensus) (selected : Policy) (height time : Nat)
    (tx : Transaction) : RejectReason → Prop where
  | blockSize (failed : Zcash.Types.maxBlockBytes < tx.rawSize) : TransactionFault consensus selected height time tx .transactionShape
  | inputs (failed : ¬ SourceTransactionInputs tx) : TransactionFault consensus selected height time tx .transactionShape
  | outputs (failed : ¬ SourceTransactionOutputs tx) : TransactionFault consensus selected height time tx .transactionShape
  | format (failed : ¬ SourcePolicyTransactionFormat selected tx) : TransactionFault consensus selected height time tx .transactionVersion
  | branch (failed : ¬ SourceBranchAuthorization selected.era tx) : TransactionFault consensus selected height time tx .transactionVersion
  | formatSize (failed : selected.format.maxBytes < tx.rawSize) : TransactionFault consensus selected height time tx .transactionShape
  | outputMoney (output : Output) (member : output ∈ tx.outputs) (failed : ¬ SourceMoney consensus output.value) :
      TransactionFault consensus selected height time tx .amount
  | joinSplitMoney (joinSplit : Zcash.Pools.Sprout.JoinSplit) (member : joinSplit ∈ tx.joinSplits)
      (failed : ¬ SourceJoinSplitMoney consensus joinSplit) : TransactionFault consensus selected height time tx .amount
  | saplingBalance (failed : ¬ SourceSaplingBalance consensus tx) : TransactionFault consensus selected height time tx .amount
  | orchardBundle (failed : ¬ SourceBundle consensus.subsidy.maxMoney tx.orchard) : TransactionFault consensus selected height time tx .amount
  | ironwoodBundle (failed : ¬ SourceIronwoodBundle consensus tx) : TransactionFault consensus selected height time tx .amount
  | orchardCrossAddress (bundle : Bundle) (present : tx.orchard = some bundle) (enabled : bundle.enableCrossAddress = true) :
      TransactionFault consensus selected height time tx .transactionShape
  | orchardProofLength (applicable : selected.orchardCanonicalProofs = true)
      (failed : ¬ SourceCanonicalProofLength tx.orchard) : TransactionFault consensus selected height time tx .orchardProofLength
  | ironwoodProofLength (failed : ¬ SourceCanonicalProofLength tx.ironwood) : TransactionFault consensus selected height time tx .ironwoodProofLength
  | saplingCount (applicable : selected.orchard = true)
      (failed : 65536 ≤ tx.saplingSpends.length ∨ 65536 ≤ tx.saplingCommitments.length) :
      TransactionFault consensus selected height time tx .transactionShape
  | duplicateInput (repeated : RepeatedEntry (tx.inputs.map TxInput.point)) : TransactionFault consensus selected height time tx .duplicateInput
  | localNullifier (failed : TransactionNullifierFault selected.orchard tx) : TransactionFault consensus selected height time tx .duplicateNullifier
  | valueOut (failed : sourceValueOut consensus tx = none) : TransactionFault consensus selected height time tx .amount
  | shieldedIn (failed : sourceShieldedIn consensus tx = none) : TransactionFault consensus selected height time tx .amount
  | expiry (failed : ¬ SourcePolicyExpiry selected height tx) : TransactionFault consensus selected height time tx .timing
  | finality (failed : ¬ SourceTransactionFinality height time tx) : TransactionFault consensus selected height time tx .timing
  | sproutDeposit (joinSplit : Zcash.Pools.Sprout.JoinSplit) (member : joinSplit ∈ tx.joinSplits)
      (forbidden : selected.sprout.deposits = .forbidden) (failed : joinSplit.vpubOld ≠ 0) :
      TransactionFault consensus selected height time tx .amount
  | orchardForbidden (forbidden : selected.orchardForbidden = true) (failed : actionCount tx.orchard ≠ 0) :
      TransactionFault consensus selected height time tx .orchardRestricted
  | orchardNegative (first : Nat) (scheduled : consensus.activations.nu6_3 = some first) (active : first ≤ height)
      (failed : balance tx.orchard < 0) : TransactionFault consensus selected height time tx .orchardRestricted

/-- A `duplicateNullifier` at this stage always carries two source occurrences
in one pool, regardless of any retained nullifier tables. -/
theorem TransactionFault.duplicateNullifier {consensus selected height time tx}
    (fault : TransactionFault consensus selected height time tx .duplicateNullifier) :
    TransactionNullifierFault selected.orchard tx := by
  cases fault with
  | localNullifier failed => exact failed

local instance : LawfulBEq OutPoint where
  eq_of_beq := by
    intro left right same
    change instBEqOutPoint.beq left right = true at same
    cases left
    cases right
    simpa [instBEqOutPoint.beq] using same
  rfl := by
    intro point
    change instBEqOutPoint.beq point point = true
    cases point
    simp [instBEqOutPoint.beq]

private theorem noDuplicates_iff_nodup {α : Type} [BEq α] [LawfulBEq α] (entries : List α) :
    noDuplicates entries = true ↔ entries.Nodup := by
  induction entries with
  | nil => simp [noDuplicates]
  | cons entry rest ih => simp [noDuplicates, ih, List.nodup_cons]

private theorem uniqueNullifiers_failure {orchard : Bool} {tx : Transaction}
    (failed : uniqueNullifiers orchard tx ≠ true) : TransactionNullifierFault orchard tx := by
  by_cases sprout : (tx.joinSplits.flatMap fun js => [js.nullifiers.1, js.nullifiers.2]).Nodup
  · by_cases sapling : (tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier).Nodup
    · have pools : ¬ ((orchard = false ∨ ∀ bundle, tx.orchard = some bundle →
          (bundle.actions.map Action.nullifier).Nodup) ∧ (∀ bundle, tx.ironwood = some bundle →
          (bundle.actions.map Action.nullifier).Nodup)) := by
        intro ⟨orchardOk, ironwoodOk⟩
        apply failed
        simp only [uniqueNullifiers, Bool.and_eq_true, noDuplicates_iff_nodup, and_assoc]
        refine ⟨sprout, sapling, ?_, ?_⟩
        · rcases orchardOk with disabled | unique
          · simp [disabled]
          · cases atBundle : tx.orchard with
            | none => simp
            | some bundle => simp [noDuplicates_iff_nodup, unique bundle atBundle]
        · cases atBundle : tx.ironwood with
          | none => simp
          | some bundle => simp [noDuplicates_iff_nodup, ironwoodOk bundle atBundle]
      classical
      by_cases good : orchard = false ∨ ∀ bundle, tx.orchard = some bundle →
          (bundle.actions.map Action.nullifier).Nodup
      · have bad : ¬ ∀ bundle, tx.ironwood = some bundle → (bundle.actions.map Action.nullifier).Nodup :=
          fun unique => pools ⟨good, unique⟩
        push Not at bad
        obtain ⟨bundle, present, repeated⟩ := bad
        exact .ironwood present (repeatedEntry_of_not_nodup repeated)
      · push Not at good
        obtain ⟨active, bundle, present, repeated⟩ := good
        exact .orchard (by simpa using active) present (repeatedEntry_of_not_nodup repeated)
    · exact .sapling (repeatedEntry_of_not_nodup sapling)
  · exact .sprout (repeatedEntry_of_not_nodup sprout)

private theorem checkedAdd_matches_source (consensus : Consensus) (left right : Int) :
    checkedAdd consensus left right = sourceCheckedAdd consensus left right := by
  simp [checkedAdd, sourceCheckedAdd, moneyRange, Bool.and_assoc]

private theorem sumMoney_matches_source (consensus : Consensus) (values : List Int) :
    sumMoney consensus values = sourceSumMoney consensus values := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [sumMoney, sourceSumMoney, ih, checkedAdd_matches_source]

theorem preparationValueOut_eq (consensus : Consensus) (tx : Transaction) :
    transactionValueOut consensus tx = sourceValueOut consensus tx := by
  simp [transactionValueOut, sourceValueOut, outputValue, sumMoney_matches_source,
    checkedAdd_matches_source]; rfl

theorem preparationShieldedIn_eq (consensus : Consensus) (tx : Transaction) :
    transactionShieldedIn consensus tx = sourceShieldedIn consensus tx := by
  simp [transactionShieldedIn, sourceShieldedIn, sumMoney_matches_source,
    checkedAdd_matches_source]; rfl

private theorem require_bind_error (condition : Bool) (fault : RejectReason)
    (next : Except RejectReason Unit) (r : RejectReason) :
    (require condition fault >>= fun _ => next) = .error r ↔
      (condition ≠ true ∧ fault = r) ∨ (condition = true ∧ next = .error r) := by
  cases condition <;> simp [require, bind, Except.bind]

private theorem require_error (condition : Bool) (fault r : RejectReason) :
    require condition fault = .error r ↔ condition ≠ true ∧ fault = r := by
  cases condition <;> simp [require]

private theorem violation {condition : Bool} {source : Prop} (failed : condition ≠ true)
    (adequate : source → condition = true) : ¬ source := fun passed => failed (adequate passed)

private theorem all_failure {α : Type} {items : List α} {checked : α → Bool} {source : α → Prop}
    (failed : items.all checked ≠ true) (adequate : ∀ item, source item → checked item = true) :
    ∃ item ∈ items, ¬ source item := by
  classical
  by_contra! noFault
  exact failed (List.all_eq_true.mpr (fun item member => adequate item (noFault item member)))

set_option maxHeartbeats 800000 in
/-- Read back the source rule at the actual failed guard, before consulting
any accumulated ordinary-transaction state. -/
theorem transactionFault {consensus selected height time tx reason}
    (failed : transactionChecks consensus selected height time tx = .error reason) :
    TransactionFault consensus selected height time tx reason := by
  simp only [transactionChecks, orchardCrossAddressCheck, require_bind_error, require_error] at failed
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .blockSize (by simpa [transactionShape, Nat.not_le] using hit)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .inputs (violation hit (by simp [SourceTransactionInputs, shieldedInputs, or_assoc]))
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .outputs (violation hit (by simp [SourceTransactionOutputs, shieldedOutputs, or_assoc]))
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · refine .format (violation hit ?_)
    cases format : selected.format <;>
      simp [SourcePolicyTransactionFormat, validTransactionFormat, Format.acceptsVersion,
        format, and_assoc, or_assoc]
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .branch (violation hit (validBranch_iff_source selected.era tx).mpr)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .formatSize (by simpa [Nat.not_le] using hit)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · obtain ⟨output, member, bad⟩ := all_failure (source := fun out => SourceMoney consensus out.value) hit
      (fun out => by simp [SourceMoney, moneyRange])
    exact .outputMoney output member bad
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · obtain ⟨joinSplit, member, bad⟩ := all_failure (source := SourceJoinSplitMoney consensus) hit
      (fun js => by simp [SourceJoinSplitMoney, SourceMoney, Zcash.Pools.Sprout.validJoinSplit, and_assoc])
    exact .joinSplitMoney joinSplit member bad
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .saplingBalance (violation hit (by
      simp [SourceSaplingBalance, Zcash.Pools.Sapling.validBalance, and_assoc, or_assoc]))
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · classical
    by_cases orchard : SourceBundle consensus.subsidy.maxMoney tx.orchard
    · refine .ironwoodBundle (violation hit ?_)
      intro ironwood
      simp [(validBundle_iff _ _).mpr orchard, (validBundle_iff _ _).mpr ironwood]
    · exact .orchardBundle orchard
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · cases present : tx.orchard with
    | none => simp [present] at hit
    | some bundle => exact .orchardCrossAddress bundle present (by simpa [present] using hit)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · cases active : selected.orchardCanonicalProofs with
    | false => simp [active] at hit
    | true => exact .orchardProofLength active (violation (by simpa [active] using hit)
        (canonicalProofLengthValid_iff tx.orchard).mpr)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .ironwoodProofLength (violation hit (canonicalProofLengthValid_iff tx.ironwood).mpr)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · cases active : selected.orchard with
    | false => simp [active] at hit
    | true =>
      by_cases spending : tx.saplingSpends.length < 65536
      · exact .saplingCount active (.inr (by simpa [active, spending, Nat.not_lt] using hit))
      · exact .saplingCount active (.inl (Nat.le_of_not_gt spending))
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .duplicateInput (repeatedEntry_of_not_nodup (violation hit (noDuplicates_iff_nodup _).mpr))
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · exact .localNullifier (uniqueNullifiers_failure hit)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · rw [preparationValueOut_eq, preparationShieldedIn_eq] at hit
    cases paid : sourceValueOut consensus tx with
    | none => exact .valueOut paid
    | some value => exact .shieldedIn (by simpa [paid] using hit)
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · refine .expiry (violation hit ?_)
    cases format : selected.format <;> cases orchard : selected.orchard <;> cases cb : isCoinbase tx <;>
      simp [SourcePolicyExpiry, format, orchard, cb, Format.enforcesExpiry, expiryHeightInRange, expired]
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · refine .finality (violation hit ?_)
    change SourceTransactionFinality height time tx →
      (tx.lockTime = 0 || tx.inputs.all (fun input => input.sequence = 0xffffffff) ||
        if tx.lockTime < 500_000_000 then tx.lockTime < height else tx.lockTime < time) = true
    by_cases threshold : tx.lockTime < 500_000_000 <;>
      simp [SourceTransactionFinality, threshold, List.all_eq_true, or_assoc]
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · cases deposits : selected.sprout.deposits with
    | permitted => simp [Zcash.Pools.Sprout.DepositPolicy.accepts, deposits] at hit
    | forbidden =>
      simp only [Zcash.Pools.Sprout.DepositPolicy.accepts, deposits, ite_true] at hit
      obtain ⟨js, member, bad⟩ := all_failure (source := fun js => js.vpubOld = 0) hit (fun js => by simp)
      exact .sproutDeposit js member deposits bad
  rcases failed with ⟨hit, rfl⟩ | ⟨_, failed⟩
  · cases restricted : selected.orchardForbidden with
    | false => simp [restricted] at hit
    | true => exact .orchardForbidden restricted (by simpa [restricted] using hit)
  obtain ⟨hit, rfl⟩ := failed
  cases scheduled : consensus.activations.nu6_3 with
  | none => simp [activeAt, scheduled] at hit
  | some first =>
    by_cases reached : first ≤ height
    · exact .orchardNegative first scheduled reached (by simpa [activeAt, scheduled, reached, not_le] using hit)
    · simp [activeAt, scheduled, reached] at hit

end Zcash.Runtime.Historical.BranchProbe.LocalSource
