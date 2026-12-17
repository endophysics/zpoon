module

public import Std.Data.TreeMap.Lemmas
public import Zcash.Accounting.Amount
public import Zcash.Accounting.Seeded
public import Zcash.Pools.Transparent.Types

@[expose] public section

namespace Zcash.Pools.Transparent

open Zcash.Types
open Zcash.Accounting.Seeded (RegtestSubsidy)

/-- The ordered footprint used while executing one candidate block.  It contains
only the explicitly supplied rows, including explicit absence witnesses. -/
abbrev UtxoTable := Std.TreeMap Nat ReadEntry

/-- Canonical serialisation order for a table is the order of its natural-number keys. -/
def tableEntries (table : UtxoTable) : List ReadEntry :=
  table.toList.map (fun entry => entry.2)

/-- Extensional equality for the persistent footprint map, deliberately stated
in terms of observable lookups rather than tree representation. -/
def TableLookupEquivalent (left right : UtxoTable) : Prop :=
  ∀ key, left.get? key = right.get? key

/-- Distinctness is on the full, injective outpoint key, rather than on a host hash. -/
def DistinctEntryKeys (entries : List ReadEntry) : Prop :=
  entries.Pairwise (fun left right => left.point.key ≠ right.point.key)

/-- The row list emitted by a tree map is ordered by its map key. -/
def CanonicalEntryOrder (entries : List ReadEntry) : Prop :=
  entries.Pairwise (fun left right => left.point.key < right.point.key)

/-- A retained UTXO has an origin meaningful for the supplied immutable parent. -/
def ValidUtxoOrigin (parent : ParentId) (utxo : Utxo) : Prop :=
  Zcash.Accounting.ValidAmount false utxo.output.value ∧
    0 < utxo.height.toNat ∧
      utxo.height.toNat ≤ parent.height.toNat ∧
        utxo.height.toNat ≤ maxHeight

/-- The trusted storage footprint is a finite, explicit view, never a claimed complete UTXO set. -/
def SnapshotFootprint (snapshot : Snapshot) : Prop :=
  snapshot.identity.network.toNat = 2 ∧
    snapshot.identity.height.toNat ≤ maxHeight ∧
      DistinctEntryKeys snapshot.entries ∧
        ∀ entry ∈ snapshot.entries,
          match entry.value with
          | none => True
          | some utxo => ValidUtxoOrigin snapshot.identity utxo

/-- The exact null prevout shape required for the candidate's first transaction. -/
def NullOutPoint (point : OutPoint) : Prop := point.isNull = true

/-- A coinbase has exactly one null input and encodes this candidate height in that input. -/
def ExactCoinbase (height : UInt32) (transaction : Transaction) : Prop :=
  match transaction.inputs with
  | [input] => NullOutPoint input.point ∧ input.coinbaseHeight = some height
  | _ => False

/-- Later transparent inputs cannot be coinbase sentinels or carry a height encoding. -/
def OrdinaryInput (input : TxInput) : Prop :=
  input.point.isNull = false ∧ input.coinbaseHeight = none

/-- The configured transparent projection permits only fully transparent transactions. -/
def TransparentOnly (transaction : Transaction) : Prop :=
  transaction.sproutCount = 0 ∧ transaction.saplingSpendCount = 0 ∧
    transaction.saplingOutputCount = 0 ∧ transaction.orchardActionCount = 0 ∧
      transaction.ironwoodActionCount = 0 ∧ transaction.saplingBalance = 0 ∧
        transaction.orchardBalance = 0 ∧ transaction.ironwoodBalance = 0

/-- At the pinned Sapling-or-later context, a transparent-only transaction must
carry both an input and an output. -/
def NonemptyTransparentFlow (transaction : Transaction) : Prop :=
  transaction.inputs ≠ [] ∧ transaction.outputs ≠ []

/-- Lock-time finality at the fixed NU5 context. -/
def LockTimeFinal (height blockTime : UInt32) (transaction : Transaction) : Prop :=
  transaction.lockTime = 0 ∨
    (∀ input ∈ transaction.inputs, input.sequence = 0xffffffff) ∨
      (transaction.lockTime.toNat < 500000000 ∧
        transaction.lockTime.toNat < height.toNat) ∨
        (500000000 ≤ transaction.lockTime.toNat ∧
          transaction.lockTime.toNat < blockTime.toNat)

/-- The selected configured-regtest context is NU5 from height one onward. -/
def PinnedNu5Timing (height blockTime : UInt32) (coinbase : Bool)
    (transaction : Transaction) : Prop :=
  (transaction.version.toNat = 4 ∨ transaction.version.toNat = 5) ∧
    (transaction.version.toNat = 4 ∨ transaction.branch = 0xc2d6d0b4) ∧
      LockTimeFinal height blockTime transaction ∧
        (if coinbase then transaction.expiry = height
         else transaction.expiry = 0 ∨
           (height.toNat ≤ transaction.expiry.toNat ∧ transaction.expiry.toNat ≤ 499999999))

/-- The resolved transparent-domain maturity rule.  Deployment selectors map
wire packages to this value outside the transparent domain. -/
structure MaturityPolicy where
  coinbaseMaturity : UInt32 → Nat

/-- Source compatibility has a bounded-height precondition before the resolved
maturity rule's addition. -/
def CoinbaseSpendInSourceDomain (policy : MaturityPolicy) (height : UInt32) (utxo : Utxo) : Prop :=
  utxo.height.toNat + policy.coinbaseMaturity height ≤ maxHeight

/-- Mathematical coinbase-spend rule for the declared public/regtest helper
domain under an already-resolved transparent maturity policy. -/
def CoinbaseSpendAccepted (network : UInt8) (policy : MaturityPolicy) (height : UInt32)
    (utxo : Utxo) (hasTransparentOutputs : Bool) : Prop :=
  (network.toNat = 0 ∨ network.toNat = 1 ∨ network.toNat = 2) ∧
    (¬ utxo.coinbase ∨
      (CoinbaseSpendInSourceDomain policy height utxo ∧
        utxo.height.toNat + policy.coinbaseMaturity height ≤ height.toNat ∧
          (network.toNat = 2 ∨ hasTransparentOutputs = false)))

/-- Swap a journal edge without discarding the exact outpoint identity. -/
def Change.inverse (change : Change) : Change :=
  { point := change.point, before := change.after, after := change.before }

/-- Undo is the reverse execution order with every edge direction reversed. -/
def reverseChanges (changes : List Change) : List Change :=
  changes.reverse.map Change.inverse

/-- One extensional journal step rewrites exactly one explicit footprint row. -/
def JournalStep (before after : List ReadEntry) (change : Change) : Prop :=
  ∃ initialRows entry suffix,
    before = initialRows ++ entry :: suffix ∧
      entry.point = change.point ∧ entry.value = change.before ∧
        after = initialRows ++ { point := change.point, value := change.after } :: suffix

/-- Sequential journal interpretation over explicit footprint rows. -/
inductive JournalApplies : List ReadEntry → List Change → List ReadEntry → Prop where
  | nil (entries : List ReadEntry) : JournalApplies entries [] entries
  | cons {before middle after : List ReadEntry} {change : Change} {changes : List Change} :
      JournalStep before middle change → JournalApplies middle changes after →
        JournalApplies before (change :: changes) after

/-- A tree-table journal edge is defined by an extensional lookup and one persistent insert. -/
def TableJournalStep (before after : UtxoTable) (change : Change) : Prop :=
  ∃ entry, before.get? change.point.key = some entry ∧
    entry.point = change.point ∧ entry.value = change.before ∧
      after = before.insert change.point.key
        { point := change.point, value := change.after }

/-- Ordered execution relation directly over the persistent footprint map. -/
inductive TableJournalApplies : UtxoTable → List Change → UtxoTable → Prop where
  | nil (table : UtxoTable) : TableJournalApplies table [] table
  | cons {before middle after : UtxoTable} {change : Change} {changes : List Change} :
      TableJournalStep before middle change → TableJournalApplies middle changes after →
        TableJournalApplies before (change :: changes) after

/-- Independent checked-prefix meaning of an ordered list of nonnegative outputs. -/
def OutputPrefixTotal : Int → List Output → Int → Prop
  | accumulator, [], total =>
      Zcash.Accounting.ValidAmount false accumulator ∧ total = accumulator
  | accumulator, output :: remaining, total =>
      Zcash.Accounting.ValidAmount false accumulator ∧
        Zcash.Accounting.ValidAmount false output.value ∧
          Zcash.Accounting.ValidAmount false (accumulator + output.value) ∧
            OutputPrefixTotal (accumulator + output.value) remaining total

/-- Contexts are complete when there is one ordered previous-output vector for
every ordinary transaction and every transparent input position. -/
def ContextsCompleteFrom : Nat → List Transaction → List SpendContext → Prop
  | _index, [], [] => True
  | index, transaction :: transactions, context :: contexts =>
      index ≤ 4294967295 ∧ context.txIndex = UInt32.ofNat index ∧
        context.previousOutputs.length = transaction.inputs.length ∧
          ContextsCompleteFrom (index + 1) transactions contexts
  | _, _, _ => False

/-- The context portion of a prepared state, separated from independently
readable block-layout and snapshot facts. -/
def PreparedContextsComplete (block : Block) (contexts : List SpendContext) : Prop :=
  match block.transactions with
  | [] => False
  | _ :: ordinary => ContextsCompleteFrom 1 ordinary contexts

/-- Layout, timing, transparent projection, and context coverage for one block. -/
def BlockPreparationEnvelope (height : UInt32) (block : Block)
    (contexts : List SpendContext) : Prop :=
  match block.transactions with
  | [] => False
  | first :: later =>
      ExactCoinbase height first ∧ TransparentOnly first ∧
        NonemptyTransparentFlow first ∧ PinnedNu5Timing height block.time true first ∧
          (∀ transaction ∈ later,
            TransparentOnly transaction ∧ NonemptyTransparentFlow transaction ∧
              PinnedNu5Timing height block.time false transaction ∧
                ∀ input ∈ transaction.inputs, OrdinaryInput input) ∧
            ContextsCompleteFrom 1 later contexts

/-- A successful state preparation reports values anchored in the same parent and candidate. -/
def StatePreparedConsistent (input : PreparationInput) (prepared : StatePrepared) : Prop :=
  prepared.height.toNat = input.snapshot.identity.height.toNat + 1 ∧
    prepared.height.toNat ≤ maxHeight ∧
      prepared.subsidy = RegtestSubsidy prepared.height ∧
        0 ≤ prepared.fees ∧
          Zcash.Accounting.ValidAmount false prepared.fees

/-- The actual public-preparation envelope: parent binding, declared profile
domain, parent-derived values, and exhaustive ordinary-input contexts under a
resolved maturity policy.  The finer snapshot and block-form predicates above
remain independent readable facts about the corresponding guards. -/
def PreparationEnvelope (_policy : MaturityPolicy) (input : PreparationInput)
    (prepared : StatePrepared) : Prop :=
  input.snapshot.identity.network.toNat = 2 ∧
    input.block.parentHash = input.snapshot.identity.blockHash ∧
      input.snapshot.identity.height.toNat < maxHeight ∧
        PreparedContextsComplete input.block prepared.contexts ∧
          StatePreparedConsistent input prepared
end Zcash.Pools.Transparent
