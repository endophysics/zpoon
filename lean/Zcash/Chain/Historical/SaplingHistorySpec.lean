module

public import Zcash.Validation.Historical.HistoryChainSpec
public import Zcash.Validation.Historical.SaplingTreeValidationSpec
public import Zcash.Validation.Historical.ShieldedInventory

@[expose] public section

namespace Zcash.Chain.Historical.SaplingHistory

open Zcash.Encoding.Fields Zcash.Types Zcash.Primitives.Historical Zcash.Network.Historical
open Zcash.Validation.Historical Zcash.Pools.Sapling
open SaplingTreeOccurrences ShieldedInventory
open CheckedHistory (AcceptedOccurrence)

def spendAnchorSpanV4 (span : Span) : Span := ⟨span.start + 32, span.start + 64⟩
def spendNullifierSpanV4 (span : Span) : Span := ⟨span.start + 64, span.start + 96⟩
def spendNullifierSpanModern (span : Span) : Span := ⟨span.start + 32, span.start + 64⟩

/-- A physical Spend is selected by its transaction and local Spend ordinal.
The modern cases retain the actual shared-anchor span, not a per-row copy. -/
def PhysicalSpendSite (raw : ByteArray) (view : Zcash.Block.Supported.View)
    (ordinal index : Nat) (spend : Spend) : Prop :=
  (∃ body row, view.transactions[ordinal]? = some (.v4 body) ∧
    body.spends[index]? = some row ∧ spend = ⟨row.anchor, row.nullifier⟩ ∧
    body.bytes = raw) ∨
  (∃ body row anchorSpan, view.transactions[ordinal]? = some (.v5 body) ∧
    body.sapling.spends[index]? = some row ∧
    body.sapling.anchor = some (spend.anchor, anchorSpan) ∧
    row.nullifier = spend.nullifier ∧ body.cursor.bytes = raw) ∨
  (∃ body row anchorSpan, view.transactions[ordinal]? = some (.v6 body) ∧
    body.sapling.spends[index]? = some row ∧
    body.sapling.anchor = some (spend.anchor, anchorSpan) ∧
    row.nullifier = spend.nullifier ∧ body.bytes = raw)

/-- Format-local original spans, with byte extraction for both fields. -/
def SpendBytes (raw : ByteArray) (view : Zcash.Block.Supported.View)
    (ordinal index : Nat) (spend : Spend) : Prop :=
  (∃ body row, view.transactions[ordinal]? = some (.v4 body) ∧
    body.spends[index]? = some row ∧ spend = ⟨row.anchor, row.nullifier⟩ ∧
    (spendAnchorSpanV4 row.span).ValidFor raw ∧
    (spendAnchorSpanV4 row.span).extract raw = spend.anchor.toWireBytes ∧
    (spendNullifierSpanV4 row.span).ValidFor raw ∧
    (spendNullifierSpanV4 row.span).extract raw = spend.nullifier.toWireBytes) ∨
  (∃ body row span, view.transactions[ordinal]? = some (.v5 body) ∧
    body.sapling.spends[index]? = some row ∧ body.sapling.anchor = some (spend.anchor, span) ∧
    row.nullifier = spend.nullifier ∧ span.ValidFor raw ∧ span.extract raw = spend.anchor.toWireBytes ∧
    (spendNullifierSpanModern row.span).ValidFor raw ∧
    (spendNullifierSpanModern row.span).extract raw = spend.nullifier.toWireBytes) ∨
  (∃ body row span, view.transactions[ordinal]? = some (.v6 body) ∧
    body.sapling.spends[index]? = some row ∧ body.sapling.anchor = some (spend.anchor, span) ∧
    row.nullifier = spend.nullifier ∧ span.ValidFor raw ∧ span.extract raw = spend.anchor.toWireBytes ∧
    (spendNullifierSpanModern row.span).ValidFor raw ∧
    (spendNullifierSpanModern row.span).extract raw = spend.nullifier.toWireBytes)

def SpendSite (raw : ByteArray) (view : Zcash.Block.Supported.View)
    (ordinal index : Nat) (spend : Spend) : Prop :=
  PhysicalSpendSite raw view ordinal index spend ∧ SpendBytes raw view ordinal index spend

/-- Original output occurrence, including the exact physical format and bytes. -/
def OutputSite (raw : ByteArray) (view : Zcash.Block.Supported.View)
    (ordinal index : Nat) (cmu : Hash32) : Prop :=
  ∃ format span, OriginalSite view ordinal index format span cmu ∧
    span.ValidFor raw ∧ span.extract raw = cmu.toWireBytes

/-- Independent source-ordered output and spend streams. -/
def commitments (blocks : List AcceptedOccurrence) : List Hash32 :=
  blocks.flatMap fun b => b.block.transactions.flatMap Transaction.saplingCommitments

def spends (blocks : List AcceptedOccurrence) : List Zcash.Pools.Sapling.Spend :=
  blocks.flatMap fun b => b.block.transactions.flatMap Transaction.saplingSpends

def nullifiers (blocks : List AcceptedOccurrence) : List Hash32 :=
  (spends blocks).map Zcash.Pools.Sapling.Spend.nullifier

/-- Completion registers every root, including inactive-era roots. -/
def anchorValues (profile : Profile) (blocks : List AcceptedOccurrence) : List Hash32 :=
  profile.consensus.genesis.emptySaplingRoot :: blocks.map (fun b => b.roots.sapling)

structure Inventory (blocks : List AcceptedOccurrence) (state : State) : Prop where
  nullifiers : Exact state.sapling.nullifiers (nullifiers blocks)
  unique : (SaplingHistory.nullifiers blocks).Nodup
  leafCount : state.sapling.current.leafCount = (commitments blocks).length
  anchors : Exact state.sapling.anchors (anchorValues state.profile blocks)

end Zcash.Chain.Historical.SaplingHistory

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Pools.Sapling.Statement (encodeBase)
open Zcash.Chain.Historical.SaplingHistory
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (TreeRepresents)

/-- A list of canonical field nodes in source order, not an inverse lookup
by root or a set of payloads. Representation includes the exact cache codec. -/
def SaplingTreeAt (p : Pedersen) (blocks : List AcceptedOccurrence) (state : State) : Prop :=
  ∃ leaves, leaves.map encodeBase = commitments blocks ∧ TreeRepresents p leaves state.sapling.current

end Zcash.Validation.Historical.UtxoProvenance
