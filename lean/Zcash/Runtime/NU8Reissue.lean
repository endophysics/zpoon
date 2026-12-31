module

public import Zcash.Experimental.NU8.Acceptance.SourceHistory

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance ShieldedState
open Zcash.Validation.Historical

/-- The state-bearing fields of a checked source. There are deliberately no
block digest transcripts, resolved frames, signing observations or output
trees here. Each issued `Input` must still justify all of those at its own
job. The commitment occurrences also determine the MMR activity counts. -/
structure ModernSource where
  blockId : Zcash.Types.Hash32
  fingerprint : Zcash.Types.Hash32
  view : Block.Wire.View
  header : HeaderRecord
  inventory : Coins.Table
  balances : Fees.Balances
  change : Fees.Reserve
  fresh : Triple HashSet
  rows : List Events

def coordinates (i : SourceHistory.Input) : ModernSource :=
  ⟨i.block.headerId,i.block.fingerprint,i.block.view,i.header,i.proposal.inventory,
    i.proposal.economics.after,i.proposal.economics.change,i.fresh,i.proposal.rows.map events⟩

/-- Reissue a real V7 digest projection and its corresponding resolved row.
The V7 request plan, the signing transcripts and the resolved economic rows
are allowed to vary. This is a projection lemma, not authorization at either
job; `SourceHistory.Facts` is still checked separately for each issue. -/
def issueV7 (base : SourceHistory.Input) (m : Meaning) (item : Zcash.Transaction.V7.Envelope.View)
    (joined : Zcash.Transaction.Digest.V7.Joined) (plan : Zcash.Transaction.Digest.V7.Plan)
    (occurrence : Coins.Occurrence) (spent : List Coins.Coin) (job : Nat)
    (signatures : List (Option Zcash.Transaction.Digest.V7.Computed)) (economic : List Coins.EconomicRow) :
    SourceHistory.Input :=
  let row := Block.project m.sha Zcash.Primitives.Blake2b256.Model.hash job
    (.v7 item joined plan,occurrence.ordinal)
  let observation := Zcash.Transaction.Digest.V7.purePlan Zcash.Primitives.Blake2b256.Model.hash
    ⟨job,occurrence.ordinal⟩ plan
  let coin : Coins.Resolved := ⟨⟨occurrence,row.txid,.modern joined observation⟩,spent⟩
  { base with
    block := {base.block with rows := [row]}
    proposal := { base.proposal with
      rows := [coin]
      signatures := signatures
      economics := {base.proposal.economics with rows := economic} } }

theorem coordinates_reissue (base m item joined plan occurrence spent g h first second fees fees') :
    coordinates (issueV7 base m item joined plan occurrence spent g first fees) =
      coordinates (issueV7 base m item joined plan occurrence spent h second fees') := by
  simp only [coordinates,issueV7,List.map_cons,List.map_nil,events,Coins.Frame.version,Coins.Frame.coinbase]

/-- Successful preparation determines the same leaf at identical metadata
and activity, even when the two checked blocks carry different observations. -/
private theorem same_cache {s} {b c : Block.Result} {rows roots left right}
    (id : b.headerId = c.headerId) (view : b.view = c.view)
    (one : History.construct s b rows roots = .ok left)
    (two : History.construct s c rows roots = .ok right) : left = right := by
  obtain ⟨p,f,checked,old,next⟩ := History.construct_stages one
  obtain ⟨q,g,checked',old',next'⟩ := History.construct_stages two
  obtain ⟨start,_,window,parent,leaf⟩ := History.prepare_info checked
  obtain ⟨start',_,window',parent',leaf'⟩ := History.prepare_info checked'
  have height := Option.some.inj (start.symm.trans start')
  rw [height] at window
  have epoch := Option.some.inj (window.symm.trans window')
  have previous := Option.some.inj (parent.symm.trans parent')
  have fields : History.fields s b rows roots = History.fields s c rows roots := by
    simp only [History.fields,id,view]
  rw [fields] at leaf
  have node := Except.ok.inj (leaf.symm.trans leaf')
  have prepared : p = q := by
    cases p; cases q
    simp only at height epoch previous node
    congr
  subst q
  cases Except.ok.inj (old.symm.trans old')
  exact Except.ok.inj (next.symm.trans next')

/-- Tree leaves are decoded from physical occurrences. The cache consumes
those same activities and roots, not job-sensitive digest observations. -/
theorem after_reissue {m s g h raw i j trees otherTrees mmr otherMmr}
    (same : coordinates i = coordinates j)
    (canonical : SourceHistory.Canonical m s g raw i trees mmr)
    (constructed : ConstructibleState m (scope s g raw) (i.fill trees mmr))
    (other : ConstructibleState m (scope s h raw) (j.fill otherTrees otherMmr)) :
    (i.fill trees mmr).after s = (j.fill otherTrees otherMmr).after s := by
  unfold coordinates at same
  obtain ⟨id,fp,view,header,inventory,balances,change,fresh,rows⟩ := ModernSource.mk.inj same
  obtain ⟨leaves,inputs,represented,bound,post⟩ := canonical.1
  have supplied : TreeLeafSource ((j.fill otherTrees otherMmr).view (scope s h raw)) inputs := by
    simp only [TreeLeafSource,Prescription.view,preparedView,SourceHistory.Input.retained,
      SourceHistory.Input.fill,rows] at bound ⊢
    exact bound
  have treesEq : trees = otherTrees := other.trees leaves inputs trees represented supplied post
  subst otherTrees
  obtain ⟨_,_,cache,_⟩ := constructed.history.complete_source represented.mmr
  obtain ⟨_,_,otherCache,_⟩ := other.history.complete_source represented.mmr
  change History.construct s i.block (i.proposal.rows.map events) (roots ((i.fill trees mmr).after s).pools) = .ok mmr at cache
  rw [rows] at cache
  have mmrEq : mmr = otherMmr := same_cache id view cache otherCache
  subst otherMmr
  simp only [SourceHistory.Input.fill,Prescription.after,id,fp,header,inventory,balances,change,fresh]

end Zcash.Runtime.NU8Capacity.Selection
