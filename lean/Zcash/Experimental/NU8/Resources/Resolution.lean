module

public import Zcash.Experimental.NU8.Resources.Capacity

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.ResolutionCost
open Acceptance Zcash.Primitives.Blake2b256 Zcash.Transaction.Digest.V7
open Zcash.Network.Historical Zcash.Accounting.PoolEffects

/-- The conservative workspace for a read is determined before hashing.
For old source the only frame guard is the size of the original occurrence.
For modern source the workspace also covers all root literals and edges. -/
def scratch (x : Coins.Occurrence) (f : Coins.Frame) : Nat :=
  max x.source.remaining (match f.body with
    | .old _ => 0
    | .modern v _ => Capacity.planSpace (Build.plan (fields v) none))

/-- The old source relation's extent guard is instantiated reflexively here,
not with the capacity we set out to justify. No Ready/Allowed/Fits or valid
response premise is required for the V7 branch. -/
def Read (p : Coins.Parameters) (x : Coins.Occurrence) (f : Coins.Frame) : Prop :=
  scratch x f ≤ 2000000 ∧
  (Coins.OriginalOld {p with budget := x.source.remaining} x f ∨
    ∃ view result, Coins.modernFrameAt x.source = true ∧ Source x.source view ∧
      Agrees (some p.epoch) view.envelope.header.branch ∧
      Digests Model.hash (fields view) none result ∧
      result = purePlan Model.hash (Coins.rootsQuery p x).scope (Meaning.plan (fields view) none) ∧
      f = ⟨x,Coins.digestPoint result.txid,.modern view result⟩)

theorem original {p x f} (h : Read p x f) (room : 2000000 ≤ p.budget) : Coins.Original p x f := by
  obtain ⟨space,old | modern⟩ := h
  · have size := Nat.le_trans (Nat.max_le.mp space).1 room
    left
    cases old with
    | v5 v id marker _ selection epoch branch source => exact .v5 v id marker size selection epoch branch source
    | v6 v id marker _ selection epoch branch earlier source =>
      exact .v6 v id marker size selection epoch branch earlier source
  · obtain ⟨v,result,marker,source,branch,msg,meaning,rfl⟩ := modern
    change max x.source.remaining (Capacity.planSpace (Build.plan (fields v) none)) ≤ 2000000 at space
    obtain ⟨size,arena⟩ := Nat.max_le.mp space
    have bound := Capacity.plan_enough (Build.plan (fields v) none) p.budget
      (Nat.le_min.mpr ⟨Nat.le_trans arena room,Nat.le_trans arena (by decide)⟩)
    rw [Build.to_source] at bound
    right
    exact ⟨⟨Coins.rootsQuery p x,v,none,result⟩,marker,
      ⟨rfl,⟨source,Wire.V7.allowed source (Nat.le_trans size room),branch,rfl,bound⟩,msg,meaning⟩,rfl⟩

/-- The contexts are indexed by actual sites, selection, occurrence, and
both resolved coin vectors. A matching TxID is not a cache key. -/
def Signing (p : Coins.Parameters) (r : Coins.Resolved) (s : Option Computed) : Prop :=
  match r.frame.body with
  | .old _ => s = none
  | .modern v roots =>
    Agrees (some p.epoch) v.envelope.header.branch ∧
    ∃ rows, Eligible v r.frame.request.ordinal (Coins.signingCoins r) r.frame.request.selection rows ∧
      Capacity.planSpace (Build.plan (fields v) (some (Coins.signingCoins r, rows))) ≤ 2000000 ∧
      s = some ⟨Coins.signingQuery p r, v, some (Coins.signingCoins r, rows),
        Coins.cachedMeaning (Coins.signingQuery p r).scope roots (Build.sign (Coins.signingCoins r) rows)⟩

theorem signed {p r s} (h : Signing p r s) (room : 2000000 ≤ p.budget) : Coins.Signed p r s := by
  unfold Signing at h
  unfold Coins.Signed
  cases e : r.frame.body with
  | old => rw [e] at h; exact h
  | modern v roots =>
    rw [e] at h
    obtain ⟨branch,rows,sites,space,result⟩ := h
    exact ⟨branch,rows,sites,Capacity.plan_enough _ _
      (Nat.le_min.mpr ⟨Nat.le_trans space room,Nat.le_trans space (by decide)⟩),result⟩

private theorem walk {co h p parent i seen t xs rows u}
    (w : Coins.Walk co h (Read p) parent i seen t xs rows u) (room : 2000000 ≤ p.budget) :
    Coins.Walk co h (Coins.Original p) parent i seen t xs rows u := by
  induction w with
  | nil => exact .nil
  | cons a b c d e f g h j k _ ih => exact .cons a (original b room) c d e f g h j k ih

inductive Sites (p : Coins.Parameters) : List Coins.Resolved → List (Option Computed) → Prop where
  | nil : Sites p [] []
  | cons : Signing p r s → Sites p rs ss → Sites p (r :: rs) (s :: ss)

private theorem signedRows {p rs ss} (h : Sites p rs ss) (room : 2000000 ≤ p.budget) :
    Coins.SignedRows p rs ss := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (signed a room) ih

def Component (p : Profile) (q : Coins.Request) (out : Coins.Proposal) : Prop :=
  let base := q.parent.economics
  Zip219.Context p base.cut.candidate true ∧ Fees.Selected p base.cut ∧
  q.funding = .feesAndFields out.economics.funding ∧ out.economics.funding.cut = base.cut ∧
  (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) ∧
  ∃ t, Coins.Imported p.consensus base.cut q.parent.entries t ∧
    Coins.Walk p.consensus base.cut.height (Read q.parameters) (Coins.retainedIds q.parent)
      0 ∅ t q.transactions out.rows out.inventory ∧
    Sites q.parameters out.rows out.signatures ∧
    Coins.Assessed p base out.economics.funding out.rows out.economics

private theorem component {p q out} (h : Component p q out) (room : 2000000 ≤ q.parameters.budget) :
    Coins.Component p q out := by
  obtain ⟨ctx,sel,funding,cut,range,t,loaded,w,sigs,assessed⟩ := h
  exact ⟨ctx,sel,funding,cut,range,t,loaded,walk w room,signedRows sigs room,assessed⟩

inductive Rows (p : Coins.Parameters) : Nat → List Block.Row → Prop where
  | nil (i) : Rows p i []
  | cons (i r rs f) (capable : Block.Resolver.capable r = true)
      (ordinal : r.ordinal = i) (source : Read p (Block.Resolver.occurrence r) f)
      (identity : f.txid = r.txid) (roots : Block.Resolver.sameRoots r f = true)
      (tail : Rows p (i + 1) rs) : Rows p i (r :: rs)

private theorem rows {p i rs} (h : Rows p i rs) (room : 2000000 ≤ p.budget) : ResolutionRows p i rs := by
  induction h with
  | nil => exact .nil _
  | cons i r rs f a b src c d _ ih => exact .cons i r rs f a b (original src room) c d ih

structure SourceResolution (q : Acceptance.Scope) (flight : Policy.Flight) (b : Block.Result)
    (proposal : Coins.Proposal) : Prop where
  schedule : Economics.Schedule q.before (resolutionSchedule q)
  profile : flight.context.profile = q.before.profile
  mode : flight.context.block.mode = .historyAuthorization
  parent : q.before.parent.economics.cut = flight.context.block.cut
  headerParent : b.view.header.parentHash.toWireBytes = flight.context.block.cut.parentId
  distinct : (b.rows.map Block.Row.txid).Nodup
  inventory : Rows (resolutionRequest q flight b).parameters 0 b.rows
  epoch : (resolutionRequest q flight b).parameters.epoch = Zcash.Network.NU8.branchId.toNat
  registered : Authorization.Registered
  coins : Component flight.context.profile (Authorization.normalize (resolutionRequest q flight b)) proposal

theorem SourceResolution.complete {q f b p} (h : SourceResolution q f b p)
    (room : 2000000 ≤ q.input.budget) (checked : Block.Checked) : Resolution q f b checked p :=
  ⟨h.schedule,h.profile,h.mode,h.parent,h.headerParent,h.distinct,rows h.inventory room,h.epoch,
    h.registered,component h.coins room⟩

end Zcash.Experimental.NU8.Resources.ResolutionCost
