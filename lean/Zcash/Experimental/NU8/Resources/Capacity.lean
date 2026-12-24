module

public import Zcash.Experimental.NU8.Resources.Wire
public import Zcash.Experimental.NU8.Acceptance.SourceHistory

@[expose] public section

namespace Zcash.Experimental.NU8.Resources

open Zcash.Encoding.Fields Zcash.Validation.Historical Zcash.Primitives Zcash.Commitments
open Zcash.Transaction Zcash.Experimental.NU8.Acceptance

/-!
The input is the original ordered syntactic interpretation, not the result of
preflight. `space` reserves all literal bytes plus one raw digest for every
child edge, simultaneously. This deliberately overestimates the largest
individual preimage and is independent of every hash value and result trace.
The fixed implementation need not support every possible simultaneous arena.
-/
namespace Capacity

mutual
  def oldSpace : Digest.V5.Staged.Work → Nat
    | .done .. => 0
    | .hash _ _ a cs b => a.size + 32 * cs.length + b.size + oldChildren cs
  def oldChildren : List Digest.V5.Staged.Work → Nat
    | [] => 0
    | x :: xs => oldSpace x + oldChildren xs
end

mutual
  theorem old_enough (w : Digest.V5.Staged.Work) (limit : Nat)
      (room : oldSpace w ≤ min limit Blake2b256.Batch.maxInputBytes) : w.Fits limit := by
    match w with
    | .done .. => trivial
    | .hash _ _ a cs b =>
      simp only [oldSpace] at room
      exact ⟨by omega, children_enough cs limit (by omega)⟩
  termination_by structural w
  theorem children_enough (ws : List Digest.V5.Staged.Work) (limit : Nat)
      (room : oldChildren ws ≤ min limit Blake2b256.Batch.maxInputBytes) :
      Digest.V5.Staged.Work.FitsChildren limit ws := by
    match ws with
    | [] => trivial
    | x :: xs =>
      simp only [oldChildren] at room
      exact ⟨old_enough x limit (by omega), children_enough xs limit (by omega)⟩
  termination_by structural ws
end

def space : Digest.V7.Message → Nat
  | .bytes b => b.size
  | .cat a b => space a + space b
  | .hash _ _ body => space body + 32

theorem space_enough (m : Digest.V7.Message) (limit : Nat) (room : space m ≤ limit) :
    m.Bounded limit ∧ m.size ≤ space m := by
  induction m with
  | bytes => exact ⟨trivial, Nat.le_refl _⟩
  | cat a b ha hb =>
    simp only [space] at room
    obtain ⟨x,p⟩ := ha (by omega)
    obtain ⟨y,q⟩ := hb (by omega)
    exact ⟨⟨x,y⟩, Nat.add_le_add p q⟩
  | hash _ _ body ih =>
    simp only [space] at room
    obtain ⟨ok,sz⟩ := ih (by omega)
    exact ⟨⟨ok,by omega⟩,Nat.le_add_left _ _⟩

private theorem root_enough (r : Digest.V7.Root) (limit : Nat) (room : space r.body ≤ limit) :
    r.body.Bounded limit ∧ r.body.size ≤ limit := by
  obtain ⟨bounded,sz⟩ := space_enough r.body limit room
  exact ⟨bounded,Nat.le_trans sz room⟩

/-- The suffix includes the actual key and selected context. It is not keyed by TxID. -/
def suffixSpace : List Digest.V7.Suffix → Nat
  | [] => 0
  | x :: xs => max (129 + x.bytes.size) (suffixSpace xs)

private theorem suffix_le {x : Digest.V7.Suffix} {xs} (h : x ∈ xs) :
    129 + x.bytes.size ≤ suffixSpace xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [suffixSpace]
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · have := ih mem; omega

def signingSpace (s : Digest.V7.SignPlan) : Nat :=
  max (max (space s.amounts.body) (space s.scripts.body))
    (max (space s.pqSpent.body) (suffixSpace s.suffixes))

def planSpace (p : Digest.V7.Plan) : Nat :=
  max (max (space p.txid.body) (space p.auth.body)) (p.signing.elim 0 signingSpace)

theorem plan_enough (p : Digest.V7.Plan) (limit : Nat)
    (room : planSpace p ≤ min limit Blake2b256.Batch.maxInputBytes) : Digest.V7.Fits p limit := by
  rw [Digest.V7.fits_iff]
  simp only [planSpace, Nat.max_le] at room
  refine ⟨root_enough _ _ room.1.1, root_enough _ _ room.1.2, ?_⟩
  have cap := room.2
  cases hs : p.signing with
  | none => trivial
  | some s =>
    simp only [hs, Option.elim, signingSpace, Nat.max_le] at cap
    refine ⟨root_enough _ _ cap.1.1,root_enough _ _ cap.1.2,root_enough _ _ cap.2.1,?_⟩
    intro x member
    exact Nat.le_trans (suffix_le member) cap.2.2

/-- Sum of reserved bytes for the two older digest trees. -/
def oldPair (x y : Digest.V5.Node) : Nat :=
  oldSpace (Digest.V5.Staged.compile x) + oldSpace (Digest.V5.Staged.compile y)

private theorem pair_enough {x y : Digest.V5.Node} (fits : oldPair x y ≤ Blake2b256.Batch.maxInputBytes) :
    Digest.V5.Staged.WithinLimit x ∧ Digest.V5.Staged.WithinLimit y := by
  unfold oldPair at fits
  exact ⟨old_enough _ _ (by rw [Nat.min_self]; omega), old_enough _ _ (by rw [Nat.min_self]; omega)⟩

/-- Same-owner source coordinates. No successful decoder, flight or caller
budget. The only old-format side condition is independent DTO admission. -/
inductive Original : Block.Wire.Tx → Block.Item → Policy.Tx → Prop where
  | v5 (v : V5.View) (a : V5Projection.DTOAdmission (V5Projection.fields v)) :
      Original (.old (.v5 v)) (.old (.v5 v a)) (.old (.v5 (V5Projection.fields v)))
  | v6 (v : V6.View) (a : V6Projection.DTOAdmission (V6Projection.fields v)) :
      Original (.old (.v6 v)) (.old (.v6 v a)) (.old (.v6 (V6Projection.fields v)))
  | v7 (v : V7.Envelope.View) (j : Digest.V7.Joined)
      (source : Digest.V7.Source (Block.Wire.Tx.v7 v).source j)
      (owner : j.envelope = { v with cursor := (Block.Wire.Tx.v7 v).source }) :
      Original (.v7 v) (.v7 v j (Digest.V7.Build.plan (Digest.V7.fields j) none)) (.v7 j)

inductive Ordered : List Block.Wire.Tx → List Block.Item → List Policy.Tx → Prop where
  | nil : Ordered [] [] []
  | cons : Original raw item tx → Ordered rs items txs → Ordered (raw :: rs) (item :: items) (tx :: txs)

def reserve : Block.Item → Nat
  | .old (.preV5 ..) => 0 -- no such constructor of Original
  | .old (.v5 v _) => oldPair (Identity.V5.tree v) (AuthorizationCommitment.V5.tree v)
  | .old (.v6 v _) => oldPair (Identity.V6.tree v) (AuthorizationCommitment.V6.tree v)
  | .v7 _ _ plan => planSpace plan

/-- A structural high-water mark, not a fold over recorded callbacks. -/
def arena : List Block.Item → Nat
  | [] => 0
  | i :: is => max (reserve i) (arena is)

structure Budget where
  transactions : Nat
  itemBytes : Nat
  deriving Repr, DecidableEq

def select (c : Cursor) (items : List Block.Item) : Budget :=
  ⟨c.remaining / 10, max c.remaining (arena items)⟩

def Budget.Extends (b a : Budget) := a.transactions ≤ b.transactions ∧ a.itemBytes ≤ b.itemBytes

theorem Original.prepare {raw item tx} (h : Original raw item tx) {cap : Nat}
    (extent : raw.source.remaining ≤ cap) (allocated : reserve item ≤ cap)
    (transport : reserve item ≤ Blake2b256.Batch.maxInputBytes) :
    FramedItem cap raw item tx ∧ ItemFits cap item ∧ ItemSource item ∧ itemTransaction item = raw := by
  cases h with
  | v5 v a =>
    have bounds := pair_enough (x := Identity.V5.tree v) (y := AuthorizationCommitment.V5.tree v) transport
    refine ⟨.v5 v a ?_, bounds, trivial, rfl⟩
    simp only [Block.oldFits,Bool.and_eq_true, MixedBlockCommitments.Staged.v5Fits_iff]
    exact bounds
  | v6 v a =>
    have bounds := pair_enough (x := Identity.V6.tree v) (y := AuthorizationCommitment.V6.tree v) transport
    refine ⟨.v6 v a ?_, bounds, trivial, rfl⟩
    simp only [Block.oldFits,Bool.and_eq_true, MixedBlockCommitments.Staged.v5Fits_iff]
    exact bounds
  | v7 v j src owner =>
    have h := plan_enough (Digest.V7.Build.plan (Digest.V7.fields j) none) cap
      (Nat.le_min.mpr ⟨allocated,transport⟩)
    exact ⟨.v7 v j src (Wire.V7.allowed src extent) h, ⟨h,rfl⟩, ⟨owner,rfl⟩,rfl⟩

theorem Ordered.prepare {rs items txs cap} (h : Ordered rs items txs)
    (extents : ∀ t ∈ rs, t.source.remaining ≤ cap)
    (room : arena items ≤ cap) (transport : arena items ≤ Blake2b256.Batch.maxInputBytes) :
    FramedItems cap rs items txs ∧ items.map itemTransaction = rs ∧
      ∀ item ∈ items, ItemSource item ∧ ItemFits cap item := by
  induction h with
  | nil => exact ⟨.nil, rfl, by simp⟩
  | @cons raw item tx rs items txs hd _ ih =>
    rw [arena, Nat.max_le] at room transport
    obtain ⟨first,fits,source,origin⟩ := hd.prepare (extents raw (by simp)) room.1 transport.1
    obtain ⟨tail,inv,all⟩ := ih (fun r mem => extents r (by simp [mem])) room.2 transport.2
    exact ⟨.cons first tail, by rw [List.map_cons,origin,inv], by
      intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨source,fits⟩
      · exact all i m⟩

structure Frame (d : Policy.Deployment) (c : Cursor) (f : Policy.Flight) : Prop where
  policy : Policy.Conditions d c f.plan.view f.context f.transactions
  ordered : Ordered f.plan.view.transactions f.plan.items f.transactions
  legacy : f.legacy = Policy.staticLegacy f.transactions
  sigops : f.legacy ≤ f.context.maxSigops

theorem Frame.count {d c f} (h : Frame d c f) :
    f.plan.view.transactions.length ≤ c.remaining / 10 ∧
    f.plan.view.transactions.length.nextPowerOfTwo ≤ MixedBlockCommitments.maxPaddedLeaves := by
  have small := Wire.block_transactions_bound h.policy.wire
  have extent := h.policy.bytes
  exact ⟨small,Nat.nextPowerOfTwo_le (by unfold MixedBlockCommitments.maxPaddedLeaves; omega) (by decide)⟩

theorem Frame.prepare {d f} {q : Block.Input} (h : Frame d q.cursor f)
    (sufficient : Budget.Extends ⟨q.countBudget,q.budget⟩ (select q.cursor f.plan.items))
    (transport : arena f.plan.items ≤ Blake2b256.Batch.maxInputBytes) :
    Framing d q f ∧ f.plan.items.map itemTransaction = f.plan.view.transactions ∧
      ∀ item ∈ f.plan.items, ItemSource item ∧ ItemFits q.budget item := by
  obtain ⟨count,room⟩ := sufficient
  change max q.cursor.remaining (arena f.plan.items) ≤ q.budget at room
  rw [Nat.max_le] at room
  have bounded : ∀ t ∈ f.plan.view.transactions, t.source.remaining ≤ q.budget := by
    intro t mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,_,_,⟨lo,hi⟩,_⟩ := Block.Wire.ViewWireSpec.transaction_at h.policy.wire hit
    rw [h.policy.wire.2.1] at lo
    rw [h.policy.wire.2.2.1] at hi
    have remaining := room.1
    change t.span.stop - t.span.start ≤ q.budget
    change q.cursor.limit - q.cursor.position ≤ q.budget at remaining
    change t.span.stop ≤ q.cursor.limit at hi
    omega
  obtain ⟨items,inv,each⟩ := h.ordered.prepare bounded room.2 transport
  exact ⟨⟨h.policy,Nat.le_trans h.count.1 count,h.count.2,items,h.legacy,h.sigops⟩,inv,each⟩

/-- Both guard choices run the actual policy implementation on precisely the
same cursor, selecting exactly the same ordered flight, not merely its count. -/
theorem Frame.monotone {d f} {q : Block.Input} (h : Frame d q.cursor f)
    (sufficient : Budget.Extends ⟨q.countBudget,q.budget⟩ (select q.cursor f.plan.items))
    (transport : arena f.plan.items ≤ Blake2b256.Batch.maxInputBytes)
    (b : Budget) (more : b.Extends ⟨q.countBudget,q.budget⟩) :
    Policy.preflight d q = .ok f ∧
    Policy.preflight d {q with countBudget := b.transactions, budget := b.itemBytes} = .ok f := by
  exact ⟨(h.prepare sufficient transport).1.complete,
    (Frame.prepare (q := {q with countBudget := b.transactions, budget := b.itemBytes}) h
      ⟨Nat.le_trans sufficient.1 more.1,Nat.le_trans sufficient.2 more.2⟩ transport).1.complete⟩

end Capacity
end Zcash.Experimental.NU8.Resources
