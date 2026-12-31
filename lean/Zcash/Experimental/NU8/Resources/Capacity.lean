module

public import Zcash.Experimental.NU8.Resources.Wire
public import Zcash.Experimental.NU8.Acceptance.SourceHistory
import Zcash.Experimental.NU8.Resources.Hash

@[expose] public section

namespace Zcash.Experimental.NU8.Resources

open Zcash.Encoding.Fields Zcash.Validation.Historical Zcash.Primitives Zcash.Commitments
open Zcash.Transaction Zcash.Experimental.NU8.Acceptance

/-!
The input is the original ordered syntactic interpretation, not the result of
preflight. `space` reserves all literal bytes plus one raw digest for every
child edge, simultaneously. This deliberately overestimates the largest
individual preimage and is independent of every hash value and result trace.
It is a logical extent, not the decoder's wire budget or a heap bound.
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
      (room : oldSpace w ≤ limit) : w.Fits limit := by
    match w with
    | .done .. => trivial
    | .hash _ _ a cs b =>
      simp only [oldSpace] at room
      exact ⟨by omega, children_enough cs limit (by omega)⟩
  termination_by structural w
  theorem children_enough (ws : List Digest.V5.Staged.Work) (limit : Nat)
      (room : oldChildren ws ≤ limit) :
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
    (room : planSpace p ≤ limit) : Digest.V7.Fits p limit := by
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

/-- Byte payloads needed simultaneously to evaluate one V7 expression, not
including the separately retained trace, source backing arrays, or primitive
compression state. For a concatenation the left result can stay live during
the right evaluation, and both operands can coexist with the new result.
For a nested hash the input and fresh 32-byte result can coexist. This is a
representation schedule (payload bytes), not a physical heap assertion. -/
def evalPeak : Digest.V7.Message → Nat
  | .bytes b => b.size
  | .cat a b => max (evalPeak a) (max (a.size + evalPeak b) (2 * (a.size + b.size)))
  | .hash _ _ b => max (evalPeak b) (b.size + 32)

theorem evalPeak_le (m : Digest.V7.Message) : evalPeak m ≤ 2 * space m := by
  induction m with
  | bytes => simp [evalPeak,space]; omega
  | cat a b ha hb =>
    have sa := (space_enough a _ (Nat.le_refl _)).2
    have sb := (space_enough b _ (Nat.le_refl _)).2
    simp only [evalPeak,space,Nat.max_le]
    omega
  | hash _ _ b ih =>
    have sz := (space_enough b _ (Nat.le_refl _)).2
    simp only [evalPeak,space,Nat.max_le]
    omega

theorem messageTrace_le (hash : Blake2b256.Interpretation) (scope : Digest.V7.Scope)
    (m : Digest.V7.Message) :
    ((Digest.V7.Staged.pureMessage hash scope m).2.map (·.request.input.size)).sum + m.size ≤
      space m := by
  rw [Hash.pureMessage_lengths]
  induction m with
  | bytes => simp [Hash.messageLengths,Digest.V7.Message.size,space]
  | cat a b ha hb =>
    simp only [Hash.messageLengths,List.sum_append,Digest.V7.Message.size,space]
    omega
  | hash _ _ b ih =>
    simp only [Hash.messageLengths,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      Digest.V7.Message.size,space]
    omega

theorem rootTrace_le (hash : Blake2b256.Interpretation) (scope : Digest.V7.Scope)
    (r : Digest.V7.Root) :
    ((Digest.V7.Staged.pureRoot hash scope r).2.map (·.request.input.size)).sum ≤ space r.body := by
  have observed := messageTrace_le hash scope r.body
  rw [Hash.pureMessage_lengths] at observed
  simpa only [Hash.pureRoot_lengths,Hash.rootLengths,List.sum_append,List.sum_cons,List.sum_nil,
    Nat.add_zero] using observed

/-- A structural high-water mark, not a fold over recorded callbacks. -/
def arena : List Block.Item → Nat
  | [] => 0
  | i :: is => max (reserve i) (arena is)

structure Budget where
  transactions : Nat
  itemBytes : Nat
  deriving Repr, DecidableEq

def select (c : Cursor) : Budget :=
  ⟨c.remaining / 10, c.remaining⟩

def Budget.Extends (b a : Budget) := a.transactions ≤ b.transactions ∧ a.itemBytes ≤ b.itemBytes

theorem Original.prepare {raw item tx} (h : Original raw item tx) {cap : Nat}
    (extent : raw.source.remaining ≤ cap) :
    FramedItem cap raw item tx ∧ ItemFits item ∧ ItemSource item ∧ itemTransaction item = raw := by
  cases h with
  | v5 v a => exact ⟨.v5 v a, trivial, trivial, rfl⟩
  | v6 v a => exact ⟨.v6 v a, trivial, trivial, rfl⟩
  | v7 v j src owner => exact ⟨.v7 v j src (Wire.V7.allowed src extent), rfl, ⟨owner,rfl⟩,rfl⟩

theorem Ordered.prepare {rs items txs cap} (h : Ordered rs items txs)
    (extents : ∀ t ∈ rs, t.source.remaining ≤ cap) :
    FramedItems cap rs items txs ∧ items.map itemTransaction = rs ∧
      ∀ item ∈ items, ItemSource item ∧ ItemFits item := by
  induction h with
  | nil => exact ⟨.nil, rfl, by simp⟩
  | @cons raw item tx rs items txs hd _ ih =>
    obtain ⟨first,fits,source,origin⟩ := hd.prepare (extents raw (by simp))
    obtain ⟨tail,inv,all⟩ := ih (fun r mem => extents r (by simp [mem]))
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

theorem Frame.source_extent {d c f} (h : Frame d c f) {t : Block.Wire.Tx}
    (mem : t ∈ f.plan.view.transactions) : t.source.remaining ≤ c.remaining := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,⟨lo,hi⟩,_⟩ := Block.Wire.ViewWireSpec.transaction_at h.policy.wire hit
  rw [h.policy.wire.2.1] at lo
  rw [h.policy.wire.2.2.1] at hi
  change t.span.stop - t.span.start ≤ c.limit - c.position
  change t.span.stop ≤ c.limit at hi
  omega

theorem Frame.prepare {d f} {q : Block.Input} (h : Frame d q.cursor f)
    (sufficient : Budget.Extends ⟨q.countBudget,q.budget⟩ (select q.cursor)) :
    Framing d q f ∧ f.plan.items.map itemTransaction = f.plan.view.transactions ∧
      ∀ item ∈ f.plan.items, ItemSource item ∧ ItemFits item := by
  obtain ⟨count,room⟩ := sufficient
  obtain ⟨items,inv,each⟩ := h.ordered.prepare
    (fun _ mem => Nat.le_trans (h.source_extent mem) room)
  exact ⟨⟨h.policy,Nat.le_trans h.count.1 count,h.count.2,items,h.legacy,h.sigops⟩,inv,each⟩

/-- Both guard choices run the actual policy implementation on precisely the
same cursor, selecting exactly the same ordered flight, not merely its count. -/
theorem Frame.monotone {d f} {q : Block.Input} (h : Frame d q.cursor f)
    (sufficient : Budget.Extends ⟨q.countBudget,q.budget⟩ (select q.cursor))
    (b : Budget) (more : b.Extends ⟨q.countBudget,q.budget⟩) :
    Policy.preflight d q = .ok f ∧
    Policy.preflight d {q with countBudget := b.transactions, budget := b.itemBytes} = .ok f := by
  exact ⟨(h.prepare sufficient).1.complete,
    (Frame.prepare (q := {q with countBudget := b.transactions, budget := b.itemBytes}) h
      ⟨Nat.le_trans sufficient.1 more.1,Nat.le_trans sufficient.2 more.2⟩).1.complete⟩

end Capacity
end Zcash.Experimental.NU8.Resources
