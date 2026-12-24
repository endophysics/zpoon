module

public import Zcash.Experimental.NU8.Resources.Collection
public import Zcash.Experimental.NU8.Resources.ResolutionRoute
public import Zcash.Experimental.NU8.Resources.WalkInventory
public import Zcash.Experimental.NU8.Resources.WalkTree
public import Zcash.Experimental.NU8.Resources.WalkConsume
public import Zcash.Experimental.NU8.Resources.WalkIdentity
public import Zcash.Experimental.NU8.Resources.WalkCompare

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Attempt
open Acceptance ShieldedState Zcash.Primitives
open Zcash.Validation.Historical (HeaderRecord)
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

structure Run (α : Type) where
  result : Except Failure α
  spent : Cost

def chain (x : Run α) (next : α → Run β) : Run β :=
  match x.result with
  | .error e => ⟨.error e,x.spent⟩
  | .ok a => let y := next a; ⟨y.result,add x.spent y.spent⟩

theorem chain_result (x : Run α) (next : α → Run β) :
    (chain x next).result = match x.result with
      | .error e => .error e | .ok a => (next a).result := by
  cases h : x.result <;> simp [chain,h]

theorem compose {x : Run α} {next : α → Run β} {a b : Cost}
    (h : Below x.spent a) (k : ∀ y, x.result = .ok y → Below (next y).spent b) :
    Below (chain x next).spent (add a b) := by
  cases r : x.result with
  | error e => simp only [chain,r]; exact fun i => Nat.le_trans (h i) (Nat.le_add_right ..)
  | ok y => simp only [chain,r]; exact plus h (k y r)

/-- Source interpretation of the old and modern identities. Includes the
second reads by the inspector and resolver, not three authorizations. -/
def roots : Block.Item → List Nat
  | .old (.preV5 ..) => []
  | .old (.v5 v _) => prior (.v5 v)
  | .old (.v6 v _) => prior (.v6 v)
  | .v7 _ _ plan => let ms := Hash.planLengths plan; ms ++ ms ++ ms
where
  prior (t : Zcash.Validation.Historical.ActionAuthorization.TxView) :=
    let id := OldDigest.lengths (OldDigest.identityTree t)
    id ++ id ++ OldDigest.transactionLengths t

def rootReservation (q : Scope) : List Nat :=
  match Policy.preflight (q.before.deployment q.stop) q.input with
  | .error _ => []
  | .ok f => f.plan.items.flatMap roots

def stateSize (s : Acceptance.State) : Nat :=
  let p := State.parameters s []
  let d := deploymentSize s
  let pools := [p.sapling,p.orchard,p.ironwood]
  1 + p.parentEntries + d.parentScriptBytes + p.retainedHeaders + p.retainedPrefix +
    p.historyPeakBytes + p.historyPeaks + p.historyExpectedPeaks +
    (pools.map fun x => x.anchors + x.nullifiers + x.frontierBytes).sum +
    d.founders + d.streams + d.recipients.sum + d.disbursements + d.chainWorkBits

/-- Weighted logical comparison tariff. Every lookup is priced as a full
scan, with both operands charged at the wider of key and chain-work widths.
This is not a step count for generated tree rebalancing or bignum code. -/
def scanPrice (q : Scope) (n : Nat) :=
  n * (stateSize q.before + q.input.cursor.bytes.size) *
    (288 + (deploymentSize q.before).chainWorkBits + q.input.job.log2 + q.receivedAt.log2)

def preparation (q : Scope) (n : Nat) : Cost
  | .stages => 1
  | .coinAndIdentity => n
  | .sourceBytes => q.input.cursor.bytes.size
  | .rootCallsReserved => Hash.calls (rootReservation q)
  | .rootBytesReserved => Hash.bytes (rootReservation q)
  | .rootBlocksReserved => Hash.blocks (rootReservation q)
  | .comparisonBitsReserved => scanPrice q n
  | .materializationReserved =>
    let size := q.input.cursor.bytes.size
    64 * size * size + (stateSize q.before + size) * (n + 1)
  | _ => 0

def prepare (sha : Sha256.Interpretation) (q : Scope) : Run Economics.Candidate :=
  let x := ResolutionRoute.run sha q
  ⟨x.result,preparation q x.operations⟩

theorem prepare_bound (sha : Sha256.Interpretation) (q : Scope) :
    Below (prepare sha q).spent (preparation q (ResolutionRoute.budget sha q)) := by
  have h := ResolutionRoute.bound sha q
  intro i
  cases i <;> simp only [prepare,preparation,scanPrice] <;> first
    | exact Nat.le_refl _
    | exact h
    | exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    | exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)) _

def poolCeiling (rows : List Events) :=
  (anchors .sapling rows).length + ((anchors .orchard rows).length +
  ((anchors .ironwood rows).length + (2 * (Inventory.keys .sapling rows).length +
  (2 * (Inventory.keys .orchard rows).length + 2 * (Inventory.keys .ironwood rows).length))))

/-- Do not charge a pool lookup on a failed header, inactive pool, or
pre-inventory restriction. The metered check includes a final failed probe. -/
def probes (s : Acceptance.State) (p : Policy.Prepared) (header : Except Failure HeaderRecord) :=
  let rows := p.proposal.rows.map events
  match header with
  | .error _ => 0
  | .ok _ =>
    if !(s.sapling.active && s.orchard.active && s.ironwood.active) then 0
    else if ¬ ∀ r ∈ rows, OrchardRule r then 0
    else (WalkInventory.check s.asState rows).operations

theorem probes_bound (s : Acceptance.State) (p : Policy.Prepared) (header : Except Failure HeaderRecord) :
    probes s p header ≤ poolCeiling (p.proposal.rows.map events) := by
  simp only [probes]
  split <;> try exact Nat.zero_le _
  split <;> try exact Nat.zero_le _
  split <;> try exact Nat.zero_le _
  exact WalkInventory.check_bound _ _

def opening (q : Scope) (pool header : Nat) : Cost
  | .poolOperations => pool
  | .comparisonBitsReserved => scanPrice q pool
  | .headerExchanges => header
  | .stages => 1
  | _ => 0

def beginStage (b : Backend Id) (q : Scope) (c : Economics.Candidate) : Run Acceptance.Work :=
  let h := Header.checkM (m := Id) b.header q c.prepared.block
  ⟨beginWithHeader q c h,opening q (probes q.before c.prepared h)
    (match Header.prepare q c.prepared.block with | .error _ => 0 | .ok _ => 1)⟩

theorem begin_bound (b : Backend Id) (q : Scope) (c : Economics.Candidate) :
    Below (beginStage b q c).spent (opening q (poolCeiling (c.prepared.proposal.rows.map events)) 1) := by
  have h := probes_bound q.before c.prepared (Header.checkM (m := Id) b.header q c.prepared.block)
  intro i
  cases i <;> simp only [beginStage,opening,scanPrice] <;> first
    | exact Nat.le_refl _
    | exact h
    | exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    | split <;> decide

theorem opened {q c h w} (ok : beginWithHeader q c h = .ok w) :
    Trees.prepare q.before.asState (c.prepared.proposal.rows.map events) = .ok w.effects.inputs ∧
    MixedShielded.prepare c.prepared = .ok w.plan := by
  simp only [beginWithHeader, bind_ok, map_ok, pure_ok] at ok
  obtain ⟨_,_,e,eff,_,planned,rfl⟩ := ok
  unfold effects at eff
  split at eff
  · contradiction
  dsimp only at eff
  split at eff
  · contradiction
  simp only [bind_ok,map_ok,pure_ok] at eff
  obtain ⟨_,_,_,built,rfl⟩ := eff
  exact ⟨built,planned⟩

end Zcash.Experimental.NU8.Resources.Attempt
