module

public import Zcash.Experimental.NU8.Acceptance.Assembly
public import Zcash.Experimental.NU8.Acceptance.EffectsProofs
public import Zcash.Experimental.NU8.Acceptance.StateProofs
public import Zcash.Experimental.NU8.Economics.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Types Zcash.Primitives Zcash.Header.Historical Zcash.Experimental.NU8.ShieldedState
open Zcash.Validation.Historical (TreeState NotePoolState HeaderRecord)

/-- The suffix transition is about the original bytes and slots, not about a
claimed header identity or a caller's projection of transactions. -/
structure Original (sha : Sha256.Interpretation) (q : Scope) (c : Economics.Candidate) : Prop where
  selected : Supported q
  schedule : Economics.Schedule q.before c.schedule
  context : Policy.Conditions (q.before.deployment q.stop) q.input.cursor c.prepared.block.view
    c.prepared.flight.context c.prepared.flight.transactions
  bytes : Block.Source sha Blake2b256.Model.hash q.input c.prepared.block
  commitments : Block.HeaderMatch Blake2b256.Model.hash c.prepared.flight.context.block
    c.prepared.block c.prepared.header
  unique : (c.prepared.block.rows.map Block.Row.txid).Nodup
  bound : Bound q c.schedule.scope c.prepared
  manifest : (Authorization.normalize c.prepared.request).transactions = Block.Resolver.manifest c.prepared.block
  typed : Coins.Component q.before.profile (Authorization.normalize c.prepared.request) c.prepared.proposal
  recovery : c.job = Economics.recoveryJob c.prepared

theorem original_of_prepared {sha q c} (domain : Supported q) (e : Economics.PreparedFrom sha q c) :
    Original sha q c := by
  obtain ⟨b,h,_,_,_,_,_,manifest,typed,_⟩ := e.policy.bindings
  have prof : c.prepared.flight.context.profile = q.before.profile :=
    (Policy.selected_bindings e.policy.flight.policy.selected).2.2.2.2.1
  rw [prof] at typed
  exact ⟨domain,e.schedule,by rw [e.policy.view]; exact e.policy.flight.policy,b,h,
    e.policy.distinct,bound_of_prepared e.policy,manifest,typed,e.job⟩

theorem exact_inventory {sha q c} (o : Original sha q c) {s : State}
    (entries : s.entries = retainedEntries c.prepared.proposal.inventory) :
    Live q.before c.prepared.proposal.rows s ∧ (Coins.consumed c.prepared.proposal.rows).Nodup ∧
    ∀ row ∈ c.prepared.proposal.rows, ∀ coin ∈ row.spent,
      (coin.point,coin) ∈ q.before.entries ∨
      Coins.Earlier (q.before.height + 1) (Coins.Original c.prepared.request.parameters)
        (Block.Resolver.manifest c.prepared.block) c.prepared.proposal.rows row coin := by
  obtain ⟨table,loaded,inventory⟩ := Coins.submit_inventory ((Coins.submit_iff ..).mpr o.typed)
  rw [o.manifest] at inventory
  have parent : (Authorization.normalize c.prepared.request).parent = q.before.parent := o.bound.parent
  rw [parent] at loaded inventory
  refine ⟨?_,inventory.unique,?_⟩
  · intro k coin
    rw [entries,retained_iff]
    constructor
    · rintro ⟨old,hit,rfl⟩
      obtain ⟨oldOrCreated,unspent⟩ := (inventory.remaining k old).mp hit
      refine ⟨unspent,?_⟩
      rcases oldOrCreated with original | made
      · have clean := (loaded.valid original).2.2.2.2.2.1
        have same : retainCoin old = old := by unfold retainCoin; rw [← clean]
        rw [same]; exact .inl ((loaded.lookup k old).mp original)
      · exact .inr ⟨old,made,rfl⟩
    · rintro ⟨unspent,old|⟨made,born,rfl⟩⟩
      · have hit := (loaded.lookup k coin).mpr old
        have clean := (loaded.valid hit).2.2.2.2.2.1
        exact ⟨coin,(inventory.remaining k coin).mpr ⟨.inl hit,unspent⟩,by unfold retainCoin; rw [← clean]⟩
      · exact ⟨made,(inventory.remaining k made).mpr ⟨.inr born,unspent⟩,rfl⟩
  · intro row member coin spent
    exact (inventory.origin row member coin spent).imp_left (loaded.lookup _ _).mp

/-- Post-state equations name every persisted coordinate, including map
values, not just sizes or a combined root. -/
structure Writes (q : Scope) (b : Block.Result) (header : HeaderRecord) (p : Prepared)
    (x : Economics.Checked) (trees : TreesAt) (mmr : MMR) (s : State) : Prop where
  profile : s.profile = q.before.profile
  height : s.height = q.before.height + 1
  tip : s.tip = b.headerId
  work : s.chainWork = q.before.chainWork + header.work
  chronological : s.headers = retainHeaders q.before.headers header
  coins : s.entries = retainedEntries p.proposal.inventory
  sprout : s.sprout = q.before.sprout
  pools : ExactSlices q.before.asState p trees s.pools
  history : s.history = some mmr
  ledger : Installed s x.balances x.reserve
  original : s.prefix = q.before.prefix.insert (q.before.height + 1)
    ⟨q.before.height + 1,b.headerId,b.fingerprint⟩

/-- Shielded physical coordinates come from the checked state slices. Only
Sprout is unchanged, so any disagreement is an internal inconsistency. -/
theorem child_writes {q : Scope} {b header p x trees mmr request}
    (context : Contextual q.before.asState request p)
    (balance : p.proposal.economics.after = Economics.Checked.balances x)
    (unchanged : q.before.sprout.valueBalance = x.balances.physical.sprout) :
    Writes q b header p x trees mmr (child q b header (assemble q.before.asState p trees) x mmr) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,assemble_exact context trees,rfl,⟨?_,rfl⟩,rfl⟩
  simp only [child, State.balances, assemble, slice, balance, unchanged]


end Zcash.Experimental.NU8.Acceptance
