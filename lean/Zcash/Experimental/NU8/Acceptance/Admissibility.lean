module

public import Zcash.Experimental.NU8.Acceptance.Framing
public import Zcash.Experimental.NU8.Acceptance.Source

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Header.Historical Zcash.Validation.Historical ShieldedState

/-- Source coordinates. Neither a publication ticket nor a successful
preparation is a field. In particular the MMR and three pool trees will
have to be justified by the original occurrences and the parent. -/
structure Prescription where
  flight : Policy.Flight
  block : Block.Result
  checked : Block.Checked
  header : HeaderRecord
  proposal : Coins.Proposal
  fresh : Triple HashSet
  trees : TreesAt
  mmr : MMR

/-- Direct state equations. Do not call `child`, `assemble`, a provider or
an economic checker to determine the promised result. -/
def Prescription.after (x : Prescription) (s : State) : State :=
  let h := s.height + 1
  let balances := x.proposal.economics.after
  let pool (prior : NotePoolState) (tree : TreeState) (fresh : HashSet) (balance : Int) : NotePoolState :=
    ⟨prior.active, tree, Inventory.register prior tree, fresh, balance⟩
  { profile := s.profile, height := h, tip := x.block.headerId,
    chainWork := s.chainWork + x.header.work, headers := retainHeaders s.headers x.header,
    entries := retainedEntries x.proposal.inventory, sprout := s.sprout,
    sapling := pool s.sapling x.trees.sapling x.fresh.sapling balances.physical.sapling,
    orchard := pool s.orchard x.trees.orchard x.fresh.orchard balances.physical.orchard,
    ironwood := pool s.ironwood x.trees.ironwood x.fresh.ironwood balances.physical.ironwood,
    history := some x.mmr, transparentValueBalance := balances.physical.transparent,
    deferredValueBalance := balances.deferred, fdldf := balances.fdldf,
    nsmValueBalance := x.proposal.economics.change.child,
    «prefix» := s.prefix.insert h ⟨h,x.block.headerId,x.block.fingerprint⟩ }

/-- The wire and header part of the independent transition. This is not a
sufficient condition by itself: digest, resolution, economics, authorization,
state and history obligations refine these *same* coordinates. Local-time
eligibility and provider availability are deliberately not header validity. -/
structure RawTransition (m : Meaning) (q : Scope) (x : Prescription) : Prop where
  domain : Supported q
  framing : Framing (q.before.deployment q.stop) q.input x.flight
  commitment : Block.HeaderMatch Blake2b256.Model.hash x.flight.context.block x.block x.checked
  header : Header.Admissible m.equihash q x.block x.header
  unchanged : q.before.sprout.valueBalance = x.proposal.economics.after.physical.sprout

/-- Both maintained validators must return the very same ticket (including
resource charges) and the independently prescribed complete child. -/
def ScopedProgress (m : Meaning) (q : Scope) (x : Prescription) (b : Backend Id) (r : Answers) : Prop :=
  ∃ ticket : Ready q,
    validate m.sha m.pedersen m.sinsemilla b.build q (.result (Header.request q x.block) true) r = .ok ticket ∧
    validateM b q = Except.ok ticket ∧ ticket.after = x.after q.before

theorem ScopedProgress.unique {m q x y b r r'} (left : ScopedProgress m q x b r)
    (right : ScopedProgress m q y b r') : x.after q.before = y.after q.before := by
  obtain ⟨a,_,ha,ea⟩ := left
  obtain ⟨b,_,hb,eb⟩ := right
  rw [ha] at hb
  cases hb
  exact ea.symm.trans eb

end Zcash.Experimental.NU8.Acceptance
