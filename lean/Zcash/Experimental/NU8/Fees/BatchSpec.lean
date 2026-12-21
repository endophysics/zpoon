module

public import Zcash.Experimental.NU8.Fees.LegacySpec
public import Zcash.Experimental.NU8.Fees.ModernSpec
public import Zcash.Experimental.NU8.Fees.ReserveSpec
public import Zcash.Experimental.NU8.Economics.Streams
public import Zcash.Experimental.NU8.Zip219.BatchSpec
public import Zcash.Transaction.V7.Coinbase.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical Zcash.Upgrades.Historical

structure Input where
  ordinal : Nat
  source : Cursor
  previous : List Previous

/-- The selected shielded projection and economic view retain their original backing bytes. -/
inductive Detail where
  | old (l : Legacy)
  | modern (v : Envelope.View) (p : Shielded.Projection) (economic : Option Coinbase.View)

def Detail.coinbase : Detail → Bool
  | .old l => l.coinbase
  | .modern v _ _ => isCB7 v

def Detail.flows : Detail → Contributions
  | .old l => l.flows
  | .modern _ p _ => flows7 p

/-- This quantity is summed only over the ordinary suffix. -/
def Detail.paid : Detail → Int
  | .old l => l.fee
  | .modern v _ _ => if isCB7 v then 0 else -delta v 5

def Detail.voluntary : Detail → Int
  | .old _ => 0
  | .modern v _ _ => -delta v 6

def Detail.physical (d : Detail) := d.flows.deltas

def gross (pick : Flow → Int) (d : Detail) := Deltas.total (d.flows.map pick)

def Economic (m : Int) (v : Envelope.View) (e : Option Coinbase.View) : Prop :=
  match (v.join 1).effect, e with
  | none, none => True
  | some (_, l), some b => Coinbase.Source m (Envelope.payloadCursor v l) b
  | _, _ => False

def ModernAt (c : Cursor) := ∃ n, LESpec 4 c 0x80000007 n

def Readback (co : Consensus) (h : Nat) (x : Input) : Detail → Prop
  | .old l => ¬ ModernAt x.source ∧ LegacySource co h x.source x.previous l ∧
      ∃ f, Zip219.Original x.source f ∧ Zip219.Permitted true f
  | .modern v p e => ModernAt x.source ∧ Declared7 co.subsidy.maxMoney x.source v ∧
      x.previous = [] ∧ Bound7 co.subsidy.maxMoney x.source v p ∧ Economic co.subsidy.maxMoney v e

structure Row where
  input : Input
  detail : Detail

def At (co : Consensus) (h i : Nat) (x : Input) (r : Row) : Prop :=
  x.ordinal = i ∧ r.input = x ∧ Readback co h x r.detail ∧
  r.detail.coinbase = decide (i = 0) ∧
  SourceMoney co (gross Flow.release r.detail) ∧ SourceMoney co (gross Flow.deposit r.detail)

/-- No lookup keyed by identifier. Each occurrence consumes exactly one input. -/
inductive Ordered (co : Consensus) (h : Nat) : Nat → List Input → List Row → Prop where
  | nil (i) : Ordered co h i [] []
  | cons {i x xs r rs} : At co h i x r → Ordered co h (i+1) xs rs →
      Ordered co h i (x :: xs) (r :: rs)

structure Cut where
  profile : String
  revision : String
  activation : Option Nat
  maxSubsidy : Int
  parentId : ByteArray
  parent : Nat
  height : Nat
  deriving DecidableEq

def Cut.candidate (k : Cut) : CandidateContext := ⟨⟨k.parent⟩,k.height⟩

def revision := "fe4349d6a619e05226c261a9b2517c86a5fe18bf"

def Selected (p : Profile) (k : Cut) : Prop :=
  k.profile = p.profileSha256 ∧ k.revision = revision ∧ k.parentId.size = 32 ∧
  k.activation = p.consensus.activations.nu8 ∧ k.maxSubsidy = p.consensus.subsidy.maxSubsidy
instance (p k) : Decidable (Selected p k) := by unfold Selected; infer_instance

/-- A supplied expectation, not a witness of the actual funding schedule. -/
structure Funding where
  cut : Cut
  subsidy : Int
  deposits : List (Nat × Int)

/-- Only the explicitly selected fees-and-fields case has an executable path. -/
inductive Scope where
  | unresolved
  | feesAndFields (funding : Funding)

structure Balances where
  physical : Deltas
  deferred : Int
  fdldf : Int

def Balances.issued (b : Balances) := b.physical.total + b.deferred + b.fdldf

def credit (ds : List (Nat × Int)) (id : Nat) : Int :=
  ((ds.lookup id).getD 0)

def Funding.total (f : Funding) := (f.deposits.map Prod.snd).sum

structure Parent where
  cut : Cut
  balances : Balances
  reserve : Int

structure Trace where
  first : Row
  ordinary : List Row

def Trace.rows (t : Trace) := t.first :: t.ordinary
def Trace.fees (t : Trace) := (t.ordinary.map fun r => r.detail.paid).sum
def Trace.removals (t : Trace) := (t.rows.map fun r => r.detail.voluntary).sum

/-- ZIP 1018 adds the second lockbox to total output value, including on
pre-V7 coinbase transactions. No NU6.1 disbursement occurs in this epoch. -/
def LegacyTerms (co : Consensus) (height : Nat) (value : Int) (f : Funding) (r : Reserve) : Prop :=
  let d := sourceDeferredContribution co height r.subsidy
  let n := Economics.sourceFuture co height r.subsidy
  sourceActiveAt co.activations.nu6 height = true ∧
  sourceScheduledLockboxDisbursements co height = [] ∧
  SourceMoney co d ∧ SourceMoney co n ∧ d + n ≤ r.subsidy ∧ f.deposits = Economics.deposits d n ∧
  SourceSignedMoney co value ∧ SourceSignedMoney co (value + n) ∧ SourceSignedMoney co (value + n + d) ∧
  SourceMoney co (r.subsidy + r.base.minerFees) ∧ value + n + d = r.subsidy + r.base.minerFees

/-- Compare amounts against the already derived gross fees and parent-derived subsidy.
Neither the expected map nor the encoded amounts select these quantities. -/
def Entitled (co : Consensus) (height : Nat) (f : Funding) (fees : Int) (r : Reserve) : Detail → Prop
  | .old l => LegacyTerms co height l.flows.deltas.total f r
  | .modern _ _ none => False
  | .modern v _ (some b) => b.height = height ∧ b.subsidy = r.subsidy ∧ b.deposits = f.deposits ∧
      delta v 5 = fees ∧ delta v 1 = r.subsidy - f.total - r.base.feeContribution ∧
      SourceMoney co (r.subsidy + r.base.minerFees)

def InRange (co : Consensus) (b : Deltas) : Prop :=
  SourceMoney co b.transparent ∧ SourceMoney co b.sprout ∧ SourceMoney co b.sapling ∧
  SourceMoney co b.orchard ∧ SourceMoney co b.ironwood

def IssuedRange (co : Consensus) (b : Balances) : Prop :=
  InRange co b.physical ∧ SourceMoney co b.deferred ∧ SourceMoney co b.fdldf ∧ SourceMoney co b.issued

/-- Zebra v8.0.1 block.rs:322–346 sums signed transaction balances.
These are the negatives of our accumulated physical changes, not installed pools. -/
inductive SignedSteps (co : Consensus) : Deltas → List Deltas → Deltas → Prop where
  | nil (b) : SignedSteps co b [] b
  | next {b x : Deltas} {xs last} :
      (let d := b.add x
       SourceSignedPoolAmounts co (-d.transparent) (-d.sprout) (-d.sapling) (-d.orchard) (-d.ironwood)) →
      SignedSteps co (b.add x) xs last → SignedSteps co b (x :: xs) last

def Installed (co : Consensus) (before : Deltas) (changes : List Deltas) (after : Deltas) : Prop :=
  ∃ d, SignedSteps co Deltas.zero changes d ∧ before.add d = after

def PoolSteps (co : Consensus) (before : Deltas) (rs : List Row) (after : Deltas) : Prop :=
  Installed co before (rs.map fun x => x.detail.physical) after

structure Proposal where
  parent : Parent
  funding : Funding
  trace : Trace
  change : Reserve
  after : Balances

def Settlement (co : Consensus) (b : Balances) (f : Funding) (rs : List Row) (out : Balances) : Prop :=
  IssuedRange co b ∧ PoolSteps co b.physical rs out.physical ∧
  out.deferred = b.deferred + credit f.deposits 0 ∧ out.fdldf = b.fdldf + credit f.deposits 1 ∧
  f.total = credit f.deposits 0 + credit f.deposits 1 ∧ IssuedRange co out

def Component (p : Profile) (base : Parent) (scope : Scope) (xs : List Input) (q : Proposal) : Prop :=
  Zip219.Context p base.cut.candidate true ∧ Selected p base.cut ∧
  scope = .feesAndFields q.funding ∧ q.funding.cut = base.cut ∧ q.parent = base ∧
  Ordered p.consensus base.cut.height 0 xs q.trace.rows ∧
  ReserveSource p.consensus base.cut.height base.reserve q.trace.fees q.trace.removals q.change ∧
  q.funding.subsidy = q.change.subsidy ∧
  Entitled p.consensus base.cut.height q.funding q.trace.fees q.change q.trace.first.detail ∧
  Settlement p.consensus base.balances q.funding q.trace.rows q.after

end Zcash.Experimental.NU8.Fees
