module

public import Zcash.Accounting.Historical.Spec
public import Zcash.Upgrades.Historical

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical

/-- The economic amendments are selected together. The historical parser's cut
identifier is deliberately not the identity of this deployment decision. -/
def revision := "a2273ec795575a5d2e509fedec37b771c610b598"
def decision := "decision:nu8-conformance-2026-12-21"

/-- ZIP 1018 changes FS_FPF_ZCG_H3 only. The inherited profile is the
pre-amendment schedule: in particular the H2 stream also used id 2. A
configured H3 end is never extended to meet a late activation. -/
def Redirect (co : Consensus) (h : Nat) (s : FundingStream) : Prop :=
  co.activations.nu6_1 = some s.startHeight ∧ s.id = 2 ∧
  s.numerator = 8 ∧ s.denominator = 100 ∧ s.startHeight ≤ h ∧ h < s.endHeight ∧
  sourceActiveAt co.activations.nu8 h = true

instance (co h s) : Decidable (Redirect co h s) := by unfold Redirect; infer_instance

def sourceFuture (co : Consensus) (h : Nat) (subsidy : Int) : Int :=
  ((co.subsidy.fundingStreams.toList.filter (fun s => decide (Redirect co h s))).map
    (sourceFundingShare subsidy)).sum

def direct : Option Zcash.Accounting.Historical.FundingObligation → Option CoinbaseOutputObligation
  | some ⟨id, .direct address, value⟩ => some (.funding ⟨id, address, value⟩)
  | _ => none

/-- An eligible funding output must still be paid after the amendment. No
Ironwood note is a Sapling payment. ZIP 271 disbursements are NU6.1-only. -/
def sourcePayments (co : Consensus) (h : Nat) (subsidy : Int) : List CoinbaseOutputObligation :=
  co.subsidy.fundingStreams.toList.filterMap fun s =>
    if Redirect co h s then none else direct (sourceFundingObligation co h subsidy s)

def redirected (co : Consensus) (h : Nat) (s : FundingStream) : Bool :=
  s.id == 2 && co.activations.nu6_1 == some s.startHeight && s.numerator == 8 &&
    s.denominator == 100 && activeAt co.activations.nu8 h && fundingStreamActive s h

def future (co : Consensus) (h : Nat) (subsidy : Int) : Int :=
  co.subsidy.fundingStreams.toList.foldl (init := 0) fun n s =>
    if redirected co h s then n + fundingShare subsidy s else n

def payments (co : Consensus) (h : Nat) (subsidy : Int) : List CoinbaseOutputObligation :=
  co.subsidy.fundingStreams.toList.filterMap fun s =>
    if redirected co h s then none
    else direct (activeFundingObligation (rewardsAt co h) co h subsidy s)

/-- Registry order, without zero entries. Both formats use this very list;
only V7 has bytes that must encode it. -/
def deposits (d n : Int) : List (Nat × Int) :=
  (if d = 0 then [] else [(0,d)]) ++ (if n = 0 then [] else [(1,n)])

theorem redirected_iff (co h s) : redirected co h s = true ↔ Redirect co h s := by
  simp [redirected, Redirect, fundingStreamActive, show activeAt = sourceActiveAt from rfl,
    and_assoc, and_left_comm, and_comm]

theorem future_eq (co h subsidy) : future co h subsidy = sourceFuture co h subsidy := by
  unfold future sourceFuture
  generalize co.subsidy.fundingStreams.toList = xs
  suffices ∀ z : Int, xs.foldl (fun n s => if redirected co h s then n + fundingShare subsidy s else n) z =
      z + ((xs.filter fun s => decide (Redirect co h s)).map (sourceFundingShare subsidy)).sum by
    simpa using this 0
  induction xs with
  | nil => simp
  | cons s xs ih =>
    intro z
    rw [List.foldl_cons, ih]
    by_cases active : Redirect co h s <;>
      simp [redirected_iff, active, fundingShare, sourceFundingShare, Int.add_assoc]

theorem payments_eq (co h subsidy) : payments co h subsidy = sourcePayments co h subsidy := by
  unfold payments sourcePayments
  congr 1
  funext s
  simp only [redirected_iff]
  rfl

theorem no_extension {co h s} (active : Redirect co h s) :
    ∃ a, co.activations.nu8 = some a ∧ a ≤ h ∧ h < s.endHeight ∧ a < s.endHeight := by
  obtain ⟨_,_,_,_,_,last,start⟩ := active
  cases e : co.activations.nu8 <;> simp [sourceActiveAt, e] at start ⊢
  omega

end Zcash.Experimental.NU8.Economics
