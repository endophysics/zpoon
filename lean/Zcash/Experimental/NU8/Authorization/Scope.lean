module

public import Zcash.Experimental.NU8.Coins.Exec
public import Zcash.Network.NU8

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization
open Zcash.Network.Historical

/-- A digest-query filter has no authority over required execution. -/
def normalize (q : Coins.Request) : Coins.Request :=
  {q with transactions := q.transactions.map fun x => {x with selection := .all}}

/-- The selected draft supports exactly these signing bundle variants here.
This does not select a public activation height or validate a block. -/
def Registered : Prop :=
  ∀ k ∈ ([0, 2, 3, 4] : List UInt8),
    (k, 0) ∈ Zcash.Network.NU8.activeBundleIds ∧
    (k, 0) ∈ Zcash.Network.NU8.activeSighashVariants

instance : Decidable Registered := by
  unfold Registered
  exact List.decidableBAll _ _

/-- `Coins.submit` checks deployment, candidate successor, activation and the
pinned cut, then matches every original branch against the supplied epoch.
Additionally fix that epoch from the selected draft, never from a transaction. -/
def submit (p : Profile) (q : Coins.Request) : Coins.Parent × Except Coins.ResolverError Coins.Proposal :=
  if q.parameters.epoch = Zcash.Network.NU8.branchId.toNat ∧ Registered then
    Coins.submit p (normalize q)
  else (q.parent, .error .epoch)

end Zcash.Experimental.NU8.Authorization
