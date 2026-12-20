module

public import Zcash.Experimental.NU8.Policy.SelectionSpec
public import Zcash.Experimental.NU8.Policy.AdmissionSpec
public import Zcash.Experimental.NU8.Policy.LimitsSpec
public import Zcash.Experimental.NU8.Policy.SigopsSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy
open Zcash.Encoding.Fields Zcash.Transaction

/-- The selected word, not an effective historical version or a DTO supplied by a caller. -/
def Format (c : Context) : Block.Wire.Tx → Prop
  | .old (.v5 x) => V5.SelectsV5 x.version x.groupId ∧ x.branchId.toNat = c.branch
  | .old (.v6 x) => V6.SelectsV6 x.version x.groupId ∧ x.branchId.toNat = c.branch
  | .old _ => False
  | .v7 v => v.header.Selected ∧ v.header.branch = c.branch ∧ EnvelopeAllowed v

/-- The independent contextual part of preflight. The payload/source relation
is supplied by the format-specific projections, not by length equality. -/
structure Conditions (d : Deployment) (source : Cursor) (v : Block.Wire.View)
    (c : Context) (xs : List Tx) : Prop where
  selected : Selected d source v.header c
  wire : Block.Wire.ViewWireSpec source v { source with position := source.limit }
  bytes : source.remaining ≤ 2_000_000
  nonempty : v.transactions ≠ []
  lengths : xs.length = v.transactions.length
  formats : ∀ t ∈ v.transactions, Format c t
  every : ∀ (i : Nat) t, xs[i]? = some t → Admitted c i t ∧ Eligible c.height c.time t
  limits : WithinLimits xs

/-- These obligations are not discharged by a successful policy result. -/
inductive Obligation where
  | retainedAuthenticity | headerWorkAndTime | primitiveTruth | historicalScripts
  | shieldedAuthorization | fundingEntitlement | recovery | poolEffects | publication
  deriving DecidableEq, Repr

def outstanding : List Obligation :=
  [.retainedAuthenticity, .headerWorkAndTime, .primitiveTruth, .historicalScripts,
   .shieldedAuthorization, .fundingEntitlement, .recovery, .poolEffects, .publication]

end Zcash.Experimental.NU8.Policy
