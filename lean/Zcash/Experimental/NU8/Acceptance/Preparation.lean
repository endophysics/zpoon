module

public import Zcash.Experimental.NU8.Acceptance.Assembly
public import Zcash.Experimental.NU8.Acceptance.Transparent
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Experimental.NU8.Acceptance.Digest

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.ShieldedState Zcash.Validation.Historical

structure Work where
  header : HeaderRecord
  effects : ShieldedState.Prepared
  plan : MixedShielded.Plan

def beginWithHeader (q : Scope) (c : Economics.Candidate)
    (header : Except Failure HeaderRecord) : Except Failure Work := do
  let h ← header
  let p ← effects q.before c.prepared
  let plan ← (MixedShielded.prepare c.prepared).mapError (.unsupported ∘ ("shielded schedule: " ++ ·))
  return ⟨h,p,plan⟩

def beginChecks (q : Scope) (c : Economics.Candidate) (reply : Header.Reply) : Except Failure Work :=
  beginWithHeader q c (Header.check q c.prepared.block reply)

end Zcash.Experimental.NU8.Acceptance
