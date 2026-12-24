module

public import Zcash.Experimental.NU8.Coins.Signing
public import Zcash.Transaction.Digest.V7.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins

open Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

@[inline] def signingQuery (p : Parameters) (r : Resolved) : Query :=
  ⟨r.frame.request.source, ⟨p.job, r.frame.request.ordinal⟩, p.budget,
    some p.epoch, .sign (signingCoins r) r.frame.request.selection⟩

def signingError : SignError → String
  | .coins => "coins" | .site => "site" | .metadata => "metadata"
  | .overflow => "overflow" | .suffix => "suffix"

/-- Extend the already checked root trace with the three full spent-vector
commitments and the requested signatures, without decoding or hashing roots a
second time. -/
def signCached (scope : Scope) (roots : Result) (plan : SignPlan) : Result := Id.run do
  let (amounts, amountsTrace) := Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope plan.amounts
  let (scripts, scriptsTrace) := Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope plan.scripts
  let (pq, pqTrace) := Staged.pureRoot Zcash.Primitives.Blake2b256.hash scope plan.pqSpent
  let observations := plan.suffixes.map fun suffix =>
    let input := Staged.signatureInput roots.txid amounts scripts pq suffix
    let req := Staged.request scope .signature plan.person input (some suffix.request)
    ⟨Role.signature, req, Zcash.Primitives.Blake2b256.hash plan.person input⟩
  return ⟨roots.txid, roots.auth, observations.map Observation.digest,
    roots.trace ++ amountsTrace ++ scriptsTrace ++ pqTrace ++ observations⟩

/-- All signing sites use the same resolved vector. Source and root fidelity
are established by the enclosing source certificate, not caller tags. -/
def sign (p : Parameters) (r : Resolved) : Except String (Option Computed) := do
  match r.frame.body with
  | .old _ => return none
  | .modern view roots =>
    let q := signingQuery p r
    if Agrees q.branch view.envelope.header.branch then
      let rows ← (select view q.scope.occurrence (signingCoins r) r.frame.request.selection).mapError signingError
      let work : Work := some (signingCoins r, rows)
      -- Share this occurrence's exact selected preimages between the guard and
      -- the hash calls. No reuse across resolutions or signature sites.
      let signing := Build.sign (signingCoins r) rows
      let f := fields view
      let plan : Plan := ⟨Build.identity f.effects, Build.auth f.effects.header.branch f.auths, some signing⟩
      if Fits plan q.budget then
        return some ⟨q, view, work, signCached q.scope roots signing⟩
      else throw "budget"
    else throw "branch"

end Zcash.Experimental.NU8.Coins
