module

public import Zcash.Experimental.NU8.Authorization.Shielded.Types
public import Zcash.Experimental.NU8.Authorization.Scope
public import Zcash.Experimental.NU8.Authorization.Shielded.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V7 (Joined Computed)

def Required.localSites : Required → List UseSite
  | .sapling x => spendSites x
  | .protocol _ x => actionSites x

def Required.binding : Required → UseSite
  | .sapling x => saplingBinding x
  | .protocol _ x => protocolBinding x

def Required.sites (t : Required) := t.localSites ++ [t.binding]

def Bundle.required : Bundle → Required
  | .sapling p => .sapling p.source
  | .protocol p => .protocol p.pool p.source

def Bundle.signed : Bundle → List SignedSite
  | .sapling p => p.spends.map Spend.auth ++ [p.binding]
  | .protocol p => p.actions.map Action.auth ++ [p.binding]

/-- Ordered projections, not set membership or equality of counts alone. -/
def Bundle.Layout : Bundle → Prop
  | .sapling p =>
    p.spends.map Spend.effect = p.source.body.effects.spends ∧
    p.spends.map Spend.proof = p.source.body.auth.spendProofs ∧
    p.spends.map (·.auth.site) = spendSites p.source ∧
    p.outputs.map Output.effect = p.source.body.effects.outputs ∧
    p.outputs.map Output.proof = p.source.body.auth.outputProofs ∧
    p.binding.site = saplingBinding p.source
  | .protocol p =>
    p.actions.map Action.effect = p.source.body.effects.actions ∧
    p.actions.map (·.auth.site) = actionSites p.source ∧
    p.binding.site = protocolBinding p.source

structure Inventory (ts : List Required) (messages : List Digest) (bs : List Bundle) : Prop where
  owners : bs.map Bundle.required = ts
  layout : ∀ b ∈ bs, b.Layout
  sites : (bs.flatMap Bundle.signed).map SignedSite.site = ts.flatMap Required.sites
  messagesAt : (bs.flatMap Bundle.signed).map SignedSite.message = messages

/-- Transparent demand stays outstanding. Its sites precede all shielded
sites in the all-sites signing schedule; none is a shielded target. -/
def transparentSites (v : Joined) :=
  v.transparent.toList.flatMap fun x =>
    (Zcash.Transaction.V7.Transparent.sites x .legacy ++ Zcash.Transaction.V7.Transparent.sites x .pq).map
      Zcash.Transaction.Digest.V7.transparentSite

def messages (s : Computed) := s.result.signatures.drop (transparentSites s.view).length

structure Job where
  cut : Fees.Cut
  tag : Nat
  ordinal : Nat
  txid : Digest
  auth : Digest
  bundle : Bundle
  deriving DecidableEq

def job (cut : Fees.Cut) (s : Computed) (b : Bundle) : Job :=
  ⟨cut, s.query.scope.job, s.query.scope.occurrence, s.result.txid, s.result.auth, b⟩

structure Plan where
  proposal : Coins.Proposal
  rows : List (List Job)

end Zcash.Experimental.NU8.Authorization.Shielded
