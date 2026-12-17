module

public import Zcash.Experimental.NU8.Zip219.RuleSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Network.Historical Zcash.Upgrades.Historical

inductive ContextError where
  | invalidDeployment | unresolvedCandidate
  deriving DecidableEq, Repr

def validProfile (p : Profile) : Bool :=
  validDeployment p &&
    (schedule p.consensus.activations).all (fun a => a.all (· < 2^32)) &&
    p.consensus.subsidy.maxMoney < 2^63

def resolve (p : Profile) (cut : CandidateContext) : Except ContextError Bool :=
  if !validProfile p then .error .invalidDeployment
  else if cut.height != cut.parent.height + 1 || cut.height ≥ 2^32 then .error .unresolvedCandidate
  else .ok (activeAt p.consensus.activations.nu8 (cut.parent.height + 1))

inductive Decision where
  | inactive | allowed | negative | coinbaseOutputs
  deriving DecidableEq, Repr

def Decision.passes : Decision → Bool
  | .inactive | .allowed => true
  | .negative | .coinbaseOutputs => false

/-- Supplied facts only. Use `run` for an original transaction manifest. -/
def decidePolicy (active : Bool) (f : Facts) : Decision :=
  if !active then .inactive
  else if f.balance < 0 then .negative
  else if f.coinbase && f.outputs != 0 then .coinbaseOutputs
  else .allowed

end Zcash.Experimental.NU8.Zip219
