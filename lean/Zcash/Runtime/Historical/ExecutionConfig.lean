module

public import Zcash.Runtime.Historical.AuthorizationMode
public import Zcash.Runtime.Historical.HashMode
public import Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization

@[expose] public section

namespace Zcash.Runtime.Historical

open Zcash.Validation.Historical Zcash.Network.Historical Zcash.Upgrades.Historical
open JoinSplitPlan (Ed25519Deployment LocalSignatureMode)

/-- Provider-free execution or the same local producers with original PHGR
verdicts intentionally kept on the wire. An SDK authority is chosen exactly
once; neither profile can fall back to a native signature verdict. -/
inductive ExecutionConfig where
  | local (deployment : Ed25519Deployment)
  | hybrid (deployment : Ed25519Deployment)

namespace ExecutionConfig

def name : ExecutionConfig → String
  | .local _ => "local"
  | .hybrid _ => "hybrid"

def deployment : ExecutionConfig → Ed25519Deployment
  | .local sdk | .hybrid sdk => sdk

def deploymentName (config : ExecutionConfig) : String :=
  match config.deployment with
  | .legacy => "legacy"
  | .modern => "modern"

def hashMode (_ : ExecutionConfig) : HashMode := .local

def authorization : ExecutionConfig → AuthorizationMode
  | .local _ => {AuthorizationMode.covered with sproutPhgr := .standalone}
  | .hybrid _ => AuthorizationMode.covered

def signatureMode (config : ExecutionConfig) : LocalSignatureMode := .standalone config.deployment

def supportsEra (config : ExecutionConfig) (era : Era) : Bool := config.deployment.supports era

inductive Error where
  | arguments
  | genesisEra
  | signatureEra
  deriving DecidableEq

def Error.message : Error → String
  | .arguments => "expected --local-validator or --hybrid-validator, raw genesis, profile and --signature-deployment modern|legacy"
  | .genesisEra => "unsupported genesis deployment"
  | .signatureEra => "selected JoinSplit signature deployment does not support this era"

/-- Check the actual scheduled genesis era. Each subsequent prepared era
is checked before authorization, so selecting legacy never switches its
authority at Canopy. Modern supports both sides of that boundary. -/
def checkProfile (config : ExecutionConfig) (profile : Profile) : Except Error Unit := do
  let some era := eraAt profile.consensus 0 | throw .genesisEra
  unless config.supportsEra era do throw .signatureEra

structure Startup where
  config : ExecutionConfig
  raw : System.FilePath
  profile : System.FilePath

def isFlag (flag : String) : Bool := flag == "--local-validator" || flag == "--hybrid-validator"

/-- Only the dedicated forms are parsed here. The old individual selectors
and legacy positional layout are handled independently by the CLI adapters. -/
def parse (args : List String) : Except Error Startup := do
  let [flag, raw, profile, "--signature-deployment", sdk] := args | throw .arguments
  unless isFlag flag && !([raw, profile].any fun path => path.isEmpty || path.startsWith "--") do
    throw .arguments
  let deployment ← match sdk with
    | "legacy" => pure Ed25519Deployment.legacy
    | "modern" => pure Ed25519Deployment.modern
    | _ => throw .arguments
  return ⟨(if flag == "--local-validator" then .local deployment else .hybrid deployment), .mk raw, .mk profile⟩

end ExecutionConfig
end Zcash.Runtime.Historical
