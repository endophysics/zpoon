module

public import Zcash.Validation.Historical.ScriptLocalExec
public import Zcash.Validation.Historical.ScriptHashes
public import Zcash.Validation.Historical.ScriptEcdsa

@[expose] public section

namespace Zcash.Validation.Historical.ScriptLocal

open Zcash.Pools.Transparent.Script

def withHashes (s : Profile) : Profile := {s with hash := some ScriptHashes.hash}
def withEcdsa (s : Profile) : Profile := {s with verify := some ScriptEcdsa.verify}

def hashes : Profile := withHashes {}
def ecdsa : Profile := withEcdsa {}
def combined : Profile := withEcdsa hashes

def primitives : VM.Primitives := ScriptHashes.primitives ScriptEcdsa.verify

theorem commute (s : Profile) : withHashes (withEcdsa s) = withEcdsa (withHashes s) := rfl

def isFlag (arg : String) : Bool :=
  ["--local-script-hashes", "--local-ecdsa", "--local-script"].contains arg

/-- Parse only Script choices. Selecting both standalone flags, in either
order, is equivalent to the combined flag. Reject repeated ownership. -/
def select (flags : List String) : Option Profile := do
  let mut result : Profile := {}
  for flag in flags do
    match flag with
    | "--local-script-hashes" =>
      guard result.hash.isNone
      result := withHashes result
    | "--local-ecdsa" =>
      guard result.verify.isNone
      result := withEcdsa result
    | "--local-script" =>
      guard (!result.enabled)
      result := combined
    | _ => failure
  return result

end Zcash.Validation.Historical.ScriptLocal
