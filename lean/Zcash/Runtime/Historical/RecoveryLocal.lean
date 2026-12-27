module

public import Zcash.Runtime.Historical.RecoveryKeys
public import Zcash.Validation.Historical.RecoveryLocal

@[expose] public section

namespace Zcash.Runtime.Historical

inductive RecoveryMode where
  | keys | complete

def RecoveryMode.name : RecoveryMode → String
  | .keys => "local"
  | .complete => "complete"

def RecoveryMode.profile : RecoveryMode → Zcash.Validation.Historical.RecoveryKeys.Profile
  | .keys => {}
  | .complete => Zcash.Validation.Historical.RecoveryLocal.profile

def RecoveryMode.recover (mode : RecoveryMode) (scope receipts) :=
  RecoveryKeys.recover scope receipts mode.profile

end Zcash.Runtime.Historical
