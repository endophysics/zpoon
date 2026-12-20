module

public import Zcash.Experimental.NU8.Policy.AdmissionSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Transaction.V7

def checkEnvelope (v : Envelope.View) : Except String Unit :=
  if !(allKeys v).all knownKey then .error "registry"
  else if !(allKeys v).all activeKey then .error "activation"
  else if !mapsAllowed v then .error "map"
  else if !companionsAllowed v then .error "companion"
  else .ok ()

def checkAdmission : List (String × Bool) → Except String Unit
  | [] => .ok ()
  | (code, ok) :: rest => if ok then checkAdmission rest else .error code

def admit (c : Context) (i : Nat) (t : Tx) : Except String Unit :=
  checkAdmission (AdmissionChecks c i t)

end Zcash.Experimental.NU8.Policy
