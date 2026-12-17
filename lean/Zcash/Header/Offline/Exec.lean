module

public import Zcash.Header.Offline.Spec

@[expose] public section

namespace Zcash.Header.Offline

/-- Total offline header validation. Syntax is rejected before missing context is reported;
otherwise a missing or incomplete ordered parent context is never accepted as success. -/
def checkHeader (provider : HeaderPrimitiveProvider) (header : Header)
    (suppliedContext : Option HeaderContext) : HeaderOutcome :=
  if HeaderShape header then
    match suppliedContext with
    | none => .incompleteContext
    | some context =>
        if ParentContextComplete header context then
          if HeaderCoreAccepted provider header context then .accept else .reject
        else .incompleteContext
  else .reject

end Zcash.Header.Offline
