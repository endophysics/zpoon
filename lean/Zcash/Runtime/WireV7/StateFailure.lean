module

public import Zcash.Experimental.NU8.ShieldedState.Exec
public import Lean.Data.Json

@[expose] public section

namespace Zcash.Runtime.WireV7.StateReport
open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.ShieldedState
open Zcash.Validation.Historical

/-- `code` is the top-level compatibility error. The remaining fields describe
its owner and typed location; absent locations are omitted, not encoded as null. -/
structure Failure where
  code : String
  category : String
  stage : String
  ordinal : Option Nat := none
  key : Option Nat := none
  key2 : Option Nat := none
  pool : Option String := none
  reason : Option String := none
  deriving DecidableEq, Repr

def Failure.json (f : Failure) : Json := Json.mkObj <|
  [("category", toJson f.category), ("stage", toJson f.stage)] ++
  (f.ordinal.toList.map fun x => ("ordinal", toJson x)) ++
  (f.key.toList.map fun x => ("key", toJson x)) ++
  (f.key2.toList.map fun x => ("key2", toJson x)) ++
  (f.pool.toList.map fun x => ("pool", toJson x)) ++
  (f.reason.toList.map fun x => ("reason", toJson x))

namespace FailureDetail

def mk (code category stage : String) : Failure := { code, category, stage }
def poolName : Pool → String
  | .sapling => "sapling" | .orchard => "orchard" | .ironwood => "ironwood"
def modernName : NoteTreeOccurrences.Pool → String
  | .orchard => "orchard" | .ironwood => "ironwood"
def atPool (code category : String) (p : String) : Failure :=
  { mk (code ++ ":" ++ p) category "trees" with pool := some p }

/-- These are the existing positional state probe's categories, not the
dedicated acceptance outcome vocabulary. -/
def frameCategory : Coins.FrameError → String
  | .budget | .modern (.source .budget) | .modern (.provider .budget)
  | .modern (.provider (.batch .inputLimit)) => "resource"
  | .selection => "request"
  | .modern (.source (.unsupported _)) => "unsupported"
  | .modern (.provider _) => "provider"
  | _ => "rule"

def economicCategory : Coins.ResolverError → String
  | .parent => "parent"
  | .funding .inactive => "unsupported"
  | .funding _ | .epoch => "request"
  | .frame _ cause => frameCategory cause
  | _ => "rule"

def wire (e : Block.Wire.Error) : Failure :=
  match e with
  | .resourceRefused | .malformed .resourceRefused => mk "limit" "resource" "block"
  | .transaction i (.old (.unsupported _)) => { mk "unsupported" "unsupported" "block" with ordinal := some i }
  | .transaction i (.old (.v1 .resourceRefused))
  | .transaction i (.old (.effectiveV2 .resourceRefused))
  | .transaction i (.old (.v3 .resourceRefused))
  | .transaction i (.old (.v4 .resourceRefused))
  | .transaction i (.old (.v5 .resourceRefused))
  | .transaction i (.old (.v6 .resourceRefused)) =>
      { mk "limit" "resource" "block" with ordinal := some i }
  | .transaction i (.old (.v1 (.unsupportedVersion _)))
  | .transaction i (.old (.effectiveV2 (.unsupportedVersion _)))
  | .transaction i (.old (.v3 (.unsupported _)))
  | .transaction i (.old (.v4 (.unsupported _)))
  | .transaction i (.old (.v5 (.unsupported _)))
  | .transaction i (.old (.v6 (.unsupported _))) =>
      { mk "unsupported" "unsupported" "block" with ordinal := some i }
  | .transaction i (.v7 e) =>
      match e.cause with
      | .field .resourceRefused =>
        { mk "limit" "resource" "block" with ordinal := some i, reason := some e.reason }
      | .unsupported =>
        { mk "unsupported" "unsupported" "block" with ordinal := some i, reason := some e.reason }
      | _ => { mk "block" "rule" "block" with ordinal := some i, reason := some e.reason }
  | .transaction i _ => { mk "block" "rule" "block" with ordinal := some i }
  | .malformed _ => mk "block" "rule" "block"

def block : Block.Error → Failure
  | .wire e => wire e
  | .rawLimit | .paddedLimit => mk "limit" "resource" "block"
  | .empty => mk "block" "rule" "block"
  | .oldAdmission i _ => { mk "block" "rule" "block" with ordinal := some i }
  | .messageLimit i => { mk "limit" "resource" "block" with ordinal := some i }
  | .v7 i (.unsupported k) =>
      { mk "unsupported" "unsupported" "block" with ordinal := some i, key := some k.typeId, key2 := some k.variant }
  | .v7 i .budget => { mk "limit" "resource" "block" with ordinal := some i }
  | .v7 i _ => { mk "block" "rule" "block" with ordinal := some i }
  | .sha .inputLimit => mk "limit" "resource" "block"
  | .sha _ => mk "provider" "provider" "block"
  | .oldProvider i (.batch .inputLimit) | .v7Provider i (.batch .inputLimit)
  | .v7Provider i .budget => { mk "limit" "resource" "block" with ordinal := some i }
  | .oldProvider i _ | .v7Provider i _ => { mk "provider" "provider" "block" with ordinal := some i }
  | .tree .levelLimit | .tree (.sha .inputLimit)
  | .authorization .paddedLimit | .authorization .levelLimit
  | .authorization (.batch .inputLimit) | .combined .inputLimit => mk "limit" "resource" "block"
  | .authorization .empty => mk "block" "rule" "block"
  | .tree _ | .authorization _ | .combined _ => mk "block" "provider" "block"

def trees : Trees.Error → Failure
  | .sapling (.parentEncoding _) => atPool "parentEncoding" "parent" "sapling"
  | .sapling .parentCount => atPool "parentCount" "parent" "sapling"
  | .sapling .parentRoot => atPool "parentRoot" "parent" "sapling"
  | .sapling .activationParent => { mk "provider" "parent" "trees" with pool := some "sapling", reason := some "activationParent" }
  | .sapling (.commitmentEncoding i k) => { atPool "commitment" "rule" "sapling" with ordinal := some i, key := some k }
  | .sapling .capacity => atPool "capacity" "rule" "sapling"
  | .sapling .resourceLimit => { mk "limit" "resource" "trees" with pool := some "sapling" }
  | .sapling .sourceCount => { mk "provider" "provider" "trees" with pool := some "sapling", reason := some "sourceCount" }
  | .sapling .emptyRoot => { mk "provider" "provider" "trees" with pool := some "sapling", reason := some "emptyRoot" }
  | .sapling .nativeRefusal => { mk "provider" "provider" "trees" with pool := some "sapling", reason := some "nativeRefusal" }
  | .sapling .comparison => { mk "provider" "provider" "trees" with pool := some "sapling", reason := some "comparison" }
  | .modern (.parentEncoding p _) => atPool "parentEncoding" "parent" (modernName p)
  | .modern (.parentCount p) => atPool "parentCount" "parent" (modernName p)
  | .modern (.parentRoot p) => atPool "parentRoot" "parent" (modernName p)
  | .modern (.activationParent p) => { mk "provider" "parent" "trees" with pool := some (modernName p), reason := some "activationParent" }
  | .modern (.commitmentEncoding p i k) => { atPool "commitment" "rule" (modernName p) with ordinal := some i, key := some k }
  | .modern (.capacity p) => atPool "capacity" "rule" (modernName p)
  | .modern .resourceLimit => mk "limit" "resource" "trees"
  | .modern (.sourceCount p) => { mk "provider" "provider" "trees" with pool := some (modernName p), reason := some "sourceCount" }
  | .modern .emptyRoot => { mk "provider" "provider" "trees" with reason := some "emptyRoot" }
  | .modern (.nativeRefusal p) => { mk "provider" "provider" "trees" with pool := some (modernName p), reason := some "nativeRefusal" }
  | .modern (.comparison p) => { mk "provider" "provider" "trees" with pool := some (modernName p), reason := some "comparison" }

def saplingProviderReason : SaplingTreeStaged.Error → String
  | .requestLimit => "requestLimit" | .roundLimit => "roundLimit"
  | .malformedReply => "malformedReply" | .association => "association"
  | .cardinality => "cardinality" | .transportFailure => "transportFailure"
  | .nativeRefusal => "nativeRefusal"

def modernProviderReason : NoteTreeStaged.Error → String
  | .requestLimit => "requestLimit" | .roundLimit => "roundLimit"
  | .malformedReply => "malformedReply" | .association => "association"
  | .cardinality => "cardinality" | .transportFailure => "transportFailure"
  | .nativeRefusal => "nativeRefusal"

def treeProvider (reason : String) (pool : Option String := none) : Failure :=
  { mk (if reason == "requestLimit" || reason == "roundLimit" then "limit" else "provider")
      (if reason == "requestLimit" || reason == "roundLimit" then "resource" else "provider") "trees" with
    pool, reason := some reason }

end FailureDetail
open FailureDetail

/-- Classification of decoded state errors only; request decoding is a separate boundary. -/
def classify : ShieldedState.Error → Failure
  | .parent => mk "parent" "parent" "parent"
  | .block e => block e
  | .header .unsupportedMode => mk "unsupported" "unsupported" "header"
  | .header _ => mk "header" "rule" "header"
  | .manifest .context => { mk "manifest" "request" "manifest" with reason := some "context" }
  | .manifest (.unsupported i) => { mk "unsupported" "unsupported" "manifest" with ordinal := some i }
  | .manifest (.order i) => { mk "manifest" "provider" "manifest" with ordinal := some i, reason := some "order" }
  | .manifest (.identity i) => { mk "manifest" "provider" "manifest" with ordinal := some i, reason := some "identity" }
  | .manifest (.frame i cause) =>
      let category := frameCategory cause
      { mk (if category == "resource" then "limit" else "manifest") category "manifest" with
        ordinal := some i, reason := some cause.diagnostic }
  | .economic cause =>
      let reason := cause.diagnostic
      { mk ("economic:" ++ reason) (economicCategory cause) "economic" with reason := some reason }
  | .orchard => mk "orchard" "rule" "orchard"
  | .inventory (.anchor p) => { mk ("anchor:" ++ poolName p) "rule" "inventory" with pool := some (poolName p) }
  | .inventory (.duplicate p) => { mk ("duplicate:" ++ poolName p) "rule" "inventory" with pool := some (poolName p) }
  | .trees e => trees e
  | .provider (.construction e) => { trees e with code := "provider" }
  | .provider (.saplingProvider e) => treeProvider (saplingProviderReason e) (some "sapling")
  | .provider (.modernProvider e) => treeProvider (modernProviderReason e)
  | .oldAuthorization => mk "oldAuthorization" "unsupported" "authorization"
  | .schedule e =>
      -- `count` is the shielded protocol count restriction, not a caller
      -- budget. `inventory` is a signing-message association failure.
      let category := if e == "notV7" then "unsupported" else if e == "inventory" then "provider" else "rule"
      { mk ("schedule:" ++ e) category "schedule" with reason := some e }
  | .verifier e =>
      { mk e (if e == "limit" then "resource" else if e == "representation" then "rule"
        else if e == "unsupported" then "unsupported" else if e == "operational" then "operational"
        else if e == "foreign" then "stale" else "provider") "verifier" with reason := some e }
  | .authorization .association => mk "provider" "provider" "authorization"
  | .authorization .invalid => mk "invalid" "invalid" "authorization"

theorem budget_detail (i : Nat) : (classify (.block (.v7 i .budget))).json =
    Json.mkObj [("category", .str "resource"), ("stage", .str "block"), ("ordinal", toJson i)] := rfl

theorem unsupported_detail (i typ variant : Nat) :
    (classify (.block (.v7 i (.unsupported ⟨typ, variant⟩)))).json =
    Json.mkObj [("category", .str "unsupported"), ("stage", .str "block"),
      ("ordinal", toJson i), ("key", toJson typ), ("key2", toJson variant)] := rfl

theorem mode_detail : (classify (.header .unsupportedMode)).json =
    Json.mkObj [("category", .str "unsupported"), ("stage", .str "header")] := rfl

example : (classify (.manifest (.frame 1 (.modern (.provider (.batch .requestMismatch)))))).category =
    "provider" := by decide
example : (classify (.manifest (.frame 1 (.modern (.source (.unsupported ⟨9, 0⟩)))))).category =
    "unsupported" := by decide
example : (classify (.schedule "inventory")).category = "provider" := by decide
example : (classify (.schedule "count")).category = "rule" := by decide
example : (classify (.manifest (.frame 1 .budget))).category = "resource" := by decide
example : (classify (.block (.wire .resourceRefused))).code = "limit" := by decide
example : (classify (.header .unsupportedMode)).category = "unsupported" := by decide
example : (classify (.trees (.modern (.commitmentEncoding .ironwood 9 2)))).json =
    Json.mkObj [("category", toJson ("rule" : String)), ("stage", toJson ("trees" : String)), ("ordinal", toJson (9 : Nat)), ("key", toJson (2 : Nat)), ("pool", toJson ("ironwood" : String))] := rfl
example : (classify (.authorization .invalid)).category ≠ (classify (.authorization .association)).category := by decide
example : (classify (.manifest .context)).json =
    Json.mkObj [("category", toJson ("request" : String)), ("stage", toJson ("manifest" : String)),
      ("reason", toJson ("context" : String))] := rfl
example : (classify (.trees (.modern (.parentCount .orchard)))).json =
    Json.mkObj [("category", toJson ("parent" : String)), ("stage", toJson ("trees" : String)),
      ("pool", toJson ("orchard" : String))] := rfl
example : (classify (.authorization .association)).json =
    Json.mkObj [("category", toJson ("provider" : String)), ("stage", toJson ("authorization" : String))] := rfl
example : (classify (.authorization .invalid)).json =
    Json.mkObj [("category", toJson ("invalid" : String)), ("stage", toJson ("authorization" : String))] := rfl
example : (classify (.verifier "representation")).category = "rule" := by decide
example : (classify (.economic (.frame 1 .budget))).category = "resource" := by decide
example : (classify (.economic (.rule (.economics 1 .bundleRange)))).category = "rule" := by decide
example : (classify (.schedule "coinbaseShielded")).category = "rule" := by decide
example : (classify (.block (.oldProvider 7 (.batch .inputLimit)))).json =
    Json.mkObj [("category", toJson ("resource" : String)), ("stage", toJson ("block" : String)),
      ("ordinal", toJson (7 : Nat))] := rfl
example : (classify (.provider (.modernProvider .association))).json =
    Json.mkObj [("category", toJson ("provider" : String)), ("stage", toJson ("trees" : String)),
      ("reason", toJson ("association" : String))] := rfl
example : (classify (.provider (.saplingProvider .roundLimit))).category = "resource" := by decide
example : (classify (.verifier "limit")).category = "resource" := by decide

end Zcash.Runtime.WireV7.StateReport
