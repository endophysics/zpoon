module

import Tests.NU8WireDomain
import Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
meta import Tests.NU8WireDomain
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
open Zcash.Validation.Historical
open Zcash.Pools.Sapling.NoteTree
open Zcash.Runtime.LegacyIdentity (encodeHex)

private def ctx : SaplingTreeStaged.Context := ⟨7,2,3,4⟩

private def build (input : SaplingTreeValidation.Input) :
    Except SaplingTreeStaged.Error (Except SaplingTreeValidation.Error TreeState) :=
  SaplingTreeStaged.run (m := Id) (sapling (fun _ _ => ())) ctx (SaplingTreeValidation.build input)

public def main : IO Unit := do
  let root : Zcash.Types.Hash32 := 0x3e49b5f954aa9d3545bc6c37744661eea48d7c34e3000d82b7f0010c30f4c2fb
  let control := Tests.NU8WireDomain.profile
  let genesis := {control.consensus.genesis with emptySaplingRoot := root, emptySaplingFrontier := Codec.encode none}
  let profile := {control with consensus := {control.consensus with genesis}}
  unless ConcretePedersen.checkProfile profile do throw (IO.userError "configured profile refused")
  let withGenesis := fun g => {profile with consensus := {profile.consensus with genesis := g}}
  if ConcretePedersen.checkProfile (withGenesis {genesis with emptySaplingRoot := 0}) then
    throw (IO.userError "foreign empty root passed")
  if ConcretePedersen.checkProfile (withGenesis {genesis with emptySaplingFrontier := ⟨#[0,0,1,0]⟩}) then
    throw (IO.userError "foreign empty frontier passed")
  let parent := SaplingTreeValidation.initialTree profile
  let input : SaplingTreeValidation.Input := ⟨parent,none,[4,4,9,10],root⟩
  let .ok (.ok child) := build input | throw (IO.userError "duplicate append refused")
  let .ok (.ok omitted) := build { input with leaves := [4,9,10] }
    | throw (IO.userError "omission control not in scope")
  let .ok (.ok repeated) := build { input with leaves := [4,4,4,9,10] }
    | throw (IO.userError "repetition control not in scope")
  unless child.leafCount == 4 && child.root.displayHex ==
      "1730ec52fa6835e65a653c7edee04f9c4eea5203022a06f236ad931df875d23e" &&
      encodeHex child.frontier == "010900000000000000000000000000000000000000000000000000000000000000010a0000000000000000000000000000000000000000000000000000000000000001018be0428ada9bb988f3c6eb04518a736099877b61a6933cf7743ff29478d1cc5f" &&
      child.root != omitted.root && child.root != repeated.root do
    throw (IO.userError "ordered duplicate and carry witness")
  let .ok geometry := Codec.decode child.frontier | throw (IO.userError "installed canonical frontier")
  let .ok (.ok unchanged) := build ⟨child,geometry,[],root⟩ | throw (IO.userError "empty append refused")
  unless unchanged = child do throw (IO.userError "empty append changed the tree")
  let readable := {child with frontier := (child.frontier.set! 66 2).push 0}
  let .ok geometry ← pure (Codec.read readable.frontier) | throw (IO.userError "readable frontier control")
  let .ok (.ok unchanged) := build ⟨readable,geometry,[],root⟩
    | throw (IO.userError "empty append on a decoded readable frontier refused")
  unless unchanged = readable do throw (IO.userError "empty append rewrote supplied bytes")
  let original : NotePoolState := ⟨true,child,∅,∅,0⟩
  let .ok checked := SaplingTreeValidation.checkParent profile original
    | throw (IO.userError "valid neighboring parent refused")
  let .error .parentCount := SaplingTreeValidation.checkParent profile
      {original with current := {child with leafCount := 3}} | throw (IO.userError "wrong parent count accepted")
  let .error (.parentEncoding _) := SaplingTreeValidation.checkParent profile
      {original with current := {child with frontier := ByteArray.empty}} | throw (IO.userError "bad frontier accepted")
  let .ok (.error .parentRoot) := build ⟨{child with root := 0},checked,[],root⟩
    | throw (IO.userError "wrong parent root accepted")
  let native : Completion := ⟨0,parent,child,[],none,[],emptyOrchardState.current,[],none,emptyOrchardState.current,[]⟩
  let .ok _ := MixedBlockValidation.compareSapling native child | throw (IO.userError "matching comparison refused")
  let .error (.saplingTree .comparison) := MixedBlockValidation.compareSapling {native with sapling := omitted} child
    | throw (IO.userError "foreign comparison accepted")
  let changes : List (String × (SaplingTreeStaged.Request → SaplingTreeStaged.Request)) := [
    ("job",fun r => {r with context := {r.context with job := 8}}),
    ("source",fun r => {r with context := {r.context with rawSha256 := 3}}),
    ("candidate",fun r => {r with context := {r.context with candidate := 1}}),
    ("parent",fun r => {r with context := {r.context with parent := 2}}),
    ("ordinal",fun r => {r with round := r.round+1}),
    ("level",fun r => {r with call := {r.call with level := ⟨1,by decide⟩}}),
    ("child",fun r => {r with call := {r.call with left := 6}})]
  for (name, mutate) in changes do
    let foreign (r : SaplingTreeStaged.Request) := (sapling (m := Id) (fun _ _ => ()) r).map
      (List.map fun reply => {reply with echo := mutate reply.echo})
    let .error .association := SaplingTreeStaged.run (m := Id) foreign ctx (SaplingTreeValidation.build input)
      | throw (IO.userError ("not a bound reply: " ++ name))
  IO.println ("checked profile, independent duplicate/carry witness, zero append, native comparison, " ++
    "parent geometry and " ++ toString changes.length ++ " foreign echoes")
