import Zcash.Primitives.Ironwood.PostNu63
import Zcash.Primitives.Pallas.Decode
import Ironwood.Snark.Fixtures.Shared.Hex
import Zcash.Validation.Historical.ActionAuthorizationSpec

/-! Pure comparison. Source fields and the separately instrumented
Halo2 arguments are different inputs. Neither the SDK observer nor a serialized
verdict can supply the formal result. -/
namespace Zcash.Validation.Historical.Ironwood.Replay

open Zcash.Primitives.Ironwood
open Zcash Zcash.Snark Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization

structure Effect where
  cv : String
  nf : String
  rk : String
  cmx : String
  epk : String

structure Source where
  pool : String
  revision : String
  anchor : String
  flags : Nat
  actions : List Effect
  proof : String

structure Boundary where
  proof : String
  count : Nat
  instances : List (List (List String))
  description : String
  vkTranscript : String

private def bytes (s : String) : Option ByteArray :=
  (hexDecode? s).map (fun bs => ⟨bs.toArray⟩)

def Effect.decode (pool : Pool) (anchor : BaseField) (flags : UInt8) (a : Effect) :
    Option PublicInputs := do
  let cv ← Zcash.Primitives.Pallas.decodeBytes (← bytes a.cv)
  let rk ← Zcash.Primitives.Pallas.decodeBytes (← bytes a.rk)
  let epk ← Zcash.Primitives.Pallas.decodeBytes (← bytes a.epk)
  guard (rk ≠ .identity ∧ epk ≠ .identity)
  let nf ← Zcash.Primitives.Pallas.decodeField (← bytes a.nf)
  let cmx ← Zcash.Primitives.Pallas.decodeField (← bytes a.cmx)
  return ⟨anchor, cv, nf, rk, cmx, V6Projection.Body.enableSpends flags,
    V6Projection.Body.enableOutputs flags, pool.crossAddress .postNu63 flags⟩

/-- Read the original compressed points, not the verifier's affine columns. -/
def Source.input (s : Source) : Option Input := do
  guard (s.revision = "PostNu6_3")
  let pool ← match s.pool with
    | "orchard" => some Pool.orchard
    | "ironwood" => some Pool.ironwood
    | _ => none
  guard (s.flags < pool.rawFlagsBound ∧ s.flags % 4 ≠ 0)
  let anchor ← Zcash.Primitives.Pallas.decodeField (← bytes s.anchor)
  let actions ← s.actions.mapM (Effect.decode pool anchor s.flags.toUInt8)
  return ⟨.postNu63, actions, ← bytes s.proof⟩

/-- Bind the proof, count, column multiplicity and exact scalar encodings.
No reduction of a supplied integer can make a noncanonical cell match. -/
def Boundary.matchesInput (obs : Boundary) (b : Input) : Bool :=
  obs.count == b.actions.length && bytes obs.proof == some b.proof &&
  obs.instances.mapM (fun cols => cols.mapM (fun col => col.mapM hexDecode?)) ==
    some (List.ofFn fun p : Fin b.actions.length =>
      (b.columns postNu63 p).map (·.map (fun x => (scalarRepr x).toList)))

inductive Result where
  | unsupported | inputMismatch | keyMismatch | formalReject | formalAccept
  deriving DecidableEq

private def supported? (b : Input) : Option (PLift (Supported b)) :=
  if rev : b.revision = .postNu63 then
    if count : 0 < b.actions.length ∧ b.actions.length < 2 ^ 16 then
      if len : b.proof.size = 2720 + 2272 * b.actions.length then
        if domain : ∀ i ∈ b.actions, i.CircuitDomain .postNu63 then
          some ⟨⟨rev, count, len, domain⟩⟩
        else none
      else none
    else none
  else none

/-- The same check serves both comparison JSON and the original block parser. -/
def runInput (b : Input) (obs : Boundary) : Result := Id.run do
  let some h := supported? b | return .unsupported
  if !obs.matchesInput b then return .inputMismatch
  if obs.description != postNu63.description ||
      hexDecode? obs.vkTranscript != some (scalarRepr Fixture.capturedVkTranscriptRepr).toList then
    return .keyMismatch
  return if b.check h.down postNu63 then .formalAccept else .formalReject

def run (s : Source) (obs : Boundary) : Result :=
  match s.input with
  | none => .unsupported
  | some b => runInput b obs

def Boundary.Transcript (obs : Boundary) : Prop :=
  hexDecode? obs.vkTranscript = some (scalarRepr Fixture.capturedVkTranscriptRepr).toList

theorem runInput_sound {b : Input} {obs : Boundary} (ok : runInput b obs = .formalAccept) :
    Supported b ∧ obs.matchesInput b = true ∧ obs.description = postNu63.description ∧
      obs.Transcript ∧ b.Accepted postNu63 := by
  unfold runInput at ok
  cases hs : supported? b with
  | none => simp [hs] at ok
  | some h =>
    simp [hs] at ok
    split at ok
    · contradiction
    next hm =>
      split at ok
      · contradiction
      next hk =>
        have ha : b.check h.down postNu63 = true := by
          by_contra hn
          simp [hn] at ok
        exact ⟨h.down, by simpa using hm, by simpa using (not_or.mp hk).1,
          by simpa [Boundary.Transcript] using (not_or.mp hk).2, (Input.check_iff h.down _).mp ha⟩

theorem run_sound {s : Source} {obs : Boundary} (ok : run s obs = .formalAccept) :
    ∃ b, s.input = some b ∧ Supported b ∧ obs.matchesInput b = true ∧
      obs.description = postNu63.description ∧ obs.Transcript ∧ b.Accepted postNu63 := by
  unfold run at ok
  split at ok
  · contradiction
  next b h => exact ⟨b, h, runInput_sound ok⟩

end Zcash.Validation.Historical.Ironwood.Replay
