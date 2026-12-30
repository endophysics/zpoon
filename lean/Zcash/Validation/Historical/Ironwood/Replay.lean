import Zcash.Validation.Historical.Ironwood.Local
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

def Boundary.Transcript (obs : Boundary) : Prop :=
  hexDecode? obs.vkTranscript = some (scalarRepr Fixture.capturedVkTranscriptRepr).toList

/-- The legacy comparison protocol checks boundary association before calling
the same proof engine as local acceptance. Its verdicts and priority are unchanged. -/
def runInput (b : Input) (obs : Boundary) : Result :=
  letI := Local.supported? b
  letI : Decidable obs.Transcript := by unfold Boundary.Transcript; infer_instance
  if h : Supported b then
    if obs.matchesInput b then
      if obs.description = postNu63.description ∧ obs.Transcript then
        if b.check h postNu63 then .formalAccept else .formalReject
      else .keyMismatch
    else .inputMismatch
  else .unsupported

def run (s : Source) (obs : Boundary) : Result :=
  match s.input with
  | none => .unsupported
  | some b => runInput b obs

theorem runInput_iff {b : Input} {obs : Boundary} :
    runInput b obs = .formalAccept ↔ Supported b ∧ obs.matchesInput b = true ∧
      obs.description = postNu63.description ∧ obs.Transcript ∧ b.Accepted postNu63 := by
  unfold runInput
  split
  · rename_i h
    by_cases columns : obs.matchesInput b = true
    · by_cases key : obs.description = postNu63.description ∧ obs.Transcript
      · simp [columns, key.1, key.2, h, ← Input.check_iff h postNu63]
      · simp [columns, key, h, ← and_assoc]
    · simp [columns]
  · simp_all

theorem runInput_sound {b : Input} {obs : Boundary} (ok : runInput b obs = .formalAccept) :
    Supported b ∧ obs.matchesInput b = true ∧ obs.description = postNu63.description ∧
      obs.Transcript ∧ b.Accepted postNu63 :=
  runInput_iff.mp ok

theorem runInput_iff_local {b : Input} {obs : Boundary} :
    runInput b obs = .formalAccept ↔ obs.matchesInput b = true ∧
      obs.description = postNu63.description ∧ obs.Transcript ∧ Local.check b = .accepted := by
  rw [runInput_iff, Local.check_iff]
  tauto

theorem run_sound {s : Source} {obs : Boundary} (ok : run s obs = .formalAccept) :
    ∃ b, s.input = some b ∧ Supported b ∧ obs.matchesInput b = true ∧
      obs.description = postNu63.description ∧ obs.Transcript ∧ b.Accepted postNu63 := by
  unfold run at ok
  split at ok
  · contradiction
  next b h => exact ⟨b, h, runInput_sound ok⟩

end Zcash.Validation.Historical.Ironwood.Replay
