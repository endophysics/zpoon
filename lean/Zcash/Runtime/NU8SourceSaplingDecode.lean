module

public import Zcash.Runtime.NU8SelectedEvidence
import all Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan
import all Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Runtime.NU8HistoricalLocalSaplingSource

@[expose] public section

namespace Zcash.Runtime.NU8SourceSapling
open Zcash.Experimental.NU8.Acceptance
open Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.SaplingAuthorization (Rows SpendSource OutputSource)
open Zcash.Validation

private theorem originalSpend {anchor s x} (src : SpendSource Coordinates.group anchor s x) :
    Historical.RedJubjub.spend anchor s = .ok ⟨x,src⟩ := by
  unfold Historical.RedJubjub.spend
  rw [Historical.SaplingGroth16.point_exact src.cv, Historical.SaplingGroth16.point_exact src.rk]
  simp only [Except.mapError, bind, Except.bind]
  split
  · rename_i miss; rw [src.shared] at miss; cases miss
  · rename_i a picked
    have eq := Option.some.inj (picked.symm.trans src.shared)
    have nf := src.nullifier
    cases x
    simp_all [pure, Except.pure]

private theorem originalOutput {o x} (src : OutputSource Coordinates.group o x) :
    Historical.RedJubjub.output o = .ok ⟨x,src⟩ := by
  unfold Historical.RedJubjub.output
  rw [Historical.SaplingGroth16.point_exact src.cv, Historical.SaplingGroth16.point_exact src.ephemeral]
  simp only [Except.mapError, bind, Except.bind]
  split
  · rename_i miss; rw [src.cmu] at miss; cases miss
  · rename_i a picked
    have eq := Option.some.inj (picked.symm.trans src.cmu)
    cases x
    simp_all [pure, Except.pure]

private theorem readRows_exact {R : α → β → Prop} {read : (x : α) → Except ε {y : β // R x y}}
    (each : ∀ x y (r : R x y), read x = .ok ⟨y,r⟩) {xs ys} (rows : Rows R xs ys) :
    RedJubjub.readRows read xs = .ok ⟨ys,rows⟩ := by
  induction rows with
  | nil => rfl
  | cons h _ ih => simp [RedJubjub.readRows, each _ _ h, ih, bind, Except.bind, pure, Except.pure]

/-- Canonical source fields, with every original row, determine the actual
local decoder result. No proof or signature judgment is needed here. -/
theorem decode_of_source {w : RedJubjub.Wire} (x : RedJubjub.Inputs w) : w.decode = .ok x := by
  have ss := readRows_exact (read := RedJubjub.decodeSpend w.anchor) (by
    intro s i src
    simp [RedJubjub.decodeSpend, originalSpend src, bind, Except.bind, pure, Except.pure]) x.spendSource
  have os := readRows_exact (read := fun o : RedJubjub.OutputWire => Historical.RedJubjub.output o.effect)
    (fun _ _ => originalOutput) x.outputSource
  cases x
  simp [RedJubjub.Wire.decode, ss, os, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem scalar_of_output {xs ys}
    (rows : Rows (fun o : RedJubjub.OutputWire => OutputSource Coordinates.group o.effect) xs ys)
    {o : RedJubjub.OutputWire} (mem : o ∈ xs) : ∃ f, decodeBase o.effect.cmu = some f := by
  induction rows with
  | nil => simp at mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,h.cmu⟩
    · exact ih tail

/-- A noncanonical output field at any original position is refused before
checking proofs or signatures, including when a previous row is malformed. -/
theorem check_malformed_output {w : RedJubjub.Wire} {o : RedJubjub.OutputWire}
    (original : o ∈ w.outputs) (malformed : decodeBase o.effect.cmu = none)
    (keys : Historical.SaplingGroth16.Keys) :
    LocalSaplingCheck.check keys w = .error .fields := by
  cases h : w.decode with
  | ok x =>
    obtain ⟨_,canonical⟩ := scalar_of_output x.outputSource original
    rw [malformed] at canonical
    cases canonical
  | error e => simp [LocalSaplingCheck.check,h,Except.mapError,bind,Except.bind]

end Zcash.Runtime.NU8SourceSapling
