import Zcash.Primitives.Ironwood.Deployment.Earlier

/-! Revision-selected deterministic Orchard/Ironwood verification. An `Input`
comes from a source occurrence whose authorized era is checked by the caller.
Neither the key nor the proof-span policy can be supplied by a proof producer.
This interface verifies original bytes; it does not extract witnesses. -/
namespace Zcash.Primitives.Ironwood.Selected

open Zcash.Snark Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (CircuitRevision SourceProofLength)
open Zcash.Primitives.Pallas (toField)

local instance : Inhabited VestaG := ⟨0⟩

/-- The selected key, public parameters, and query geometry do not depend on
how many Actions share one proof. -/
def parameters : CircuitRevision → Parameters
  | .insecurePreNu62 => Deployment.Earlier.insecurePreNu62
  | .fixedPostNu62 => Deployment.Earlier.fixedPostNu62
  | .postNu63 => postNu63

theorem shape_count (r : CircuitRevision) (n : Nat) : ((parameters r).shape n).numProofs = n := rfl

theorem shape_fixed (r : CircuitRevision) (m n : Nat) :
    ((parameters r).shape m).toCircuitShape = ((parameters r).shape n).toCircuitShape ∧
      ((parameters r).shape m).numPointSets = ((parameters r).shape n).numPointSets := ⟨rfl, rfl⟩

/-- All three captured geometries have the same encoded *prefix* length.
For the original revision this is not a requirement on the full proof span. -/
theorem parsedLength (r : CircuitRevision) (n : Nat) :
    proofLength ((parameters r).shape n) = 2720 + 2272 * n := by
  cases r <;> exact proofLength_eq n

def reader : CircuitRevision → ProofSpanReader
  | .insecurePreNu62 => .prefix
  | .fixedPostNu62 | .postNu63 => .exact

/-- The revision's outer proof-size policy after bounding the payload by the
original wire span. It does not certify canonical outer wire framing. -/
def SpanLength (r : CircuitRevision) (n len : Nat) : Prop :=
  match r with
  | .insecurePreNu62 => True
  | .fixedPostNu62 | .postNu63 => SourceProofLength n len

instance (r : CircuitRevision) (n len : Nat) : Decidable (SpanLength r n len) := by
  cases r <;> unfold SpanLength SourceProofLength <;> infer_instance

/-- Coverage depends on source representation and the positive Action-count
bound, not on whether the supplied proof could be valid. -/
structure InDomain (b : Input) : Prop where
  count : 0 < b.actions.length ∧ b.actions.length < 2 ^ 16
  rows : ∀ i ∈ b.actions, i.CircuitDomain b.revision

instance (b : Input) : Decidable (InDomain b) :=
  decidable_of_iff ((0 < b.actions.length ∧ b.actions.length < 2 ^ 16) ∧
    ∀ i ∈ b.actions, PublicInputs.CircuitDomain i b.revision)
    ⟨fun ⟨n, rows⟩ => ⟨n, rows⟩, fun h => ⟨h.count, h.rows⟩⟩

structure Supported (b : Input) : Prop where
  domain : InDomain b
  length : SpanLength b.revision b.actions.length b.proof.size

instance (b : Input) : Decidable (Supported b) :=
  decidable_of_iff (InDomain b ∧ SpanLength b.revision b.actions.length b.proof.size)
    ⟨fun ⟨dom, len⟩ => ⟨dom, len⟩, fun h => ⟨h.domain, h.length⟩⟩

/-- Uses only the source statement (nine or ten logical cells per Action),
with the supplied original proof bytes untouched. -/
def Accepted (b : Input) : Prop :=
  let k := parameters b.revision
  k.AcceptsWith (reader b.revision) b.actions.length (b.columns k) b.proof.data.toList

def check (b : Input) : Bool :=
  let k := parameters b.revision
  decide (Supported b) &&
    k.checkWith (reader b.revision) b.actions.length (b.columns k) b.proof.data.toList

theorem check_iff {b : Input} : check b = true ↔ Supported b ∧ Accepted b := by
  simp [check, Accepted, Parameters.checkWith_iff]

/-- Every acceptance retains the entire source payload and identifies exactly
which part the transcript reader consumed. -/
theorem Accepted.originalSpan {b : Input} (ok : Accepted b) :
    let s := (parameters b.revision).shape b.actions.length
    ∃ ps rest, (readProof? s).run b.proof.data.toList = some (ps, rest) ∧
      (reader b.revision).Allows rest ∧ b.proof.data.toList = serializeProof ps ++ rest ∧
      b.proof.size = 2720 + 2272 * b.actions.length + rest.length := by
  obtain ⟨ps, rest, run, allowed, eq, len⟩ := Parameters.AcceptsWith.span ok
  rw [parsedLength, Array.length_toList] at len
  exact ⟨ps, rest, run, allowed, eq, len⟩

/-- The existing modern certificate and its exact reader remain applicable. -/
theorem postNu63_iff {b : Input} (r : b.revision = .postNu63) :
    Supported b ∧ Accepted b ↔ Ironwood.Supported b ∧ b.Accepted postNu63 := by
  have support : Supported b ↔ Ironwood.Supported b := by
    constructor
    · intro h
      exact ⟨r, h.domain.count, by simpa [r, SpanLength] using h.length,
        by simpa [r] using h.domain.rows⟩
    · intro h
      exact ⟨⟨h.count, by simpa [r] using h.domain⟩, by simpa [r, SpanLength] using h.length⟩
  unfold Accepted
  dsimp only
  rw [support, r]
  exact and_congr_right (fun _ => postNu63.acceptsWith_exact _ _ _)

/-- Every source column has precisely the logical arity, including absence
of the cross-address cell for both earlier revisions. -/
theorem logicalWidths {b : Input} (dom : InDomain b) (p : Fin b.actions.length) :
    (b.columns (parameters b.revision) p).map List.length = [instanceArity b.revision] := by
  change [((b.actions.get p).instanceValues.map toField).length] = _
  rw [List.length_map, PublicInputs.instanceValues_length (dom.rows _ (List.get_mem b.actions p))]

private def sdkColumn (r : CircuitRevision) (xs : List Fp) : List Fp :=
  match r with
  | .insecurePreNu62 | .fixedPostNu62 => xs ++ [0]
  | .postNu63 => xs

/-- The SDK's private tenth row is zero before NU6.3, not an additional source
field. The verifier uses the logical column; this is its SDK representation. -/
def sdkColumns (b : Input) : RawInstances ((parameters b.revision).shape b.actions.length) Fp :=
  fun p => [sdkColumn b.revision ((b.actions.get p).instanceValues.map toField)]

theorem sdkWidths {b : Input} (dom : InDomain b) (p : Fin b.actions.length) :
    (sdkColumns b p).map List.length = [10] := by
  have n := PublicInputs.instanceValues_length (dom.rows _ (List.get_mem b.actions p))
  change [(sdkColumn b.revision ((b.actions.get p).instanceValues.map toField)).length] = _
  cases r : b.revision <;> simpa [sdkColumn, r, instanceArity] using n

private theorem commit_append_zero (xs : List Fp) :
    Fixture.commitLagrange (xs ++ [0]) = Fixture.commitLagrange xs := by
  unfold Fixture.commitLagrange
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  have hmap : (List.range xs.length).map
      (fun i => ((xs ++ [0]).getD i 0).val • Fixture.capturedUrsGLagrange.getD i 0) =
      (List.range xs.length).map (fun i => (xs.getD i 0).val • Fixture.capturedUrsGLagrange.getD i 0) :=
    List.map_congr_left (fun i hi => by rw [List.getD_append _ _ _ _ (List.mem_range.mp hi)])
  rw [hmap]
  simp

/-- The entire commitment used in both the transcript and opening equation is
unchanged by the SDK's zero padding, including the default blind. -/
theorem sdkColumn_commit (r : CircuitRevision) (xs : List Fp) :
    (parameters r).commit (sdkColumn r xs) = (parameters r).commit xs := by
  cases r
  · exact commit_append_zero xs
  · exact commit_append_zero xs
  · rfl

private theorem sdk_commit (b : Input) (p : Fin b.actions.length) (c : Nat) :
    (parameters b.revision).commit ((sdkColumns b p).getD c []) =
      (parameters b.revision).commit ((b.columns (parameters b.revision) p).getD c []) := by
  cases c with
  | zero => exact sdkColumn_commit _ _
  | succ c => rfl

private theorem singleColumnFits (b : Input) (f : Fin b.actions.length → List Fp)
    (bounds : ∀ p, (f p).length ≤ 10) :
    ∃ v, validateInstances? (shape := (parameters b.revision).shape b.actions.length)
      (parameters b.revision).vk (fun p => [f p]) = some v ∧ v.columns = fun p => [f p] := by
  have nc : (parameters b.revision).circuit.numInstanceColumns = 1 := by cases b.revision <;> rfl
  have rows : 10 ≤ instanceUsableRows (shape := (parameters b.revision).shape b.actions.length)
      (parameters b.revision).vk := by
    change 10 ≤ (parameters b.revision).vk.n - ((parameters b.revision).vk.blindingFactors + 1)
    cases b.revision <;> decide
  have count : InstancesHaveExpectedColumnCount (shape := (parameters b.revision).shape b.actions.length)
      (fun p => [f p]) := fun _ => nc.symm
  have fit : InstanceColumnsFit (shape := (parameters b.revision).shape b.actions.length)
      (parameters b.revision).vk (fun p => [f p]) := by
    intro p c
    have hc : c.val = 0 := Nat.lt_one_iff.mp c.isLt
    have eq : c = 0 := Fin.ext hc
    subst c
    exact (bounds p).trans rows
  exact ⟨⟨_, count, fit⟩, by simp [validateInstances?, count, fit], rfl⟩

/-- Both directions of the SDK instance bridge, including validation of both
representations. It does not merely transport a digest or assert that the
padded vector must be accepted. -/
theorem sdk_accepts_iff {b : Input} (dom : InDomain b) :
    (parameters b.revision).AcceptsWith (reader b.revision) b.actions.length
      (sdkColumns b) b.proof.data.toList ↔ Accepted b := by
  let k := parameters b.revision
  obtain ⟨a, ha, ea⟩ := singleColumnFits b
      (fun p => (b.actions.get p).instanceValues.map toField) (by
        intro p
        rw [List.length_map, PublicInputs.instanceValues_length (dom.rows _ (List.get_mem b.actions p))]
        cases b.revision <;> decide)
  obtain ⟨v, hv, ev⟩ := singleColumnFits b
      (fun p => sdkColumn b.revision ((b.actions.get p).instanceValues.map toField)) (by
        intro p
        exact (List.cons.inj (sdkWidths dom p)).1.le)
  have commits : v.commitments (parameters b.revision).commit =
      a.commitments (parameters b.revision).commit := by
    funext p c
    unfold ValidatedInstances.commitments
    rw [ev, ea]
    exact sdk_commit b p c
  unfold Accepted Parameters.AcceptsWith
  dsimp only
  change (∃ w, validateInstances? k.vk (sdkColumns b) = some w ∧ _) ↔
    (∃ w, validateInstances? k.vk (b.columns k) = some w ∧ _)
  rw [show validateInstances? k.vk (sdkColumns b) = some v from hv,
    show validateInstances? k.vk (b.columns k) = some a from ha]
  simp only [Option.some.injEq, exists_eq_left', commits]

/-- On a represented source statement the local Boolean decides exactly the
revision's size policy and the reader/equation on its SDK representation. -/
theorem check_sdk_iff {b : Input} (dom : InDomain b) :
    check b = true ↔ SpanLength b.revision b.actions.length b.proof.size ∧
      (parameters b.revision).AcceptsWith (reader b.revision) b.actions.length
        (sdkColumns b) b.proof.data.toList := by
  rw [check_iff, sdk_accepts_iff dom]
  exact and_congr_left (fun _ => ⟨Supported.length, fun len => ⟨dom, len⟩⟩)

end Zcash.Primitives.Ironwood.Selected
