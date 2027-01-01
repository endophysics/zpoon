module

public import Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
public import Zcash.Primitives.Groth16.Verifier
import all Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
import all Zcash.Validation.Historical.SaplingGroth16.Route

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
open Zcash.Primitives Zcash.Validation.Historical
open Zcash.Validation.Historical.SaplingAuthorization (Rows)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Pools.Sapling.Statement (OutputInputs)
open RedJubjub (Wire Inputs SpendWire OutputWire DecodedSpend)

/-- A proof failure distinguishes the original proof's encoding from the
    pairing equation for the admitted point triple. An unavailable or wrong
    verification key cannot witness either case. -/
inductive ProofRefusal {k : SaplingCircuitKind} (key : Groth16.SelectedKey k)
    (inputs : k.Inputs) (raw : ByteArray) : Groth16.CheckError → Prop where
  | encoding (e : Groth16.DecodeError) (invalid : Groth16.decodeProof raw = .error e) :
      ProofRefusal key inputs raw (.proof e)
  | equation (proof : Groth16.Proof) (valid : proof.Valid) (original : proof.encode = raw)
      (invalid : ¬ Groth16.Groth16Equation key.key (Groth16.saplingExplicitInputs k inputs) proof) :
      ProofRefusal key inputs raw .equation

private theorem verify_bad {keys : SaplingGroth16.Keys} {k input raw why}
    (h : Groth16.checkSaplingProof (keys.get k) input raw = .error why) :
    keys.verify k input raw = .error why := by
  unfold SaplingGroth16.Keys.verify
  split <;> simp_all

private theorem verify_good {keys : SaplingGroth16.Keys} {k input raw}
    (h : keys.Computed k input raw) : keys.verify k input raw = .ok ⟨h⟩ := by
  change Groth16.checkSaplingProof (keys.get k) input raw = .ok () at h
  unfold SaplingGroth16.Keys.verify
  split <;> simp_all

theorem ProofRefusal.verify {keys : SaplingGroth16.Keys} {k input raw why}
    (source : ProofRefusal (keys.get k) input raw why) : keys.verify k input raw = .error why := by
  apply verify_bad
  cases source with
  | encoding e invalid => simp [Groth16.checkSaplingProof, invalid]
  | equation proof valid original invalid =>
    have decoded := Groth16.decodeProof_iff.mpr ⟨valid, original⟩
    have rejected := Bool.eq_false_iff.mpr (mt (Groth16.verify_iff (keys.get k).valid valid).mp invalid)
    simp [Groth16.checkSaplingProof, decoded, rejected]

/-- The selected row is preceded by both a wire prefix and its matching
    decoded vector. Nothing is required of the unstarted suffix. -/
inductive RefusedRows (valid : α → β → Prop) (bad : Nat → α → β → Error → Prop) :
    Nat → List α → List β → Error → Prop where
  | here : bad i a b why → RefusedRows valid bad i (a :: as) (b :: bs) why
  | later : valid a b → RefusedRows valid bad (i + 1) as bs why →
      RefusedRows valid bad i (a :: as) (b :: bs) why

private theorem checkRows_positive {R : α → β → Prop} {step : Nat → (a : α) → (b : β) → Except Error (PLift (R a b))}
    (good : ∀ i a b, R a b → ∃ out, step i a b = .ok out)
    {as bs} (rows : Rows R as bs) (start : Nat) : ∃ out, checkRows step start as bs = .ok out := by
  induction rows generalizing start with
  | nil => exact ⟨_, rfl⟩
  | @cons a b as bs valid _ ih =>
    obtain ⟨head, headOk⟩ := good start a b valid
    obtain ⟨tail, tailOk⟩ := ih (start + 1)
    exact ⟨⟨.cons head.down tail.down⟩, by simp [checkRows, headOk, tailOk, bind, Except.bind, pure, Except.pure]⟩

private theorem RefusedRows.check {R : α → β → Prop} {bad} {step : Nat → (a : α) → (b : β) → Except Error (PLift (R a b))}
    (good : ∀ i a b, R a b → ∃ out, step i a b = .ok out)
    (denied : ∀ i a b why, bad i a b why → step i a b = .error why)
    {i as bs why} (rows : RefusedRows R bad i as bs why) : checkRows step i as bs = .error why := by
  induction rows with
  | here bad => simp [checkRows, denied _ _ _ _ bad, bind, Except.bind]
  | @later a b i as bs why goodRow _ ih =>
    obtain ⟨head, headOk⟩ := good i a b goodRow
    simp [checkRows, headOk, ih, bind, Except.bind]

inductive SpendRefusal (keys : SaplingGroth16.Keys) (raw : ByteArray) :
    Nat → SpendWire → DecodedSpend → Error → Prop where
  | proof : ProofRefusal (keys.get .spend) x.val (s.proof.extract raw) e →
      SpendRefusal keys raw i s x (.proof false i e)
  | signature : Groth16.SaplingProofEquation (keys.get .spend) x.val (s.proof.extract raw) →
      ¬ Zcash.Primitives.RedJubjub.ProtocolValid .spendAuth x.val.rk s.message.val (s.signature.extract raw) →
      SpendRefusal keys raw i s x (.spend i)

inductive OutputRefusal (keys : SaplingGroth16.Keys) (raw : ByteArray) :
    Nat → OutputWire → OutputInputs → Error → Prop where
  | proof : ProofRefusal (keys.get .output) x (o.proof.extract raw) e →
      OutputRefusal keys raw i o x (.proof true i e)

/-- Local Sapling order is Spend proof, SpendAuth (per row), Output proofs,
    then Binding. The independent evidence mentions neither the returned
    local result nor a proof/signature oracle. -/
inductive Refuses (keys : SaplingGroth16.Keys) (w : Wire) : Error → Prop where
  | fields (e) (invalid : w.decode = .error e) : Refuses keys w .fields
  | spends (x : Inputs w) (decoded : w.decode = .ok x)
      (rows : RefusedRows (SpendValid keys w.raw) (SpendRefusal keys w.raw) 0 w.spends x.spends why) :
      Refuses keys w why
  | outputs (x : Inputs w) (decoded : w.decode = .ok x)
      (spends : Rows (SpendValid keys w.raw) w.spends x.spends)
      (rows : RefusedRows (OutputValid keys w.raw) (OutputRefusal keys w.raw) 0 w.outputs x.outputs why) :
      Refuses keys w why
  | binding (x : Inputs w) (decoded : w.decode = .ok x)
      (spends : Rows (SpendValid keys w.raw) w.spends x.spends)
      (outputs : Rows (OutputValid keys w.raw) w.outputs x.outputs)
      (invalid : ¬ Zcash.Primitives.RedJubjub.ProtocolValid .binding x.bindingPoint
        w.bindingMessage.val (w.binding.extract w.raw)) : Refuses keys w .binding

private def spendStep (keys : SaplingGroth16.Keys) (raw : ByteArray) (i : Nat) (s : SpendWire)
    (x : DecodedSpend) : Except Error (PLift (SpendValid keys raw s x)) := do
  let proof ← (keys.verify .spend x.val (s.proof.extract raw)).mapError (.proof false i)
  if valid : Zcash.Primitives.RedJubjub.verifyPoint (Zcash.Primitives.RedJubjub.Role.spendAuth.base)
      x.val.rk s.message.val (s.signature.extract raw) = true then
    return ⟨proof.down, (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp valid⟩
  else throw (.spend i)

private abbrev outputStep (keys : SaplingGroth16.Keys) (raw : ByteArray) (i : Nat) (o : OutputWire)
    (x : OutputInputs) : Except Error (PLift (OutputValid keys raw o x)) :=
  (keys.verify .output x (o.proof.extract raw)).mapError (.proof true i)

private theorem spendStep_ok {keys raw i s x} (v : SpendValid keys raw s x) :
    ∃ out, spendStep keys raw i s x = .ok out := by
  have signature := (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mpr v.2
  exact ⟨⟨v⟩, by simp [spendStep, verify_good v.1, signature, Except.mapError, bind, Except.bind, pure, Except.pure]⟩

private theorem outputStep_ok {keys raw i o x} (v : OutputValid keys raw o x) :
    ∃ out, outputStep keys raw i o x = .ok out := by
  exact ⟨⟨v⟩, by simp [outputStep, verify_good v, Except.mapError]⟩

private theorem SpendRefusal.run {keys raw i s x why} (h : SpendRefusal keys raw i s x why) :
    spendStep keys raw i s x = .error why := by
  cases h with
  | proof refused => simp [spendStep, refused.verify, Except.mapError, bind, Except.bind]
  | signature proved refused =>
    have proof := Groth16.checkSaplingProof_iff.mpr proved
    have signature := mt (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff .spendAuth x.val.rk
      s.message.val (s.signature.extract raw)).mp refused
    simp only [spendStep, verify_good (keys := keys) proof, signature, Except.mapError, bind, Except.bind, ↓reduceDIte]
    rfl

private theorem OutputRefusal.run {keys raw i o x why} (h : OutputRefusal keys raw i o x why) :
    outputStep keys raw i o x = .error why := by
  cases h with
  | proof refused => simp [outputStep, refused.verify, Except.mapError]

private theorem checkSteps (keys : SaplingGroth16.Keys) (w : Wire) :
    LocalSaplingCheck.check keys w = (do
      let x ← w.decode |>.mapError fun _ => .fields
      let spends ← checkRows (spendStep keys w.raw) 0 w.spends x.spends
      let outputs ← checkRows (outputStep keys w.raw) 0 w.outputs x.outputs
      if valid : Zcash.Primitives.RedJubjub.verifyPoint (Zcash.Primitives.RedJubjub.Role.binding.base)
          x.bindingPoint w.bindingMessage.val (w.binding.extract w.raw) = true then
        return ⟨x, spends.down, outputs.down,
          (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp valid⟩
      else throw .binding) := rfl

/-- Deterministic refusal by the production component, on this exact wire. -/
theorem Refuses.check {keys w why} (h : Refuses keys w why) : check keys w = .error why := by
  rw [checkSteps]
  cases h with
  | fields _ invalid => simp [invalid, Except.mapError, bind, Except.bind]
  | spends x decoded rows =>
    have refused := rows.check (step := spendStep keys w.raw) (fun _ _ _ => spendStep_ok)
      (fun _ _ _ _ => SpendRefusal.run)
    simp [decoded, refused, Except.mapError, bind, Except.bind]
  | outputs x decoded spends rows =>
    obtain ⟨_, spendsOk⟩ := checkRows_positive (step := spendStep keys w.raw)
      (fun _ _ _ => spendStep_ok) spends 0
    have refused := rows.check (step := outputStep keys w.raw) (fun _ _ _ => outputStep_ok)
      (fun _ _ _ _ => OutputRefusal.run)
    simp [decoded, spendsOk, refused, Except.mapError, bind, Except.bind]
  | binding x decoded spends outputs invalid =>
    obtain ⟨_, spendsOk⟩ := checkRows_positive (step := spendStep keys w.raw)
      (fun _ _ _ => spendStep_ok) spends 0
    obtain ⟨_, outputsOk⟩ := checkRows_positive (step := outputStep keys w.raw)
      (fun _ _ _ => outputStep_ok) outputs 0
    have refused := mt (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff .binding x.bindingPoint
      w.bindingMessage.val (w.binding.extract w.raw)).mp invalid
    simp only [decoded, spendsOk, outputsOk, refused, Except.mapError, bind, Except.bind, ↓reduceDIte]
    rfl

theorem Refuses.run {keys owner job site why} (selected : select job = .ok (some site))
    (source : Refuses keys site.wire why) : run keys owner job = .error why := by
  simp [LocalSaplingCheck.run, selected, source.check, bind, Except.bind]

end Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
