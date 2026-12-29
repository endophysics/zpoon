module

public import Zcash.Pools.Sapling.Circuit.WitnessFillProof
public import Zcash.Pools.Sapling.Circuit.SystemPorts

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessFamily

open R1CS Statement Statement.Jubjub

/-- The selected builder consumes only semantic opening data, including the
    additional representative choices for Spend. -/
def Data : SaplingCircuitKind → Type
  | .spend => SpendWitness × WitnessFill.Currents
  | .output => OutputWitness

def build : {kind : SaplingCircuitKind} → Artifact.Validated kind → kind.Inputs →
    Data kind → Except WitnessFill.Error Assignment
  | .output, a, i, w => WitnessFill.output a i w
  | .spend, a, i, (w, reps) => WitnessFill.spend a i w reps

/-- A fixed basis is checked once, not as a condition on any new opening.
    `generated` forbids supplying advice or a recorded SDK assignment as the
    source of the basis. `checked` validates that one generated point. -/
structure Basis {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) where
  input : kind.Inputs
  data : Data kind
  assignment : Assignment
  generated : build artifact input data = .ok assignment
  checked : artifact.checkInput input assignment = true

def Basis.create {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) (input : kind.Inputs)
    (data : Data kind) : Option (Basis artifact) :=
  match h : build artifact input data with
  | .error _ => none
  | .ok a => if he : artifact.checkInput input a = true then some ⟨input, data, a, h, he⟩ else none

theorem Basis.satisfied {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    (b : Basis artifact) : Satisfied artifact.system b.assignment :=
  ((artifact.checkInput_eq_true _ _).mp b.checked).2

theorem Basis.primary {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    (b : Basis artifact) : b.assignment.publicInputs = kind.primary b.input :=
  ((artifact.checkInput_eq_true _ _).mp b.checked).1

/-- A replacement lane owns one contiguous set of auxiliary allocations and
    one contiguous public span. Boundaries are verified on the literal rows. -/
structure Cut where
  auxStart : Nat
  auxEnd : Nat
  primaryStart : Nat
  primaryEnd : Nat

def Cut.owns (cut : Cut) : Var → Bool
  | .aux j => cut.auxStart ≤ j && j < cut.auxEnd
  | .primary j => cut.primaryStart ≤ j && j < cut.primaryEnd

def valueLane : SaplingCircuitKind → Cut
  | .output => ⟨255, 1263, 1, 3⟩
  | .spend => ⟨28067, 29075, 3, 5⟩

def keyLane : SaplingCircuitKind → Cut
  | .output => ⟨2058, 5575, 3, 5⟩
  | .spend => ⟨21, 1029, 1, 3⟩

def touches (cut : Cut) (row : Constraint) : Bool :=
  row.a.any (cut.owns ∘ Term.var) || row.b.any (cut.owns ∘ Term.var) ||
    row.c.any (cut.owns ∘ Term.var)

def stitch {kind : SaplingCircuitKind} (base value key : Assignment) (x : Var) : Fr :=
  if (valueLane kind).owns x then value.get x
  else if (keyLane kind).owns x then key.get x
  else base.get x

def rowSource {kind : SaplingCircuitKind} (base value key : Assignment) (r : Constraint) : Assignment :=
  if touches (valueLane kind) r then value
  else if touches (keyLane kind) r then key
  else base

def agreeRow (r : Constraint) (left right : Var → Fr) : Bool :=
  let t := fun v : Term => decide (left v.var = right v.var)
  r.a.all t && r.b.all t && r.c.all t

theorem agreeRow_holds (r : Constraint) (left right : Var → Fr) (h : agreeRow r left right = true) :
    r.Holds left ↔ r.Holds right := by
  simp only [agreeRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [Constraint.Holds, LC.eval_congr_on _ _ _ h.1.1,
    LC.eval_congr_on _ _ _ h.1.2, LC.eval_congr_on _ _ _ h.2]

/-- Finite catalogue validation checks only the fixed bases' shared ports.
    It compares no products, hash outputs or validity predicates of the
    subsequently requested witness. -/
def checkFactor {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (base value key : Basis artifact) : Bool :=
  artifact.system.rows.all fun r =>
    agreeRow r (stitch (kind := kind) base.assignment value.assignment key.assignment)
      (rowSource (kind := kind) base.assignment value.assignment key.assignment r).get

def combinedInput : {kind : SaplingCircuitKind} → kind.Inputs → kind.Inputs → kind.Inputs → kind.Inputs
  | .output, base, value, key => ⟨value.cv, base.cmu, key.ephemeralKey⟩
  | .spend, base, value, key => ⟨base.anchor, value.cv, base.nullifier, key.rk⟩

def combinedData : {kind : SaplingCircuitKind} → Data kind → Data kind → Data kind → Data kind
  | .output, base, value, key =>
    { base with valueRandomness := value.valueRandomness, ephemeralSecret := key.ephemeralSecret }
  | .spend, (base, reps), (value, _), (key, _) =>
    ({ base with valueRandomness := value.valueRandomness, randomizer := key.randomizer }, reps)

/-- Axis compatibility identifies only semantic inputs: the value opening
    must commit the same hidden value; the Output key is relative to the
    same diversified base and Spend uses the same authorization point. -/
def Compatible : {kind : SaplingCircuitKind} → Data kind → Data kind → Data kind → Prop
  | .output, base, value, key => base.value = value.value ∧ base.diversifiedBase = key.diversifiedBase
  | .spend, (base, _), (value, _), (key, _) => base.value = value.value ∧ base.authorizationKey = key.authorizationKey

def Meaning : {kind : SaplingCircuitKind} → kind.Inputs → Data kind → Prop
  | .output, i, w => WitnessFill.OutputDomain i w
  | .spend, i, (w, reps) => WitnessFill.SpendDomain i w reps

/-- Recombination changes precisely the independent commitment/authority
    attributes. The path (with its exact representative choices) is from the
    base; there is no recomputation of a membership or note witness. -/
theorem combined_meaning {kind : SaplingCircuitKind} (base value key : kind.Inputs)
    (b v k : Data kind) (hb : Meaning base b) (hv : Meaning value v) (hk : Meaning key k)
    (ports : Compatible b v k) :
    Meaning (combinedInput base value key) (combinedData b v k) := by
  cases kind with
  | output =>
    obtain ⟨eqv, eqk⟩ := ports
    obtain ⟨bi, bw, br⟩ := hb
    obtain ⟨vi, _, vr⟩ := hv
    obtain ⟨ki, _, kr⟩ := hk
    exact ⟨⟨vi.1, ki.2⟩, bw, br.noteCommitment,
      by simpa only [combinedInput, combinedData, eqv] using vr.valueCommitment,
      br.baseNonSmall, by simpa only [combinedInput, combinedData, eqk] using kr.ephemeralIntegrity⟩
  | spend =>
    obtain ⟨b, brs⟩ := b
    obtain ⟨v, vrs⟩ := v
    obtain ⟨k, krs⟩ := k
    obtain ⟨eqv, eqk⟩ := ports
    obtain ⟨⟨bi, bw, br⟩, bp⟩ := hb
    obtain ⟨⟨vi, _, vr⟩, _⟩ := hv
    obtain ⟨⟨ki, _, kr⟩, _⟩ := hk
    refine ⟨⟨⟨vi.1, ki.2⟩, bw, br.noteCommitment, br.pathValidity, ?_, br.baseNonSmall,
      br.authorizationNonSmall, br.nullifierIntegrity, ?_, br.addressIntegrity⟩, bp⟩
    · simpa only [combinedInput, combinedData, eqv] using vr.valueCommitment
    · simpa only [combinedInput, combinedData, eqk] using kr.spendAuthority

/-- Each pair of fixed catalogue axes has an independently checked boundary
    match. The domain for a new instance is mathematical: choose one entry
    on each axis and combine the semantic fields, not alternative proofs or
    assignments for the new instance. -/
structure Catalogue {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (values keys : Nat) where
  base : Basis artifact
  value : Fin values → Basis artifact
  key : Fin keys → Basis artifact
  ports : ∀ v k, Compatible base.data (value v).data (key k).data
  factors : ∀ v k, checkFactor artifact base (value v) (key k) = true

def Catalogue.input {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys) :
    kind.Inputs := combinedInput cat.base.input (cat.value v).input (cat.key k).input

def Catalogue.data {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys) :
    Data kind := combinedData cat.base.data (cat.value v).data (cat.key k).data

def Catalogue.lookup {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys) :
    Var → Fr := stitch (kind := kind) cat.base.assignment (cat.value v).assignment (cat.key k).assignment

def Catalogue.assignment {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys) : Assignment :=
  System.materialize (cat.input v k) artifact.system.auxCount (cat.lookup v k)

theorem Basis.get_public {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    (b : Basis artifact) (j : Nat) (hj : j < (kind.primary b.input).length) :
    (kind.primary b.input)[j]? = some (b.assignment.get (.primary j)) := by
  rw [← b.primary] at hj ⊢
  simp only [Assignment.publicInputs, Array.length_toList] at hj
  simp [Assignment.publicInputs, Assignment.get, Array.getElem?_eq_getElem hj]

theorem combined_public {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    (base value key : Basis artifact) :
    System.PublicWiring kind (combinedInput base.input value.input key.input)
      (stitch (kind := kind) base.assignment value.assignment key.assignment) := by
  intro j hj
  rw [kind.primary_length] at hj
  have p (b : Basis artifact) := b.get_public j (b.input |> fun i => by simpa using hj)
  cases kind with
  | output =>
    have hj' : j < 6 := hj
    interval_cases j <;> simp [stitch, Cut.owns, valueLane, keyLane, combinedInput,
      SaplingCircuitKind.primary, SaplingCircuitKind.instances, OutputInputs.instanceValues] at p ⊢ <;>
      first | exact p base | exact p value | exact p key
  | spend =>
    have hj' : j < 8 := hj
    interval_cases j <;> simp [stitch, Cut.owns, valueLane, keyLane, combinedInput,
      SaplingCircuitKind.primary, SaplingCircuitKind.instances, SpendInputs.instanceValues] at p ⊢ <;>
      first | exact p base | exact p value | exact p key

theorem Catalogue.construct {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys) :
    (cat.assignment v k).publicInputs = kind.primary (cat.input v k) ∧
      Satisfied artifact.system (cat.assignment v k) := by
  have hp := combined_public cat.base (cat.value v) (cat.key k)
  have get_agrees (x : Var) (hx : x.InBounds artifact.system.primaryCount artifact.system.auxCount) :
      (cat.assignment v k).get x = cat.lookup v k x := by
    rw [artifact.primaryCount] at hx
    exact System.materialize_agrees _ _ _ hp hx
  refine ⟨Assignment.publicInputs_forInput .., artifact.wellFormed, ?_, ?_⟩
  · simp [Catalogue.assignment, System.materialize, Assignment.forInput, Assignment.Fits,
      SaplingCircuitKind.primary, artifact.primaryCount]
  · intro r hr
    rw [r.holds_congr_on _ _ _ _ (artifact.wellFormed.2 r hr) get_agrees]
    have h := List.all_eq_true.mp (cat.factors v k) r hr
    apply (agreeRow_holds _ _ _ h).mpr
    unfold rowSource
    split
    · exact (cat.value v).satisfied.2.2 r hr
    · split
      · exact (cat.key k).satisfied.2.2 r hr
      · exact cat.base.satisfied.2.2 r hr

/-- The basis meanings imply the independently stated mathematical meaning
    of each fresh opening in the catalogue. -/
theorem Catalogue.meaning {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys)
    (hb : Meaning cat.base.input cat.base.data)
    (hv : Meaning (cat.value v).input (cat.value v).data)
    (hk : Meaning (cat.key k).input (cat.key k).data) :
    Meaning (cat.input v k) (cat.data v k) :=
  combined_meaning _ _ _ _ _ _ hb hv hk (cat.ports v k)

theorem map_auxSpan {α : Type} (f g : Var → α) (first width : Nat)
    (agree : ∀ j, first ≤ j → j < first+width → f (.aux j) = g (.aux j)) :
    (auxSpan first width).toList.map f = (auxSpan first width).toList.map g := by
  apply List.map_congr_left
  intro v hv
  simp only [auxSpan, Vector.toList_ofFn, List.mem_ofFn] at hv
  obtain ⟨j, rfl⟩ := hv
  have hj := j.isLt
  exact agree _ (by omega) (by omega)

theorem read_auxSpan (f g : Var → Fr) (first width : Nat)
    (agree : ∀ j, first ≤ j → j < first+width → f (.aux j) = g (.aux j)) :
    readWord f (auxSpan first width) = readWord g (auxSpan first width) := by
  simp only [readWord, ← List.map_map (f := f), ← List.map_map (f := g), map_auxSpan _ _ _ _ agree]

/-- At the fresh Output all six projected opening fields come from their
    prescribed axes, including the uninterpreted recipient word. -/
theorem stitch_output_projection (base value key : Assignment) :
    outputWitness (stitch (kind := .output) base value key) =
      combinedData (kind := .output) (outputWitness base.get) (outputWitness value.get)
        (outputWitness key.get) := by
  let f := stitch (kind := .output) base value key
  have val := read_auxSpan f base.get 0 64 (by
    intro j h0 hj
    have e1 : ¬ 255 ≤ j := by omega
    have e2 : ¬ 2058 ≤ j := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, e2])
  have rcv := read_auxSpan f value.get 255 252 (by
    intro j h0 hj
    have e1 : j < 1263 := by omega
    simp [f, stitch, valueLane, Cut.owns, h0, e1])
  have rcm := read_auxSpan f base.get 6813 252 (by
    intro j h0 _
    have e1 : ¬ j < 1263 := by omega
    have e2 : ¬ j < 5575 := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, e2])
  have esk := read_auxSpan f key.get 2058 252 (by
    intro j h0 hj
    have e1 : ¬ j < 1263 := by omega
    have e2 : j < 5575 := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, h0, e2])
  have word := read_auxSpan f base.get 5575 256 (by
    intro j h0 _
    have e1 : ¬ j < 1263 := by omega
    have e2 : ¬ j < 5575 := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, e2])
  have gd : (adjacentPair 1263).read f = (adjacentPair 1263).read base.get := by
    rfl
  change outputWitness f = _
  simp [outputWitness, OutputLayout.witness, outputLayout, combinedData, val, rcv, rcm, esk, word, gd]

theorem readWord_map_eq (f g : Var → Fr) (ws : Vector Var width)
    (h : ws.toList.map f = ws.toList.map g) : readWord f ws = readWord g ws := by
  simp only [readWord, ← List.map_map (f := f), ← List.map_map (f := g), h]

/-- At the fresh Spend the position, both directed representatives and all
    note/authority fields not owned by an axis remain from the base. -/
theorem stitch_spend_projection (base value key : Assignment) :
    let f := stitch (kind := .spend) base value key
    (spendWitness f, spendLayout.merkle.map (·.readCurrent f)) =
      combinedData (kind := .spend)
        (spendWitness base.get, spendLayout.merkle.map (·.readCurrent base.get))
        (spendWitness value.get, spendLayout.merkle.map (·.readCurrent value.get))
        (spendWitness key.get, spendLayout.merkle.map (·.readCurrent key.get)) := by
  let f := stitch (kind := .spend) base value key
  have large j (h : 29075 ≤ j) : f (.aux j) = base.get (.aux j) := by
    have e1 : ¬ j < 29075 := by omega
    have e2 : ¬ j < 1029 := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, e2]
  have middle j (hl : 1029 ≤ j) (hh : j < 28067) : f (.aux j) = base.get (.aux j) := by
    have e1 : ¬ 28067 ≤ j := by omega
    have e2 : ¬ j < 1029 := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, e2]
  have val := read_auxSpan f base.get 27812 64 (fun j hl hh => middle j (by omega) (by omega))
  have nsk := read_auxSpan f base.get 1029 252 (fun j hl hh => middle j (by omega) (by omega))
  have rcm := read_auxSpan f base.get 31605 252 (fun j hl _ => large j (by omega))
  have rcv := read_auxSpan f value.get 28067 252 (by
    intro j h0 hj
    have e1 : j < 29075 := by omega
    simp [f, stitch, valueLane, Cut.owns, h0, e1])
  have ar := read_auxSpan f key.get 21 252 (by
    intro j h0 hj
    have e1 : ¬ 28067 ≤ j := by omega
    have e2 : j < 1029 := by omega
    simp [f, stitch, valueLane, keyLane, Cut.owns, e1, h0, e2])
  have port (i : Fin 32) :
      f spendLayout.merkle[i.val].position = base.get spendLayout.merkle[i.val].position ∧
      readWord f spendLayout.merkle[i.val].left = readWord base.get spendLayout.merkle[i.val].left ∧
      readWord f spendLayout.merkle[i.val].right = readWord base.get spendLayout.merkle[i.val].right := by
    simp only [spendLayout, Vector.getElem_ofFn]
    refine ⟨large _ (by omega), ?_, ?_⟩
    · exact read_auxSpan _ _ (32617+1381*i.val) 255 (fun j h _ => large j (by omega))
    · exact read_auxSpan _ _ (32872+1381*i.val) 255 (fun j h _ => large j (by omega))
  have mem (l : MerkleLevelLayout) (hl : l ∈ spendLayout.merkle.toList) :
      ∃ i : Fin 32, spendLayout.merkle[i.val] = l := by
    have h : ∃ i : Fin 32, spendLayout.merkle.toList[i.val] = l :=
      List.mem_iff_get.mp hl
    simpa using h
  have sib : spendLayout.merkle.toList.map (·.readSibling f) =
      spendLayout.merkle.toList.map (·.readSibling base.get) := by
    apply List.map_congr_left
    intro l hl
    obtain ⟨i, rfl⟩ := mem l hl
    obtain ⟨hp, hleft, hright⟩ := port i
    unfold MerkleLevelLayout.readSibling
    rw [hp]
    split <;> simp [hleft, hright]
  have curr : spendLayout.merkle.map (·.readCurrent f) =
      spendLayout.merkle.map (·.readCurrent base.get) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map]
    obtain ⟨hp, hleft, hright⟩ := port ⟨i, hi⟩
    unfold MerkleLevelLayout.readCurrent
    rw [hp]
    split <;> simp [hleft, hright]
  have dir : readWord f (spendLayout.merkle.map (·.position)) =
      readWord base.get (spendLayout.merkle.map (·.position)) := by
    apply readWord_map_eq
    simp only [Vector.toList_map, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro l hl
    obtain ⟨i, rfl⟩ := mem l hl
    exact (port i).1
  have path : spendLayout.path f = spendLayout.path base.get := by
    simp [SpendLayout.path, sib, dir]
  have gd : spendLayout.diversifiedBase.read f = spendLayout.diversifiedBase.read base.get := rfl
  have ak : spendLayout.authorizationKey.read f = spendLayout.authorizationKey.read base.get := rfl
  have cm : spendLayout.oldCommitment.read f = spendLayout.oldCommitment.read base.get := rfl
  have pkd : spendLayout.transmissionKey.read f = spendLayout.transmissionKey.read base.get := rfl
  apply Prod.ext
  · change spendWitness f = _
    simp only [spendWitness, SpendLayout.witness, path, gd, ak, cm, pkd]
    change SpendWitness.mk _ _ _ (UInt64.ofBitVec (readWord f (auxSpan 27812 64))) _ _ _ _ _ _ = _
    simp only [spendLayout, val, nsk, rcm, rcv, ar]
    rfl
  · exact curr

def readData : (kind : SaplingCircuitKind) → (Var → Fr) → Data kind
  | .output, σ => outputWitness σ
  | .spend, σ => (spendWitness σ, spendLayout.merkle.map (·.readCurrent σ))

theorem get_zero_outside {system : R1CS.System} {a : Assignment} (h : a.Fits system)
    (x : Var) (hx : ¬ x.InBounds system.primaryCount system.auxCount) : a.get x = 0 := by
  cases x with
  | primary j =>
    change ¬ j < system.primaryCount at hx
    have e : a.primary.size ≤ j := h.1.symm ▸ Nat.le_of_not_gt hx
    simp [Assignment.get, Array.getElem?_eq_none e]
  | aux j =>
    change ¬ j < system.auxCount at hx
    have e : a.aux.size ≤ j := h.2.1.symm ▸ Nat.le_of_not_gt hx
    simp [Assignment.get, Array.getElem?_eq_none e]

theorem Catalogue.get_eq_lookup {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (v : Fin values) (k : Fin keys) :
    (cat.assignment v k).get = cat.lookup v k := by
  funext x
  by_cases hx : x.InBounds artifact.system.primaryCount artifact.system.auxCount
  · rw [artifact.primaryCount] at hx
    exact System.materialize_agrees _ _ _ (combined_public cat.base (cat.value v) (cat.key k)) hx
  · rw [get_zero_outside (cat.construct v k).2.2.1 x hx]
    simp [Catalogue.lookup, stitch, get_zero_outside cat.base.satisfied.2.1 x hx,
      get_zero_outside (cat.value v).satisfied.2.1 x hx, get_zero_outside (cat.key k).satisfied.2.1 x hx]

def Catalogue.Domain {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys) (input : kind.Inputs)
    (data : Data kind) : Prop :=
  ∃ (v : Fin values) (k : Fin keys), input = cat.input v k ∧ data = cat.data v k

/-- An opening in the mathematical catalogue domain has a fresh assignment
    with exact public inputs and the same projected semantic witness. Only
    the fixed, generated basis points are validated; the fresh assignment
    uses the proved row-level transport and needs no checker result. -/
theorem Catalogue.complete {kind : SaplingCircuitKind} {artifact : Artifact.Validated kind}
    {values keys : Nat} (cat : Catalogue artifact values keys)
    (baseRead : readData kind cat.base.assignment.get = cat.base.data)
    (valueRead : ∀ v, readData kind (cat.value v).assignment.get = (cat.value v).data)
    (keyRead : ∀ k, readData kind (cat.key k).assignment.get = (cat.key k).data)
    (input : kind.Inputs) (data : Data kind) (h : cat.Domain input data) :
    ∃ a : Assignment, a.publicInputs = kind.primary input ∧ readData kind a.get = data ∧
      Satisfied artifact.system a := by
  obtain ⟨v, k, rfl, rfl⟩ := h
  refine ⟨cat.assignment v k, (cat.construct v k).1, ?_, (cat.construct v k).2⟩
  rw [cat.get_eq_lookup v k]
  have hh : readData kind (cat.lookup v k) =
        combinedData (readData kind cat.base.assignment.get)
          (readData kind (cat.value v).assignment.get) (readData kind (cat.key k).assignment.get) := by
    cases kind
    · exact stitch_spend_projection cat.base.assignment (cat.value v).assignment (cat.key k).assignment
    · exact stitch_output_projection cat.base.assignment (cat.value v).assignment (cat.key k).assignment
  rw [hh, baseRead, valueRead, keyRead]
  rfl

def anchorLane : Cut := ⟨76805, 76806, 5, 6⟩

def rootConstraint : Constraint :=
  GadgetRows.root (.aux 76803) (.aux 76805) (System.valueWires .spend).toList

def anchorConstraint : Constraint := GadgetRows.inputize (.primary 5) (.aux 76805)

def anchorDensity : Constraint := ⟨[⟨.primary 5, 1⟩], [], []⟩

/-- Only the dimension slots that actually see the anchor can be affected.
    The extra check matches the exact value Boolean rows once. -/
def checkAnchor (artifact : Artifact.Validated .spend) : Bool :=
  System.checkCapturePorts artifact &&
    artifact.system.rows.all fun r => !touches anchorLane r ||
      decide (r = rootConstraint ∨ r = anchorConstraint ∨ r = anchorDensity)

def reanchorLookup (b : Assignment) (anchor : BaseField) (v : Var) : Fr :=
  if anchorLane.owns v then toField anchor else b.get v

def reanchorInput (input : SpendInputs) (anchor : BaseField) : SpendInputs :=
  { input with anchor }

def reanchor {artifact : Artifact.Validated .spend} (base : Basis artifact) (anchor : BaseField) : Assignment :=
  System.materialize (kind := .spend) (reanchorInput base.input anchor) artifact.system.auxCount
    (reanchorLookup base.assignment anchor)

/-- Every Fr anchor is supported once the fixed, generated zero-value Spend
    basis has been validated. There is deliberately no Merkle root equality,
    replay check, or library admissibility predicate on the new anchor. -/
theorem reanchor_complete (artifact : Artifact.Validated .spend) (base : Basis artifact)
    (shape : checkAnchor artifact = true) (anchor : BaseField)
    (zero : System.captureValue .spend base.assignment.get = 0) :
    (reanchor base anchor).publicInputs = SaplingCircuitKind.spend.primary (reanchorInput base.input anchor) ∧
      Satisfied artifact.system (reanchor base anchor) := by
  let σ := reanchorLookup base.assignment anchor
  have hp : System.PublicWiring .spend (reanchorInput base.input anchor) σ := by
    intro j hj
    change j < 8 at hj
    have p := base.get_public j (by rw [SaplingCircuitKind.primary_length]; exact hj)
    interval_cases j <;> simp [σ, reanchorLookup, anchorLane, Cut.owns,
      SaplingCircuitKind.primary, SaplingCircuitKind.instances, SpendInputs.instanceValues, reanchorInput] at p ⊢ <;> exact p
  have get_agrees (x : Var) (hx : x.InBounds artifact.system.primaryCount artifact.system.auxCount) :
      (reanchor base anchor).get x = σ x := by
    rw [artifact.primaryCount] at hx
    exact System.materialize_agrees _ _ _ hp hx
  simp only [checkAnchor, Bool.and_eq_true] at shape
  have captured := shape.1
  have source := base.satisfied
  have sameValues : (System.valueWires .spend).toList.map σ =
      (System.valueWires .spend).toList.map base.assignment.get := by
    change (auxSpan 27812 64).toList.map σ = _
    apply map_auxSpan
    intro j h0 hj
    have he : ¬ 76805 ≤ j := by omega
    simp [σ, reanchorLookup, anchorLane, Cut.owns, he]
  have zeroValue : (GadgetRows.packLC (System.valueWires .spend).toList).eval σ = 0 := by
    have h := System.capture_value_bits artifact base.assignment source captured
    have hz : (System.captureValue .spend base.assignment.get).toNat =
        bitsNat (((System.valueWires .spend).toList.map base.assignment.get).map readBit) := by
      simp [System.captureValue, List.map_map]
    rw [GadgetRows.eval_packLC, sameValues, bitsField_read h, ← hz, zero]
    simp
  refine ⟨Assignment.publicInputs_forInput .., artifact.wellFormed, ?_, ?_⟩
  · simp [reanchor, System.materialize, Assignment.forInput, Assignment.Fits,
      SaplingCircuitKind.primary, SaplingCircuitKind.instances, SaplingCircuitKind.arity,
      SpendInputs.instanceValues, artifact.primaryCount]
  · intro r hr
    rw [r.holds_congr_on _ _ _ _ (artifact.wellFormed.2 r hr) get_agrees]
    have h := List.all_eq_true.mp shape.2 r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with unchanged | (rfl | rfl | rfl)
    · apply (agreeRow_holds r σ base.assignment.get ?_).mpr (source.2.2 r hr)
      simp only [touches, Bool.or_eq_false_iff, List.any_eq_false, Function.comp_apply] at unchanged
      rcases unchanged with ⟨⟨ha, hb⟩, hc⟩
      simp only [agreeRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun t ht => by simp [σ, reanchorLookup, ha t ht],
          fun t ht => by simp [σ, reanchorLookup, hb t ht]⟩,
        fun t ht => by simp [σ, reanchorLookup, hc t ht]⟩
    · simp [rootConstraint, GadgetRows.root, Constraint.Holds, zeroValue]
    · have h1 : σ (.primary 0) = 1 := System.get_one source
      apply (GadgetRows.inputize_holds σ h1 ..).mpr
      rfl
    · simp [anchorDensity, Constraint.Holds]

theorem reanchor_semantic (i : SpendInputs) (w : SpendWitness) (currents : WitnessFill.Currents)
    (anchor : BaseField) (h : WitnessFill.SpendDomain i w currents) (hz : w.value = 0) :
    WitnessFill.SpendDomain (reanchorInput i anchor) w currents := by
  obtain ⟨⟨hi, hw, hr⟩, root, path, _⟩ := h
  exact ⟨⟨hi, hw, hr.noteCommitment, .inl hz, hr.valueCommitment, hr.baseNonSmall,
    hr.authorizationNonSmall, hr.nullifierIntegrity, hr.spendAuthority, hr.addressIntegrity⟩,
    root, path, .inl hz⟩

/-- State the infinite anchor family directly in terms of the semantic zero
    value. The readback obligation is on the one immutable generated basis,
    not on the new anchor or on the result of its construction. -/
theorem reanchor_supported (artifact : Artifact.Validated .spend) (base : Basis artifact)
    (shape : checkAnchor artifact = true) (anchor : BaseField)
    (readbase : readData .spend base.assignment.get = base.data)
    (meaning : Meaning base.input base.data) (zero : base.data.1.value = 0) :
    (reanchor base anchor).publicInputs = SaplingCircuitKind.spend.primary (reanchorInput base.input anchor) ∧
      Satisfied artifact.system (reanchor base anchor) ∧
      Meaning (kind := .spend) (reanchorInput base.input anchor) base.data := by
  have hz : System.captureValue .spend base.assignment.get = 0 :=
    (congrArg (fun data : Data .spend => data.1.value) readbase).trans zero
  have h := reanchor_complete artifact base shape anchor hz
  exact ⟨h.1, h.2, reanchor_semantic base.input _ _ anchor meaning zero⟩

end Zcash.Pools.Sapling.Circuit.WitnessFamily
