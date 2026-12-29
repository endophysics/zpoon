module

public import Zcash.Pools.Sapling.Circuit.Artifact

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open R1CS

namespace R1CS

/-- Rename wires, not coefficients. A local gadget may share one or more
    global wires with any other gadget. -/
def LC.place (wire : Var → Var) (lc : LC) : LC :=
  lc.map fun t => { t with var := wire t.var }

@[simp] theorem LC.eval_place (lc : LC) (wire : Var → Var) (lookup : Var → Fr) :
    (lc.place wire).eval lookup = lc.eval (lookup ∘ wire) := by
  induction lc with
  | nil => rfl
  | cons t lc ih =>
    change eval lookup ({ t with var := wire t.var } :: place wire lc) = _
    rw [eval_cons, eval_cons, ih]
    rfl

def Constraint.place (wire : Var → Var) (c : Constraint) : Constraint :=
  ⟨c.a.place wire, c.b.place wire, c.c.place wire⟩

@[simp] theorem Constraint.holds_place (c : Constraint) (wire : Var → Var)
    (lookup : Var → Fr) : (c.place wire).Holds lookup ↔ c.Holds (lookup ∘ wire) := by
  simp [Constraint.place, Constraint.Holds]

theorem LC.eval_congr_on (lc : LC) (x y : Var → Fr)
    (h : ∀ t ∈ lc, x t.var = y t.var) : lc.eval x = lc.eval y := by
  induction lc with
  | nil => rfl
  | cons t lc ih =>
    rw [LC.eval_cons, LC.eval_cons, h t (by simp), ih (fun s hs => h s (by simp [hs]))]

theorem Constraint.holds_congr_on (c : Constraint) (p n : Nat) (x y : Var → Fr)
    (hc : c.InBounds p n) (h : ∀ v, v.InBounds p n → x v = y v) :
    c.Holds x ↔ c.Holds y := by
  simp only [Constraint.Holds,
    LC.eval_congr_on c.a x y (fun t ht => h _ (hc.1 t ht)),
    LC.eval_congr_on c.b x y (fun t ht => h _ (hc.2.1 t ht)),
    LC.eval_congr_on c.c x y (fun t ht => h _ (hc.2.2 t ht))]

end R1CS

namespace System

/-- A local row fragment independently specified by a gadget, with all of
    its local ports and scratch wires mapped into one global namespace. -/
structure Block where
  rows : List Constraint
  wire : Var → Var

def Block.placedRows (block : Block) : List Constraint := block.rows.map (Constraint.place block.wire)

def Block.Holds (lookup : Var → Fr) (block : Block) : Prop :=
  ∀ c ∈ block.rows, c.Holds (lookup ∘ block.wire)

/-- One tautological row `(input[i], 0, 0)` per primary slot, appended by
    groth16 0.2.2 in both generator and prover. This includes slot zero. -/
def densityRows (count : Nat) : List Constraint :=
  (List.range count).map fun i => ⟨[⟨.primary i, 1⟩], [], []⟩

@[simp] theorem density_holds (count : Nat) (lookup : Var → Fr) :
    ∀ c ∈ densityRows count, c.Holds lookup := by
  intro c hc
  simp only [densityRows, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  simp [Constraint.Holds, LC.eval, List.foldl]

/-- Compositional model over the same field and the same public boundary. The
    legacy Groth16 tail is generated here rather than supplied as a fragment. -/
structure Model (kind : SaplingCircuitKind) where
  auxCount : Nat
  blocks : List Block

def Model.compile {kind : SaplingCircuitKind} (model : Model kind) : R1CS.System :=
  ⟨kind.arity + 1, model.auxCount,
    model.blocks.flatMap Block.placedRows ++ densityRows (kind.arity + 1)⟩

def Model.Holds {kind : SaplingCircuitKind} (lookup : Var → Fr) (model : Model kind) : Prop :=
  ∀ block ∈ model.blocks, block.Holds lookup

theorem Model.rows_iff {kind : SaplingCircuitKind} (model : Model kind) (lookup : Var → Fr) :
    (∀ row ∈ model.compile.rows, row.Holds lookup) ↔ model.Holds lookup := by
  simp [Model.compile, Model.Holds, Block.Holds, Block.placedRows, or_imp, forall_and]
  exact ⟨fun h b hb c hc => h.1 b c hb hc,
    fun h => ⟨fun b c hb hc => h b hb c hc, density_holds (kind.arity + 1) lookup⟩⟩

/-- Ordered equality checking with a tail-recursive row traversal. This
    comparison includes every coefficient, variable tag, local index, row and
    term, including repeated and zero terms; there is no digest shortcut. -/
def sameRows (x y : List Constraint) : Bool :=
  x.isEqv y (fun a b => decide (a = b))

@[simp] theorem sameRows_eq_true (x y : List Constraint) :
    sameRows x y = true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [sameRows, List.isEqv]
  | cons a xs ih =>
    cases y with
    | nil => simp [sameRows, List.isEqv]
    | cons b ys =>
      simpa [sameRows, List.isEqv] using
        and_congr_right (fun _ : a = b => ih ys)

/-- Check the exact same system, not just equivalence on one witness. -/
def checkMatch {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (model : Model kind) : Bool :=
  decide (artifact.system.auxCount = model.auxCount) &&
    sameRows artifact.system.rows model.compile.rows

@[simp] theorem checkMatch_eq_true {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (model : Model kind) : checkMatch artifact model = true ↔ artifact.system = model.compile := by
  simp only [checkMatch, Bool.and_eq_true, decide_eq_true_eq, sameRows_eq_true]
  constructor
  · intro ⟨hn, hr⟩
    have hp : artifact.system.primaryCount = model.compile.primaryCount := artifact.primaryCount
    have hn' : artifact.system.auxCount = model.compile.auxCount := hn
    cases ha : artifact.system
    cases hm : model.compile
    simp_all
  · intro h
    rw [h]
    simp [Model.compile]

/-- Translation validation: a successful complete literal comparison makes
    decomposed gadget satisfaction equivalent for *every* assignment. -/
theorem satisfies_iff {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (model : Model kind) (same : checkMatch artifact model = true) (assignment : Assignment) :
    Satisfied artifact.system assignment ↔
    assignment.Fits artifact.system ∧ model.Holds assignment.get := by
  have he := (checkMatch_eq_true artifact model).mp same
  constructor
  · intro h
    exact ⟨h.2.1, (model.rows_iff _).mp (he ▸ h.2.2)⟩
  · intro h
    exact ⟨artifact.wellFormed, h.1, he.symm ▸ (model.rows_iff _).mpr h.2⟩

/-- A mathematical global port assignment agrees with all primary slots,
    including the constant and the actual ordered statement instances. -/
def PublicWiring (kind : SaplingCircuitKind) (input : kind.Inputs) (lookup : Var → Fr) : Prop :=
  ∀ i < (kind.primary input).length, (kind.primary input)[i]? = some (lookup (.primary i))

/-- Materialize shared local-gadget wires as one global assignment; never read
    a separate witness for different occurrences of the same wire. -/
def materialize {kind : SaplingCircuitKind} (input : kind.Inputs) (auxCount : Nat)
    (lookup : Var → Fr) : Assignment :=
  Assignment.forInput kind input (Array.ofFn fun i : Fin auxCount => lookup (.aux i))

theorem materialize_agrees {kind : SaplingCircuitKind} (input : kind.Inputs) (auxCount : Nat)
    (lookup : Var → Fr) (hp : PublicWiring kind input lookup) {v : Var}
    (hv : v.InBounds (kind.arity + 1) auxCount) : (materialize input auxCount lookup).get v = lookup v := by
  cases v with
  | primary i =>
    have hi := hp i (by rw [kind.primary_length]; exact hv)
    simp [materialize, Assignment.forInput, Assignment.get, hi]
  | aux i =>
    have hi : i < auxCount := hv
    simp [materialize, Assignment.forInput, Assignment.get, hi]

/-- Reverse construction at the row/gadget layer, on the domain of globally
    compatible local wire values. This theorem does not posit or assert that
    an independent Sapling semantic witness has such a wire assignment. -/
theorem materialize_satisfied {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (model : Model kind) (same : checkMatch artifact model = true) (input : kind.Inputs)
    (lookup : Var → Fr) (hp : PublicWiring kind input lookup) (hl : model.Holds lookup) :
    (materialize input model.auxCount lookup).publicInputs = kind.primary input ∧
      Satisfied artifact.system (materialize input model.auxCount lookup) := by
  have he := (checkMatch_eq_true _ _).mp same
  constructor
  · simp [materialize]
  refine ⟨artifact.wellFormed, ?_, ?_⟩
  · simp [Assignment.Fits, materialize, Assignment.forInput, SaplingCircuitKind.primary, he, Model.compile]
  · intro row hr
    have hb := artifact.wellFormed.2 row hr
    rw [he] at hr hb
    apply (row.holds_congr_on _ _ _ _ hb (fun _ hv => materialize_agrees input _ lookup hp hv)).mpr
    exact (model.rows_iff lookup).mpr hl row hr

end System
end Zcash.Pools.Sapling.Circuit
