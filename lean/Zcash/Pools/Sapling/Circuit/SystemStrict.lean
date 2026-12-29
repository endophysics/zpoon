module

public import Zcash.Pools.Sapling.Circuit.SystemPorts

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System.Strict

open R1CS
open GadgetRows (wire)

/-- The three row forms in Bellman's big-endian `to_bits_le_strict` scan. -/
inductive Gate where
  | alloc (out : Var)
  | conditional (stop out : Var)
  | conjunction (left right out : Var)

def Gate.out : Gate → Var
  | .alloc out | .conditional _ out | .conjunction _ _ out => out

def Gate.uses : Gate → List Var
  | .alloc _ => []
  | .conditional stop _ => [stop]
  | .conjunction left right _ => [left, right]

def Gate.row : Gate → Constraint
  | .alloc out => GadgetRows.boolean out
  | .conditional stop out => GadgetRows.conditionalBoolean stop out
  | .conjunction left right out => ⟨wire left, wire right, wire out⟩

structure State where
  nextAux : Nat
  backwardGates : List Gate := []
  bits : List Var := []
  currentRun : List Var := []
  lastRun : Option Var := none

def State.emit (s : State) (gate : Gate) : State :=
  { s with nextAux := s.nextAux + 1, backwardGates := gate :: s.backwardGates }

def andNext (pair : State × Option Var) (b : Var) : State × Option Var :=
  let (s, prev) := pair
  match prev with
  | none => (s, some b)
  | some a =>
    let out := Var.aux s.nextAux
    (s.emit (.conjunction a b out), some out)

def finishRun (s : State) : State :=
  if s.currentRun.isEmpty then s else
    let pair := s.currentRun.foldr (fun b p => andNext p b) (s, none)
    let (s, last) := s.lastRun.toList.foldl andNext pair
    { s with currentRun := [], lastRun := last }

def scanBit (s : State) (index : Nat) : Option State :=
  if (Statement.jubjubQ - 1).testBit index then
    let out := Var.aux s.nextAux
    some { s.emit (.alloc out) with bits := out :: s.bits, currentRun := out :: s.currentRun }
  else do
    let s := finishRun s
    let stop ← s.lastRun
    let out := Var.aux s.nextAux
    some { s.emit (.conditional stop out) with bits := out :: s.bits }

structure Block where
  gates : List Gate
  bits : List Var
  coord : Var

def Block.rows (b : Block) : List Constraint := b.gates.map Gate.row ++ [GadgetRows.unpack b.coord b.bits]

/-- Replay the source allocation/constraint order independently of either a
    witness or the parsed coefficient triples. The leading set bit of q−1
    fixes the exact 255-bit scan domain. -/
def compile (firstAux : Nat) (coord : Var) : Option Block := do
  let s ← (List.range 255).reverse.foldlM scanBit { nextAux := firstAux }
  if s.currentRun.isEmpty then some ⟨s.backwardGates.reverse, s.bits, coord⟩ else none

def Block.fragment (b : Block) (firstRow : Nat) : RowFragment := ⟨firstRow, b.rows⟩

def IsBit (σ : Var → Fr) (v : Var) : Prop := bit (readBit (σ v)) = σ v

theorem Gate.bit_of_row (σ : Var → Fr) (h1 : σ (.primary 0) = 1) (gate : Gate)
    (hu : ∀ v ∈ gate.uses, IsBit σ v) (hr : gate.row.Holds σ) : IsBit σ gate.out := by
  cases gate with
  | alloc out => exact (GadgetRows.boolean_holds σ h1 out).mp hr
  | conditional stop out =>
    exact ((GadgetRows.conditional_boolean_holds σ h1 stop out (hu stop (by simp [Gate.uses]))).mp hr).1
  | conjunction left right out =>
    have hl := hu left (by simp [Gate.uses])
    have hright := hu right (by simp [Gate.uses])
    have he : σ left * σ right = σ out := by simp [Gate.row, Constraint.Holds] at hr; exact hr
    unfold IsBit at hl hright ⊢
    change bit (readBit (σ out)) = σ out
    rw [← he, ← hl, ← hright]
    cases readBit (σ left) <;> cases readBit (σ right) <;> simp [bit, readBit]

/-- Check the finite graph before invoking local laws. Membership need only
    track previously constrained outputs, never a proof of meaning. -/
def accepts : List Gate → List Var → List Var → Bool
  | [], outputs, known => outputs.all (fun v => decide (v ∈ known))
  | g :: gs, outputs, known =>
    g.uses.all (fun v => decide (v ∈ known)) && accepts gs outputs (g.out :: known)

theorem accepted_bits (σ : Var → Fr) (h1 : σ (.primary 0) = 1) (gates : List Gate)
    (outputs known : List Var) (hc : accepts gates outputs known = true)
    (hk : ∀ v ∈ known, IsBit σ v) (hr : GadgetRows.Holds σ (gates.map Gate.row)) :
    ∀ v ∈ outputs, IsBit σ v := by
  induction gates generalizing known with
  | nil =>
    have h : ∀ v ∈ outputs, v ∈ known := by simpa [accepts] using hc
    exact fun v hv => hk v (h v hv)
  | cons g gs ih =>
    have h : (∀ v ∈ g.uses, v ∈ known) ∧ accepts gs outputs (g.out :: known) = true := by
      simpa [accepts] using hc
    have gbit := g.bit_of_row σ h1 (fun v hv => hk v (h.1 v hv)) (hr _ (by simp))
    apply ih (g.out :: known) h.2 _ (fun r hm => hr _ (by simp [hm]))
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact gbit
    · exact hk v hv

/-- The exact rows imply Booleanity and the coordinate congruence. This
    theorem does not yet identify the critical strict integer upper bound
    with `StrictScan`; no canonicality claim is derived from congruence. -/
theorem Block.bits_and_coordinate (b : Block) (σ : Var → Fr) (h1 : σ (.primary 0) = 1)
    (topology : accepts b.gates b.bits [] = true) (hr : GadgetRows.Holds σ b.rows) :
    (∀ v ∈ b.bits, IsBit σ v) ∧ σ b.coord = (bitsNat (b.bits.map (readBit ∘ σ)) : Fr) := by
  have hb := accepted_bits σ h1 b.gates b.bits [] topology (by simp)
    (fun r hm => hr _ (List.mem_append_left _ hm))
  refine ⟨hb, (GadgetRows.unpack_holds σ b.coord b.bits ?_).mp (hr _ (by simp [Block.rows]))⟩
  exact fun v hv => boolean_row.mpr (hb _ hv)

structure ReprSite where
  firstRow : Nat
  firstAux : Nat
  point : GadgetRows.XY

def ReprSite.compile (site : ReprSite) : Option (Block × Block) := do
  let u ← Strict.compile site.firstAux site.point.x
  let v ← Strict.compile (site.firstAux + u.gates.length) site.point.y
  pure (u, v)

def ReprSite.ports (site : ReprSite) : Option (List Var) := do
  let (u, v) ← site.compile
  let sign ← u.bits.head?
  pure (v.bits ++ [sign])

def ReprSite.fragment (site : ReprSite) : Option RowFragment := do
  let (u, v) ← site.compile
  pure ⟨site.firstRow, u.rows ++ v.rows⟩

/-- Check the two strictly allocated coordinate representations and the exact
    wire list for the exported `v` bits followed by the parity wire of `u`. -/
def checkCompiledPorts (result : Option (Block × Block)) (row : Nat)
    (system : R1CS.System) (ports : List Var) : Bool :=
  match result with
  | none => false
  | some (u, v) =>
    match u.bits.head? with
    | none => false
    | some sign =>
      decide (ports = v.bits ++ [sign]) && accepts u.gates u.bits [] && accepts v.gates v.bits [] &&
        (RowFragment.mk row (u.rows ++ v.rows)).check system

def ReprSite.checkPorts (site : ReprSite) (system : R1CS.System) (ports : List Var) : Bool :=
  checkCompiledPorts site.compile site.firstRow system ports

theorem checkCompiledPorts_data (result : Option (Block × Block)) (row : Nat) (s : R1CS.System)
    (ports : List Var) (hc : checkCompiledPorts result row s ports = true) :
    ∃ (u v : Block) (sign : Var), result = some (u, v) ∧ u.bits.head? = some sign ∧
      ports = v.bits ++ [sign] ∧ accepts u.gates u.bits [] = true ∧ accepts v.gates v.bits [] = true ∧
      (RowFragment.mk row (u.rows ++ v.rows)).check s = true := by
  unfold checkCompiledPorts at hc
  cases result with
  | none => exact Bool.noConfusion hc
  | some pair =>
    obtain ⟨u, v⟩ := pair
    simp only at hc
    cases hsign : u.bits.head? with
    | none => rw [hsign] at hc; exact Bool.noConfusion hc
    | some sign =>
      rw [hsign] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hp, htu⟩, htv⟩, hm⟩
      exact ⟨u, v, sign, rfl, hsign, hp, htu, htv, hm⟩

theorem ReprSite.ports_boolean (site : ReprSite) (s : R1CS.System) (a : Assignment)
    (h : Satisfied s a) (ports : List Var) (hc : site.checkPorts s ports = true) :
    ∀ x ∈ ports, IsBit a.get x := by
  obtain ⟨u, v, sign, _, hsign, hp, htu, htv, hm⟩ :=
    checkCompiledPorts_data site.compile site.firstRow s ports hc
  have hsign' : sign ∈ u.bits := by
    cases e : u.bits with
    | nil => simp [e] at hsign
    | cons i is =>
      have hi : i = sign := Option.some.inj (by simpa only [e, List.head?_cons] using hsign)
      exact List.mem_cons.mpr (.inl hi.symm)
  have hh := (RowFragment.mk site.firstRow (u.rows ++ v.rows)).holds s a h hm
  have hu := (u.bits_and_coordinate a.get (get_one h) htu
    (fun r hr => hh r (List.mem_append_left _ hr))).1
  have hv := (v.bits_and_coordinate a.get (get_one h) htv
    (fun r hr => hh r (List.mem_append_right _ hr))).1
  intro x hx
  rw [hp, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hv x hx
  · obtain rfl : x = sign := List.mem_singleton.mp hx
    exact hu _ hsign'

def outputSites : List ReprSite := [⟨1285, 1284, ⟨.aux 1263, .aux 1264⟩⟩]

def akSite : ReprSite := ⟨2032, 2031, ⟨.aux 0, .aux 1⟩⟩
def nkSite : ReprSite := ⟨2808, 2805, ⟨.aux 2029, .aux 2030⟩⟩
def rhoSite : ReprSite := ⟨76993, 76904, ⟨.aux 76902, .aux 76903⟩⟩

def spendSites : List ReprSite := [akSite, nkSite,
  ⟨29127, 29075, ⟨.aux 24539, .aux 24540⟩⟩,
  ⟨29903, 29849, ⟨.aux 27810, .aux 27811⟩⟩, rhoSite]

def fragments : SaplingCircuitKind → Option (List RowFragment)
  | .output => outputSites.mapM ReprSite.fragment
  | .spend => spendSites.mapM ReprSite.fragment

end Zcash.Pools.Sapling.Circuit.System.Strict
