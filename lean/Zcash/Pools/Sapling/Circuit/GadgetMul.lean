module

public import Zcash.Pools.Sapling.Circuit.Projection

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.GadgetRows

open Statement Statement.Jubjub R1CS

@[simp] theorem holds_append (σ : Var → Fr) (ls rs : List Constraint) :
    Holds σ (ls ++ rs) ↔ Holds σ ls ∧ Holds σ rs := by
  simp [Holds, forall_and, or_imp]

/-- The selected auxiliary numbering within one contiguous variable-base
    multiplication block: 5 for doubling, 2 for selection, 6 for addition. -/
def mulStepRows (p acc : XY) (index : Nat) (b : Var) (inv : Var → Bool) : List Constraint :=
  let dbl := adjacentPair (index + 3)
  let sel := adjacentPair (index + 5)
  let out := adjacentPair (index + 11)
  double p dbl (.aux index) (.aux (index + 1)) (.aux (index + 2)) ++
  select dbl sel b (inv b) ++
  add acc sel out (.aux (index + 7)) (.aux (index + 8)) (.aux (index + 9)) (.aux (index + 10))

def mulTailRows (p acc : XY) (index : Nat) (ws : List Var) (inv : Var → Bool := fun _ => false) : List Constraint :=
  match ws with
  | [] => []
  | b :: bs => mulStepRows p acc index b inv ++
    mulTailRows (adjacentPair (index + 3)) (adjacentPair (index + 11)) (index + 13) bs inv

def mulTailOut (acc : XY) (index : Nat) : List Var → XY
  | [] => acc
  | _ :: bs => mulTailOut (adjacentPair (index + 11)) (index + 13) bs

def mulRows (p : XY) (index : Nat) (ws : List Var) (inv : Var → Bool := fun _ => false) : List Constraint :=
  match ws with
  | [] => []
  | b :: bs => select p (adjacentPair index) b (inv b) ++ mulTailRows p (adjacentPair index) (index + 2) bs inv

def mulOut (p : XY) (index : Nat) : List Var → XY
  | [] => p
  | _ :: bs => mulTailOut (adjacentPair index) (index + 2) bs

/-- Two assigned coordinate wires of a specified full-group point. -/
def Reads (σ : Var → Fr) (w : XY) (p : Affine) : Prop := σ w.x = p.x ∧ σ w.y = p.y

theorem Reads.point {σ : Var → Fr} {w : XY} {p : Affine} (h : Reads σ w p) :
    w.read σ = (ofAffine p).val := w.matches σ p h.1.symm h.2.symm

theorem double_reads (σ : Var → Fr) (h1 : σ one = 1) {p out : XY} {a : Affine} {T A C : Var}
    (hr : Reads σ p a) (h : Holds σ (double p out T A C)) : Reads σ out (a + a) := by
  exact (EdwardsGadget.double_iff ..).mp ⟨_, _, _, (double_holds σ h1 _ _ _ _ _ _ hr.1.symm hr.2.symm).mp h⟩

theorem add_reads (σ : Var → Fr) (h1 : σ one = 1) {p q out : XY} {a b : Affine} {U A B C : Var}
    (hr : Reads σ p a) (hs : Reads σ q b) (h : Holds σ (add p q out U A B C)) : Reads σ out (a + b) := by
  exact (EdwardsGadget.add_iff ..).mp
    ⟨_, _, _, _, (add_holds σ h1 _ _ _ _ _ _ _ _ _ hr.1.symm hr.2.symm hs.1.symm hs.2.symm).mp h⟩

theorem select_reads (σ : Var → Fr) (h1 : σ one = 1) {p out : XY} {a : Affine} {b : Var}
    (hr : Reads σ p a) (hb : bit (readBit (σ b)) = σ b) {inv : Var → Bool}
    (h : Holds σ (select p out b (inv b))) :
    Reads σ out (if readSelect σ inv b then a else 0) :=
  (select_holds σ h1 _ _ _ _ hr.1.symm hr.2.symm hb inv).mp h

theorem mulTail_reads (σ : Var → Fr) (h1 : σ one = 1) (bs : List Var) {p acc : XY}
    {base sum : Affine} {index : Nat} (hp : Reads σ p base) (ha : Reads σ acc sum)
    (hbits : ∀ b ∈ bs, bit (readBit (σ b)) = σ b) (inv : Var → Bool)
    (h : Holds σ (mulTailRows p acc index bs inv)) :
    Reads σ (mulTailOut acc index bs) (sum + bitsNat (bs.map (readSelect σ inv)) • (base + base)) := by
  induction bs generalizing p acc base sum index with
  | nil => simpa [bitsNat, mulTailOut] using ha
  | cons b bs ih =>
    simp only [mulTailRows, mulStepRows, holds_append] at h
    have hb := hbits b List.mem_cons_self
    have db := double_reads σ h1 hp h.1.1.1
    have ss := select_reads σ h1 db hb (inv := inv) h.1.1.2
    have ad := add_reads σ h1 ha ss h.1.2
    have rest := ih db ad (fun b hb => hbits b (List.mem_cons_of_mem _ hb)) h.2
    have pair : (base+base)+(base+base) = (2 : Nat) • (base+base) := (two_nsmul _).symm
    rw [pair, smul_smul, Nat.mul_comm (bitsNat (bs.map (readSelect σ inv))) 2] at rest
    simpa only [mulTailOut, List.map_cons, bitsNat, add_nsmul, ← add_assoc,
      show ∀ v : Bool, ∀ b : Affine, (v.toNat : Nat) • b = (if v then b else 0) from
        fun v b => by cases v <;> simp [Bool.toNat]] using rest

/-- The entire variable-base block on an arbitrary assignment, not only
    the bits emitted by a wallet or the captured positive example. -/
theorem mul_reads (σ : Var → Fr) (h1 : σ one = 1) (first : Var) (rest : List Var) {p : XY}
    {base : Affine} {index : Nat} (hp : Reads σ p base)
    (hbits : ∀ b ∈ first :: rest, bit (readBit (σ b)) = σ b)
    (inv : Var → Bool) (h : Holds σ (mulRows p index (first :: rest) inv)) :
    Reads σ (mulOut p index (first :: rest)) (bitsNat ((first :: rest).map (readSelect σ inv)) • base) := by
  have rows := (holds_append ..).mp h
  have select := select_reads σ h1 hp (hbits first List.mem_cons_self) (inv := inv) rows.1
  have result := mulTail_reads σ h1 rest hp select (fun b hb => hbits b (List.mem_cons_of_mem _ hb)) inv rows.2
  have pair : base+base = (2 : Nat) • base := (two_nsmul _).symm
  rw [pair, smul_smul, Nat.mul_comm (bitsNat (rest.map (readSelect σ inv))) 2] at result
  simpa only [mulOut, List.map_cons, bitsNat, add_nsmul,
    show ∀ v : Bool, ∀ b : Affine, (v.toNat : Nat) • b = (if v then b else 0) from
      fun v b => by cases v <;> simp [Bool.toNat]] using result

end Zcash.Pools.Sapling.Circuit.GadgetRows
