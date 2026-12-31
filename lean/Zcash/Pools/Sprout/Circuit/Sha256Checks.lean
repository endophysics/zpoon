module

public import Zcash.Pools.Sprout.Circuit.Sha256
public import Zcash.Pools.Sprout.Circuit.AddProof

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips
open MultiEq (exec)

abbrev ListValid (g : Lookup) (ws : List UInt32) : Prop := ∀ w ∈ ws, w.Valid g
abbrev ListInBounds (s : Build) (ws : List UInt32) : Prop := ∀ w ∈ ws, w.InBounds s

def wordSum (g : Lookup) (ws : List UInt32) : Spec.Word := (ws.map (UInt32.read g)).sum

theorem word_valid_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h)
    {w : UInt32} (bounds : w.InBounds s) (hv : w.Valid g) : w.Valid h :=
  UInt32.valid_agrees agree bounds hv

theorem listValid_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h)
    {ws : List UInt32} (bounds : ListInBounds s ws) (hv : ListValid g ws) : ListValid h ws :=
  fun w hw => word_valid_agrees agree (bounds w hw) (hv w hw)

theorem wordsValid_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h)
    {ws : Vector UInt32 n} (bounds : WordsInBounds s ws) (hv : WordsValid g ws) : WordsValid h ws :=
  fun i => word_valid_agrees agree (bounds i) (hv i)

theorem listInBounds_mono {s t : Build} {ws : List UInt32} (bounds : ListInBounds s ws)
    (h : s.Extends t) : ListInBounds t ws := fun w hw => word_inBounds_mono (bounds w hw) h

theorem wordSum_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h)
    {ws : List UInt32} (bounds : ListInBounds s ws) : wordSum g ws = wordSum h ws := by
  unfold wordSum
  congr 1
  apply List.map_congr_left
  intro w hw
  exact word_read_agrees agree (bounds w hw)

theorem add_checked (s : Build) (q : MultiEq) (xs : List UInt32)
    (lo : 2 ≤ xs.length) (hi : xs.length ≤ 10) (bounds : ListInBounds s xs) :
    Checked s q (UInt32.addmany xs lo hi) UInt32.InBounds (fun g => ListValid g xs)
      (fun r g => r.Valid g) (fun r g => r.read g = wordSum g xs) :=
  ⟨UInt32.addmany_verified s q xs lo hi bounds, UInt32.addmany_inBounds s q xs lo hi bounds⟩

namespace Pending

def operands : Pending n → List UInt32
  | .concrete w => [w]
  | .deferred xs => xs.toList

abbrev Valid (g : Lookup) (p : Pending n) : Prop := ListValid g p.operands
abbrev InBounds (s : Build) (p : Pending n) : Prop := ListInBounds s p.operands

def IsDeferred : Pending n → Prop
  | .deferred _ => True
  | .concrete _ => False

def read (g : Lookup) (p : Pending n) : Spec.Word := wordSum g p.operands

def computed (g : Lookup) (p : Pending n) (extra : List UInt32) : Spec.Word :=
  match p with
  | .concrete w => w.read g
  | .deferred xs => wordSum g (xs.toList ++ extra)

@[simp] theorem computed_nil (g : Lookup) (p : Pending n) : p.computed g [] = p.read g := by
  cases p <;> simp [computed, read, operands, wordSum]

@[simp] theorem computed_deferred (g : Lookup) (ops : Vector UInt32 n) (extra : List UInt32) :
    (Pending.deferred ops).computed g extra = (Pending.deferred ops).read g + wordSum g extra := by
  simp [computed, read, operands, wordSum, List.sum_append]

theorem read_agrees {s : Build} {g h : Lookup} (agree : s.Agrees g h) {p : Pending n}
    (bounds : p.InBounds s) : p.read g = p.read h := wordSum_agrees agree bounds

theorem compute_checked (s : Build) (q : MultiEq) (x : Pending n) (extra : List UInt32)
    (lo : 2 ≤ n) (hi : n + extra.length ≤ 10) (hx : x.InBounds s) (he : ListInBounds s extra) :
    Checked s q (x.compute extra lo hi) UInt32.InBounds
      (fun g => x.Valid g ∧ ListValid g extra) (fun w g => w.Valid g)
      (fun w g => w.read g = x.computed g extra) := by
  cases x with
  | concrete w =>
    exact Checked.pure (hx w (by simp [operands])) fun g hv =>
      ⟨hv.1 w (by simp [operands]), rfl⟩
  | deferred ws =>
    have bounds : ListInBounds s (ws.toList ++ extra) := by
      intro w hw
      rcases List.mem_append.mp hw with hh | hh
      · exact hx w hh
      · exact he w hh
    refine (add_checked s q (ws.toList ++ extra) (by simp; omega) (by simpa using hi) bounds).adjust
      (fun _ _ h => h) ?_ (fun _ _ h => h) (fun _ _ _ h => h)
    intro g hv w hw
    rcases List.mem_append.mp hw with hh | hh
    · exact hv.1 w hh
    · exact hv.2 w hh

end Pending
end Zcash.Pools.Sprout.Circuit.Sha256
