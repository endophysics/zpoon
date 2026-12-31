module

public import Zcash.Pools.Sprout.Circuit.Word
public import Zcash.Pools.Sprout.Circuit.Sha256Invariant

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open Zcash.Primitives.Sha256.Fips

def xor3 (x y z : UInt32) : MultiEq.Program UInt32 := do
  let r ← MultiEq.lift (UInt32.xor x y)
  MultiEq.lift (UInt32.xor r z)

theorem wordSem_frame {s : Build} {value : Lookup → Spec.Word} {w : UInt32}
    (hw : w.InBounds s) (ha : ∀ g h, s.Agrees g h → value g = value h) :
    ∀ g h, s.Agrees g h → w.read g = value g → w.read h = value h := by
  intro g h agree hm
  exact (UInt32.read_agrees agree hw).symm.trans (hm.trans (ha _ _ agree))

theorem liftWord {s : Build} {q : MultiEq} {p : Program UInt32}
    {pre : Lookup → Prop} {value : Lookup → Spec.Word}
    (ok : Program.Verified s p pre (fun w g => w.Valid g ∧ w.read g = value g))
    (hb : (p.run s).1.InBounds (p.run s).2) :
    Checked s q (MultiEq.lift p) UInt32.InBounds pre (fun w g => w.Valid g)
      (fun w g => w.read g = value g) :=
  ⟨MultiEq.Verified.lift ok (fun _ _ h => h), hb⟩

private theorem xor_checked (s : Build) (q : MultiEq) (x y : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) :
    Checked s q (MultiEq.lift (UInt32.xor x y)) UInt32.InBounds
      (fun g => x.Valid g ∧ y.Valid g) (fun a g => a.Valid g)
      (fun a g => a.read g = x.read g ^^^ y.read g) :=
  liftWord (UInt32.xor_verified s x y hx hy) (UInt32.xor_inBounds s x y hx hy)

theorem xor3_checked (s : Build) (q : MultiEq) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    Checked s q (xor3 x y z) UInt32.InBounds
      (fun g => (x.Valid g ∧ y.Valid g) ∧ z.Valid g) (fun a g => a.Valid g)
      (fun a g => a.read g = x.read g ^^^ y.read g ^^^ z.read g) := by
  let first := (xor_checked s q x y hx hy).frame (fun _ _ h => UInt32.valid_agrees h hz)
  unfold xor3
  refine first.bind ?_ (wordSem_frame first.resultBounds (fun g h agree => by
    rw [UInt32.read_agrees agree (UInt32.inBounds_mono hx first.verified.extends),
      UInt32.read_agrees agree (UInt32.inBounds_mono hy first.verified.extends)]))
  exact (xor_checked _ _ _ z first.resultBounds (UInt32.inBounds_mono hz first.verified.extends)).adjust
    (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ _ _ hh h => by rw [hh, h])

end Zcash.Pools.Sprout.Circuit.Sha256
