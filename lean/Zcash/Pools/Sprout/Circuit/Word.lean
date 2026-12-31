module

public import Zcash.Pools.Sprout.Circuit.WordCore
public import Zcash.Pools.Sprout.Circuit.Bit

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit
namespace UInt32

open Zcash.Primitives.Sha256.Fips.Spec (Ch Maj)

def xor (x y : UInt32) : Program UInt32 := do
  let v ← Vector.ofFnM fun i : Fin 32 => x.bits[i].xor y.bits[i]
  return ⟨v⟩

def shaCh (x y z : UInt32) : Program UInt32 := do
  let v ← Vector.ofFnM fun i : Fin 32 => Bit.ch x.bits[i] y.bits[i] z.bits[i]
  return ⟨v⟩

def shaMaj (x y z : UInt32) : Program UInt32 := do
  let v ← Vector.ofFnM fun i : Fin 32 => Bit.maj x.bits[i] y.bits[i] z.bits[i]
  return ⟨v⟩

theorem xor_primaryCount (s : Build) (x y : UInt32) :
    ((x.xor y).run s).2.primaryCount = s.primaryCount :=
  Bit.ofFnM_primaryCount (fun i t => Bit.xor_primaryCount t x.bits[i] y.bits[i]) s

theorem shaCh_primaryCount (s : Build) (x y z : UInt32) :
    ((shaCh x y z).run s).2.primaryCount = s.primaryCount :=
  Bit.ofFnM_primaryCount (fun i t => Bit.ch_primaryCount t x.bits[i] y.bits[i] z.bits[i]) s

theorem shaMaj_primaryCount (s : Build) (x y z : UInt32) :
    ((shaMaj x y z).run s).2.primaryCount = s.primaryCount :=
  Bit.ofFnM_primaryCount (fun i t => Bit.maj_primaryCount t x.bits[i] y.bits[i] z.bits[i]) s

theorem xor_shape (x y : UInt32) : Program.ShapeEq (x.xor y) (x.xor y) :=
  (Bit.ofFnM_shape fun i : Fin 32 => Bit.xor_shape x.bits[i] y.bits[i]).bind
    fun _ => Program.ShapeEq.pure _

theorem shaCh_shape (x y z : UInt32) : Program.ShapeEq (shaCh x y z) (shaCh x y z) :=
  (Bit.ofFnM_shape fun i : Fin 32 => Bit.ch_shape x.bits[i] y.bits[i] z.bits[i]).bind
    fun _ => Program.ShapeEq.pure _

theorem shaMaj_shape (x y z : UInt32) : Program.ShapeEq (shaMaj x y z) (shaMaj x y z) :=
  (Bit.ofFnM_shape fun i : Fin 32 => Bit.maj_shape x.bits[i] y.bits[i] z.bits[i]).bind
    fun _ => Program.ShapeEq.pure _

private theorem xor_spec (s : Build) (x y : UInt32) (hx : x.InBounds s) (hy : y.InBounds s) :
    ((x.xor y).run s).1.InBounds ((x.xor y).run s).2 ∧
    Program.Verified s (x.xor y) (fun g => x.Valid g ∧ y.Valid g)
      (fun z g => z.Valid g ∧ z.read g = x.read g ^^^ y.read g) := by
  let f (i : Fin 32) := x.bits[i].xor y.bits[i]
  let post (i : Fin 32) (b : Bit) (g : Lookup) :=
    b.Valid g ∧ b.read g = (x.bits[i].read g ^^ y.bits[i].read g)
  obtain ⟨hb, hv⟩ := Bit.ofFnM_verified f (fun t => x.InBounds t ∧ y.InBounds t)
    (fun g => x.Valid g ∧ y.Valid g) post
    (fun he h => ⟨inBounds_mono h.1 he, inBounds_mono h.2 he⟩)
    (fun h ha hp => ⟨valid_agrees ha h.1 hp.1, valid_agrees ha h.2 hp.2⟩)
    (fun h hb ha hp => by
      refine ⟨(Bit.valid_agrees ha hb).mp hp.1, ?_⟩
      simpa only [← Bit.read_agrees ha hb, ← Bit.read_agrees ha (h.1 _),
        ← Bit.read_agrees ha (h.2 _)] using hp.2)
    (fun i t ht =>
      ⟨Bit.xor_inBounds t x.bits[i] y.bits[i] (ht.1 i) (ht.2 i),
       (Bit.xor_verified t x.bits[i] y.bits[i] (ht.1 i) (ht.2 i)).mono
         (fun _ h => ⟨h.1 i, h.2 i⟩) (fun _ _ h => h)⟩) s ⟨hx, hy⟩
  refine ⟨hb, hv.bind (Program.Verified.pure ?_)⟩
  intro g h
  refine ⟨fun i => (h i).1, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, read_get _ _ ⟨i, hi⟩, read_get _ _ ⟨i, hi⟩, read_get _ _ ⟨i, hi⟩]
  exact (h ⟨i, hi⟩).2

theorem xor_inBounds (s : Build) (x y : UInt32) (hx : x.InBounds s) (hy : y.InBounds s) :
    ((x.xor y).run s).1.InBounds ((x.xor y).run s).2 := (xor_spec s x y hx hy).1

theorem xor_verified (s : Build) (x y : UInt32) (hx : x.InBounds s) (hy : y.InBounds s) :
    Program.Verified s (x.xor y) (fun g => x.Valid g ∧ y.Valid g)
      (fun z g => z.Valid g ∧ z.read g = x.read g ^^^ y.read g) := (xor_spec s x y hx hy).2

private theorem tri_spec (op : Bit → Bit → Bit → Program Bit) (bop : Bool → Bool → Bool → Bool)
    (wop : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (meaning : ∀ a b c (i : Fin 32), (wop a b c).getLsbD i.val =
      bop (a.getLsbD i.val) (b.getLsbD i.val) (c.getLsbD i.val))
    (gate : ∀ s a b c, a.InBounds s → b.InBounds s → c.InBounds s →
      ((op a b c).run s).1.InBounds ((op a b c).run s).2 ∧
      Program.Verified s (op a b c) (fun g => a.Valid g ∧ b.Valid g ∧ c.Valid g)
        (fun d g => d.Valid g ∧ d.read g = bop (a.read g) (b.read g) (c.read g)))
    (s : Build) (x y z : UInt32) (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    let pr : Program UInt32 := do
      let v ← Vector.ofFnM fun i : Fin 32 => op x.bits[i] y.bits[i] z.bits[i]
      return ⟨v⟩
    (pr.run s).1.InBounds (pr.run s).2 ∧ Program.Verified s pr
      (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun a g => a.Valid g ∧ a.read g = wop (x.read g) (y.read g) (z.read g)) := by
  let f (i : Fin 32) := op x.bits[i] y.bits[i] z.bits[i]
  let post (i : Fin 32) (r : Bit) (g : Lookup) :=
    r.Valid g ∧ r.read g = bop (x.bits[i].read g) (y.bits[i].read g) (z.bits[i].read g)
  obtain ⟨hb, hv⟩ := Bit.ofFnM_verified f (fun t => x.InBounds t ∧ y.InBounds t ∧ z.InBounds t)
    (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g) post
    (fun he h => ⟨inBounds_mono h.1 he, inBounds_mono h.2.1 he, inBounds_mono h.2.2 he⟩)
    (fun h ha hp => ⟨valid_agrees ha h.1 hp.1, valid_agrees ha h.2.1 hp.2.1,
      valid_agrees ha h.2.2 hp.2.2⟩)
    (fun h hb ha hp => by
      refine ⟨(Bit.valid_agrees ha hb).mp hp.1, ?_⟩
      simpa only [← Bit.read_agrees ha hb, ← Bit.read_agrees ha (h.1 _),
        ← Bit.read_agrees ha (h.2.1 _), ← Bit.read_agrees ha (h.2.2 _)] using hp.2)
    (fun i t ht =>
      let h := gate t _ _ _ (ht.1 i) (ht.2.1 i) (ht.2.2 i)
      ⟨h.1, h.2.mono (fun _ h => ⟨h.1 i, h.2.1 i, h.2.2 i⟩) (fun _ _ h => h)⟩) s ⟨hx, hy, hz⟩
  refine ⟨hb, hv.bind (Program.Verified.pure ?_)⟩
  intro g h
  refine ⟨fun i => (h i).1, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [meaning _ _ _ ⟨i, hi⟩,
    read_get _ _ ⟨i, hi⟩, read_get _ _ ⟨i, hi⟩, read_get _ _ ⟨i, hi⟩, read_get _ _ ⟨i, hi⟩]
  exact (h ⟨i, hi⟩).2

private theorem shaCh_spec (s : Build) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    ((shaCh x y z).run s).1.InBounds ((shaCh x y z).run s).2 ∧
    Program.Verified s (shaCh x y z) (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun a g => a.Valid g ∧ a.read g = Ch (x.read g) (y.read g) (z.read g)) :=
  tri_spec Bit.ch (fun a b c => (a && b) ^^ (!a && c)) Ch
    (by intro a b c i; simp [Ch, i.isLt])
    (fun t a b c ha hb hc => ⟨Bit.ch_inBounds t a b c ha hb hc,
      Bit.ch_verified t a b c ha hb hc⟩) s x y z hx hy hz

private theorem shaMaj_spec (s : Build) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    ((shaMaj x y z).run s).1.InBounds ((shaMaj x y z).run s).2 ∧
    Program.Verified s (shaMaj x y z) (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun a g => a.Valid g ∧ a.read g = Maj (x.read g) (y.read g) (z.read g)) :=
  tri_spec Bit.maj (fun a b c => (a && b) ^^ (a && c) ^^ (b && c)) Maj
    (by intro a b c i; simp [Maj])
    (fun t a b c ha hb hc => ⟨Bit.maj_inBounds t a b c ha hb hc,
      Bit.maj_verified t a b c ha hb hc⟩) s x y z hx hy hz

theorem shaCh_inBounds (s : Build) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    ((shaCh x y z).run s).1.InBounds ((shaCh x y z).run s).2 := (shaCh_spec s x y z hx hy hz).1

theorem shaCh_verified (s : Build) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    Program.Verified s (shaCh x y z) (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun a g => a.Valid g ∧ a.read g = Ch (x.read g) (y.read g) (z.read g)) :=
  (shaCh_spec s x y z hx hy hz).2

theorem shaMaj_inBounds (s : Build) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    ((shaMaj x y z).run s).1.InBounds ((shaMaj x y z).run s).2 := (shaMaj_spec s x y z hx hy hz).1

theorem shaMaj_verified (s : Build) (x y z : UInt32)
    (hx : x.InBounds s) (hy : y.InBounds s) (hz : z.InBounds s) :
    Program.Verified s (shaMaj x y z) (fun g => x.Valid g ∧ y.Valid g ∧ z.Valid g)
      (fun a g => a.Valid g ∧ a.read g = Maj (x.read g) (y.read g) (z.read g)) :=
  (shaMaj_spec s x y z hx hy hz).2

end UInt32
end Zcash.Pools.Sprout.Circuit
