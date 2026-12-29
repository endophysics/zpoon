module

public import Zcash.Pools.Sapling.Circuit.BlakeTrace
public import Zcash.Primitives.Blake2s256.Model

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open Zcash.Primitives.Blake2s256
open Compression (IV SIGMA)

abbrev Words (n : Nat) := Vector UInt32Ref n

def Words.read (get : Lookup) (w : Words n) : Vector (BitVec 32) n := w.map (UInt32Ref.read get)

def Words.Bits (get : Lookup) (w : Words n) : Prop := ∀ i : Fin n, w[i].IsBitWord get

@[simp] theorem Words.read_get (get : Lookup) (w : Words n) (i : Fin n) :
    (w.read get)[i] = w[i].read get := by simp [Words.read]

@[simp] theorem Words.read_set (get : Lookup) (v : Words n) (i : Fin n) (x : UInt32Ref) :
    Words.read get (v.set i x) = (v.read get).set i (x.read get) := by simp [Words.read]

theorem Words.bits_set (get : Lookup) (v : Words n) (i : Fin n) (x : UInt32Ref)
    (hv : v.Bits get) (hx : x.IsBitWord get) : Words.Bits get (v.set i x) := by
  intro j
  simp only [Fin.getElem_fin, Vector.getElem_set]
  split
  · exact hx
  · exact hv j

theorem Program.then_verified (p : Program α) (next : α → Program β)
    {get : Lookup} {strict : Bool} {P : α → Prop} {Q : β → Prop}
    (h : p.Verified get strict P) (k : ∀ a, P a → (next a).Verified get strict Q) :
    (p >>= next).Verified get strict Q :=
  p.verified_bind next get strict Q (p.verified_mono get strict h k)

/-- The selected sequence of word allocations for `mixing_g`. The functional
    interpretation is the existing `Compression.Spec.mix` (not a second hash). -/
def mix (v : Words 16) (a b c d : Fin 16) (x y : UInt32Ref) : Program (Words 16) := do
  let wa ← add3 v[a] v[b] x
  let v := v.set a wa
  let wd ← xor v[d] v[a]
  let v := v.set d (wd.rotate 16)
  let wc ← add2 v[c] v[d]
  let v := v.set c wc
  let wb ← xor v[b] v[c]
  let v := v.set b (wb.rotate 12)
  let wa ← add3 v[a] v[b] y
  let v := v.set a wa
  let wd ← xor v[d] v[a]
  let v := v.set d (wd.rotate 8)
  let wc ← add2 v[c] v[d]
  let v := v.set c wc
  let wb ← xor v[b] v[c]
  pure (v.set b (wb.rotate 7))

private theorem mix_verified (get : Lookup) (strict : Bool) (v : Words 16)
    (a b c d : Fin 16) (x y : UInt32Ref) (hv : v.Bits get)
    (hx : x.IsBitWord get) (hy : y.IsBitWord get) :
    (mix v a b c d x y).Verified get strict fun out =>
      out.Bits get ∧ (strict = true → out.read get =
        Compression.Spec.mix (v.read get) a b c d (x.read get) (y.read get)) := by
  unfold mix
  apply Program.then_verified _ _ (add3_verified get strict _ _ _ (hv a) (hv b) hx)
  intro aa ha
  have h1 := v.bits_set get a aa hv ha.1
  apply Program.then_verified _ _ (xor_verified get strict _ _ (h1 d) (h1 a))
  intro dd hd
  have h2 := Words.bits_set get _ d (dd.rotate 16) h1 (dd.bits_rotate get 16 hd.1)
  apply Program.then_verified _ _ (add2_verified get strict _ _ (h2 c) (h2 d))
  intro cc hc
  have h3 := Words.bits_set get _ c cc h2 hc.1
  apply Program.then_verified _ _ (xor_verified get strict _ _ (h3 b) (h3 c))
  intro bb hb
  have h4 := Words.bits_set get _ b (bb.rotate 12) h3 (bb.bits_rotate get 12 hb.1)
  apply Program.then_verified _ _ (add3_verified get strict _ _ _ (h4 a) (h4 b) hy)
  intro aa' ha'
  have h5 := Words.bits_set get _ a aa' h4 ha'.1
  apply Program.then_verified _ _ (xor_verified get strict _ _ (h5 d) (h5 a))
  intro dd' hd'
  have h6 := Words.bits_set get _ d (dd'.rotate 8) h5 (dd'.bits_rotate get 8 hd'.1)
  apply Program.then_verified _ _ (add2_verified get strict _ _ (h6 c) (h6 d))
  intro cc' hc'
  have h7 := Words.bits_set get _ c cc' h6 hc'.1
  apply Program.then_verified _ _ (xor_verified get strict _ _ (h7 b) (h7 c))
  intro bb' hb'
  refine ⟨Words.bits_set get _ b (bb'.rotate 7) h7 (bb'.bits_rotate get 7 hb'.1), ?_⟩
  intro on
  dsimp only [Compression.Spec.mix]
  simp only [Words.read_set, UInt32Ref.read_rotate, hb'.2 on, hc'.2 on, hd'.2 on, ha'.2 on,
    hb.2 on, hc.2 on, hd.2 on, ha.2 on, ← Words.read_get]

/-- Four column mixes, then four diagonals, in Bellman's allocation order. -/
def round (m : Words 16) (i : Nat) (v : Words 16) : Program (Words 16) := do
  let s := SIGMA[i % 10]
  let v ← mix v 0 4  8 12 m[s[0]]  m[s[1]]
  let v ← mix v 1 5  9 13 m[s[2]]  m[s[3]]
  let v ← mix v 2 6 10 14 m[s[4]]  m[s[5]]
  let v ← mix v 3 7 11 15 m[s[6]]  m[s[7]]
  let v ← mix v 0 5 10 15 m[s[8]]  m[s[9]]
  let v ← mix v 1 6 11 12 m[s[10]] m[s[11]]
  let v ← mix v 2 7  8 13 m[s[12]] m[s[13]]
  mix v 3 4  9 14 m[s[14]] m[s[15]]

private theorem round_verified (get : Lookup) (strict : Bool) (m : Words 16) (i : Nat)
    (v : Words 16) (hm : m.Bits get) (hv : v.Bits get) :
    (round m i v).Verified get strict fun out =>
      out.Bits get ∧ (strict = true → out.read get = Compression.Spec.round (m.read get) i (v.read get)) := by
  unfold round
  dsimp only
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ hv (hm _) (hm _))
  intro v1 h1
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ h1.1 (hm _) (hm _))
  intro v2 h2
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ h2.1 (hm _) (hm _))
  intro v3 h3
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ h3.1 (hm _) (hm _))
  intro v4 h4
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ h4.1 (hm _) (hm _))
  intro v5 h5
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ h5.1 (hm _) (hm _))
  intro v6 h6
  apply Program.then_verified _ _ (mix_verified get strict _ _ _ _ _ _ _ h6.1 (hm _) (hm _))
  intro v7 h7
  apply Program.verified_mono _ get strict (mix_verified get strict _ _ _ _ _ _ _ h7.1 (hm _) (hm _))
  intro r hr
  refine ⟨hr.1, ?_⟩
  intro on
  simpa only [Compression.Spec.round, h7.2 on, h6.2 on, h5.2 on, h4.2 on, h3.2 on,
    h2.2 on, h1.2 on, Words.read_get] using hr.2 on

def rounds (m v : Words 16) : Nat → Program (Words 16)
  | 0 => pure v
  | i + 1 => do round m i (← rounds m v i)

theorem rounds_verified (get : Lookup) (strict : Bool) (m v : Words 16) (n : Nat)
    (hm : m.Bits get) (hv : v.Bits get) :
    (rounds m v n).Verified get strict fun out =>
      out.Bits get ∧ (strict = true → out.read get =
        Compression.Spec.rounds (m.read get) (v.read get) n) := by
  induction n with
  | zero => exact ⟨hv, fun _ => rfl⟩
  | succ n ih =>
    rw [rounds]
    apply Program.then_verified _ _ ih
    intro r hr
    apply Program.verified_mono _ get strict (round_verified get strict m n r hm hr.1)
    intro out ho
    exact ⟨ho.1, fun h => by rw [Compression.Spec.rounds, ← hr.2 h]; exact ho.2 h⟩

def Program.sequence : {n : Nat} → (Fin n → Program α) → Program (Vector α n)
  | 0, _ => pure #v[]
  | n + 1, fs => do
    let pre ← sequence fun i => fs i.castSucc
    pure (pre.push (← fs (Fin.last n)))

theorem Program.sequence_verified (get : Lookup) (strict : Bool) (f : Fin n → Program α)
    (P : Fin n → α → Prop) (h : ∀ i, (f i).Verified get strict (P i)) :
    (Program.sequence f).Verified get strict (fun w => ∀ i : Fin n, P i w[i]) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Program.sequence]
    apply Program.then_verified _ _ (ih _ _ (fun i => h i.castSucc))
    intro pre hp
    apply Program.then_verified _ _ (h (Fin.last n))
    intro last hl i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.getElem_fin] using hl
    · simpa [Fin.getElem_fin, j.isLt] using hp j

def feedWord (h : Words 8) (v : Words 16) (i : Fin 8) : Program UInt32Ref := do
  xor (← xor h[i] v[i.val]) v[i.val + 8]

def feed (h : Words 8) (v : Words 16) : Program (Words 8) := Program.sequence (feedWord h v)

theorem feed_verified (get : Lookup) (strict : Bool) (h : Words 8) (v : Words 16)
    (hh : h.Bits get) (hv : v.Bits get) :
    (feed h v).Verified get strict fun out => out.Bits get ∧ (strict = true →
      out.read get = Vector.ofFn fun i : Fin 8 => h[i].read get ^^^ v[i.val].read get ^^^ v[i.val + 8].read get) := by
  have each (i : Fin 8) : (feedWord h v i).Verified get strict
      (WordResult get strict (h[i].read get ^^^ v[i.val].read get ^^^ v[i.val + 8].read get)) := by
    unfold feedWord
    apply Program.then_verified _ _ (xor_verified get strict _ _ (hh i) (hv ⟨i.val, by omega⟩))
    intro w hw
    apply Program.verified_mono _ get strict (xor_verified get strict _ _ hw.1 (hv ⟨i.val + 8, by omega⟩))
    intro z hz
    exact ⟨hz.1, fun on => by simp only [hz.2 on, hw.2 on, Fin.getElem_fin]⟩
  apply Program.verified_mono _ get strict (Program.sequence_verified get strict _ _ each)
  intro out ho
  refine ⟨fun i => (ho i).1, ?_⟩
  intro on
  apply Vector.ext
  intro i hi
  simpa [Words.read] using (ho ⟨i, hi⟩).2 on

end Zcash.Pools.Sapling.Circuit.Blake
