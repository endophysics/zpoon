module

public import Zcash.Pools.Sprout.Circuit.AmountBits

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

namespace Program

def Stable (s : Build) (p : Lookup → Prop) : Prop :=
  ∀ x y, s.Agrees x y → p x → p y

namespace Stable

theorem triv (s : Build) : Stable s (fun _ => True) := fun _ _ _ _ => trivial

theorem constant (s : Build) (p : Prop) : Stable s (fun _ => p) := fun _ _ _ h => h

theorem mono {s t : Build} {p : Lookup → Prop} (hp : Stable s p) (e : s.Extends t) : Stable t p :=
  fun x y ha => hp x y (fun v hv => ha v (e.inBounds hv))

theorem conj {s : Build} {p q : Lookup → Prop} (hp : Stable s p) (hq : Stable s q) :
    Stable s (fun get => p get ∧ q get) :=
  fun x y ha h => ⟨hp x y ha h.1, hq x y ha h.2⟩

end Stable

/-- A synthesis step with separate obligations for arbitrary valuations and
    the actual forward assignment. In particular a raw allocated bit may be
    Boolean under any satisfying valuation, but only the forward run must
    read back the specific bit supplied as its source. -/
structure Flow (s : Build) (p : Program α) (inputSound inputBuild : Lookup → Prop)
    (outputSound outputBuild : α → Lookup → Prop) : Prop where
  «extends» : s.Extends (p.run s).2
  fits : s.Fits → (p.run s).2.Fits
  «scoped» : s.system.WellFormed → (p.run s).2.system.WellFormed
  sound : ∀ get, get (.primary 0) = 1 → (p.run s).2.RowsHold get →
    inputSound get → outputSound (p.run s).1 get
  complete : s.system.WellFormed → s.Fits → s.RowsHold s.assignment.get → inputBuild s.assignment.get →
    let (a, t) := p.run s
    t.Fits ∧ t.RowsHold t.assignment.get ∧ outputSound a t.assignment.get ∧ outputBuild a t.assignment.get

namespace Flow

theorem ofVerified {s : Build} {p : Program α} {pre : Lookup → Prop} {post build : α → Lookup → Prop}
    (h : Verified s p pre post)
    (realizes : s.Fits → build (p.run s).1 (p.run s).2.assignment.get) :
    Flow s p pre pre post build := by
  refine ⟨h.extends, h.fits, h.scoped, h.sound, ?_⟩
  intro hw hf hr hp
  obtain ⟨htf, htr, hout⟩ := h.complete hw hf hr hp
  exact ⟨htf, htr, hout, realizes hf⟩

theorem checked {s : Build} {p : Program α} {pre : Lookup → Prop} {post : α → Lookup → Prop}
    (h : Verified s p pre post) : Flow s p pre pre post (fun _ _ => True) :=
  ofVerified h fun _ => trivial

theorem pure {s : Build} {a : α} {inS inC : Lookup → Prop} {outS outC : α → Lookup → Prop}
    (hs : ∀ get, inS get → outS a get) (hc : ∀ get, inC get → outS a get ∧ outC a get) :
    Flow s (Pure.pure a) inS inC outS outC :=
  ⟨Build.Extends.refl _, id, id, fun get _ _ hi => hs get hi,
    fun _ hf hr hi => ⟨hf, hr, hc _ hi⟩⟩

theorem mono {s : Build} {p : Program α} {inS inC inS' inC' : Lookup → Prop}
    {outS outC outS' outC' : α → Lookup → Prop}
    (h : Flow s p inS inC outS outC)
    (hs : ∀ get, inS' get → inS get) (hc : ∀ get, inC' get → inC get)
    (ks : ∀ a get, outS a get → outS' a get)
    (kc : ∀ a get, outS a get → outC a get → outC' a get) :
    Flow s p inS' inC' outS' outC' := by
  refine ⟨h.extends, h.fits, h.scoped, fun get h1 hr hi => ks _ _ (h.sound get h1 hr (hs _ hi)), ?_⟩
  intro hw hf hr hi
  obtain ⟨htf, htr, hout, hbuild⟩ := h.complete hw hf hr (hc _ hi)
  exact ⟨htf, htr, ks _ _ hout, kc _ _ hout hbuild⟩

theorem bind {s : Build} {p : Program α} {q : α → Program β}
    {inS inC : Lookup → Prop} {midS midC : α → Lookup → Prop} {outS outC : β → Lookup → Prop}
    (h : Flow s p inS inC midS midC)
    (k : Flow (p.run s).2 (q (p.run s).1) (midS (p.run s).1)
      (fun get => midS (p.run s).1 get ∧ midC (p.run s).1 get) outS outC) :
    Flow s (p >>= q) inS inC outS outC := by
  refine ⟨h.extends.trans k.extends h.fits, k.fits ∘ h.fits, k.scoped ∘ h.scoped,
    fun get h1 hr hi => k.sound get h1 hr (h.sound get h1 (k.extends.rowsHold hr) hi), ?_⟩
  intro hw hf hr hi
  obtain ⟨htf, htr, hout, hbuild⟩ := h.complete hw hf hr hi
  exact k.complete (h.scoped hw) htf htr ⟨hout, hbuild⟩

/-- Preserve incoming facts about already allocated ports under either use
    of the step. The producer uses agreement only on those exact wires. -/
theorem frame {s : Build} {p : Program α} {inS inC frameS frameC : Lookup → Prop}
    {outS outC : α → Lookup → Prop}
    (h : Flow s p inS inC outS outC)
    (hs : ∀ x y, s.Agrees x y → frameS x → frameS y)
    (hc : ∀ x y, s.Agrees x y → frameC x → frameC y) :
    Flow s p (fun get => inS get ∧ frameS get) (fun get => inC get ∧ frameS get ∧ frameC get)
      (fun a get => outS a get ∧ frameS get) (fun a get => outC a get ∧ frameC get) := by
  refine ⟨h.extends, h.fits, h.scoped, fun get h1 hr hi => ⟨h.sound get h1 hr hi.1, hi.2⟩, ?_⟩
  intro hw hf hr hi
  obtain ⟨htf, htr, hout, hbuild⟩ := h.complete hw hf hr hi.1
  have agrees := h.extends.agrees hf
  exact ⟨htf, htr, ⟨hout, hs _ _ agrees hi.2.1⟩, ⟨hbuild, hc _ _ agrees hi.2.2⟩⟩

/-- Use a step inside an existing context, threading all of the earlier
    semantic facts and all of the earlier producer equalities. -/
theorem inContext {s : Build} {p : Program α} {inS inC frameS frameC : Lookup → Prop}
    {outS outC : α → Lookup → Prop}
    (h : Flow s p inS inC outS outC)
    (hs : Stable s frameS) (hc : Stable s frameC)
    (needSound : ∀ get, frameS get → inS get)
    (needBuild : ∀ get, frameS get → frameC get → inC get) :
    Flow s p frameS (fun get => frameS get ∧ frameC get)
      (fun a get => outS a get ∧ frameS get) (fun a get => outC a get ∧ frameC get) :=
  (h.frame hs hc).mono (fun get hS => ⟨needSound get hS, hS⟩)
    (fun get hB => ⟨needBuild get hB.1 hB.2, hB⟩) (fun _ _ hOut => hOut) (fun _ _ _ hOut => hOut)

theorem unconstrained {s : Build} {p : Program α} {frameS frameC : Lookup → Prop}
    {outS outC : α → Lookup → Prop}
    (h : Flow s p (fun _ => True) (fun _ => True) outS outC)
    (hs : Stable s frameS) (hc : Stable s frameC) :
    Flow s p frameS (fun get => frameS get ∧ frameC get)
      (fun a get => outS a get ∧ frameS get) (fun a get => outC a get ∧ frameC get) :=
  h.inContext hs hc (fun _ _ => trivial) (fun _ _ _ => trivial)

end Flow
end Program

theorem bitsBounds_mono {s t : Build} {bits : Vector Bit n}
    (haveBounds : BitsBounds s bits) (ext : s.Extends t) : BitsBounds t bits :=
  fun i => (haveBounds i).mono ext

theorem bitsValid_agrees {s : Build} {bits : Vector Bit n} {x y : Lookup}
    (ha : s.Agrees x y) (hb : BitsBounds s bits) (hx : BitsValid x bits) : BitsValid y bits :=
  fun i => (Bit.valid_agrees ha (hb i)).mp (hx i)

theorem readBits_agrees {s : Build} {bits : Vector Bit n} {x y : Lookup}
    (ha : s.Agrees x y) (hb : BitsBounds s bits) :
    bits.map (Bit.read x) = bits.map (Bit.read y) := by
  ext i hi
  simpa only [Vector.getElem_map, Fin.getElem_fin] using Bit.read_agrees ha (hb ⟨i, hi⟩)

theorem bitsValid_stable {s : Build} {bits : Vector Bit n} (hb : BitsBounds s bits) :
    Program.Stable s (fun get => BitsValid get bits) :=
  fun _ _ ha hv => bitsValid_agrees ha hb hv

theorem readBits_stable {s : Build} {bits : Vector Bit n} (hb : BitsBounds s bits) (value : Vector Bool n) :
    Program.Stable s (fun get => bits.map (Bit.read get) = value) :=
  fun _ _ ha hv => (readBits_agrees ha hb).symm.trans hv

theorem allocBits_flow (s : Build) (bits : Vector Bool n) :
    Program.Flow s (allocBits bits) (fun _ => True) (fun _ => True) (fun out get => BitsValid get out)
      (fun out get => out.map (Bit.read get) = bits) := by
  apply Program.Flow.ofVerified (allocBits_verified s bits)
  intro hf
  ext i hi
  have h := allocBits_read s bits ⟨i, hi⟩ hf
  generalize he : (allocBits bits).run s = r at h ⊢
  cases r
  simpa only [Vector.getElem_map, Fin.getElem_fin] using h

end Zcash.Pools.Sprout.Circuit
