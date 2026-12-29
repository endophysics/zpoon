module

public import Zcash.Pools.Sapling.Circuit.SystemStrict
public import Zcash.Pools.Sapling.Circuit.GadgetRepresentation
public import Zcash.Pools.Sapling.NoteTree.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System.Strict

open R1CS

/-- Source wires of an AND gate: these are symbolic sets only for comparison
    of the represented Boolean conjunction, not for matrix identity. -/
abbrev Supports := List (Var × List Var)

def findSupport (v : Var) (supports : Supports) : Option (List Var) :=
  (supports.find? fun p => decide (p.1 = v)).map Prod.snd

def sameSupport (a b : List Var) : Bool :=
  a.all (fun v => decide (v ∈ b)) && b.all (fun v => decide (v ∈ a))

theorem sameSupport_all (a b : List Var) (h : sameSupport a b = true) (p : Var → Bool) :
    a.all p = b.all p := by
  have hh : (∀ v ∈ a, v ∈ b) ∧ (∀ v ∈ b, v ∈ a) := by simpa [sameSupport] using h
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun ha v hv => ha v (hh.2 v hv), fun hb v hv => hb v (hh.1 v hv)⟩

/-- Validate the abstract continuation of Bellman's strict scan. A guard for
    a zero digit must be the conjunction of all already consumed one-digit
    wires. Conjunction support is propagated from exactly the enforced rows. -/
def checkScan : List Gate → List Bool → List Var → Supports → List Var → Bool
  | [], limit, bits, _, _ => limit.isEmpty && bits.isEmpty
  | .alloc out :: rest, true :: limit, v :: bits, supports, ones =>
    decide (v = out) && checkScan rest limit bits ((out, [out]) :: supports) (out :: ones)
  | .conditional stop out :: rest, false :: limit, v :: bits, supports, ones =>
    match findSupport stop supports with
    | none => false
    | some seen => decide (v = out) && sameSupport seen ones && checkScan rest limit bits supports ones
  | .conjunction a b out :: rest, limit, bits, supports, ones =>
    match findSupport a supports, findSupport b supports with
    | some xs, some ys => checkScan rest limit bits ((out, xs ++ ys) :: supports) ones
    | _, _ => false
  | _, _, _, _, _ => false

def Supports.Sound (supports : Supports) (σ : Var → Fr) : Prop :=
  ∀ (v : Var) (ws : List Var), (v, ws) ∈ supports →
    IsBit σ v ∧ readBit (σ v) = ws.all (readBit ∘ σ)

theorem findSupport_sound (σ : Var → Fr) (supports : Supports) (hs : supports.Sound σ)
    (v : Var) (ws : List Var) (hf : findSupport v supports = some ws) :
    IsBit σ v ∧ readBit (σ v) = ws.all (readBit ∘ σ) := by
  unfold findSupport at hf
  cases hfind : supports.find? (fun p => decide (p.1 = v)) with
  | none => simp [hfind] at hf
  | some pair =>
    obtain ⟨w, bits⟩ := pair
    have htrue : (fun p : Var × List Var => decide (p.1 = v)) (w, bits) = true :=
      List.find?_some (p := fun p : Var × List Var => decide (p.1 = v)) hfind
    have hw : w = v := of_decide_eq_true htrue
    have hb : bits = ws := by simpa [hfind] using hf
    subst w
    subst bits
    exact hs v ws (List.mem_of_find?_eq_some hfind)

theorem conj_read (σ : Var → Fr) {a b out : Var} (ha : IsBit σ a) (hb : IsBit σ b)
    (hr : (Gate.conjunction a b out).row.Holds σ) :
    readBit (σ out) = (readBit (σ a) && readBit (σ b)) := by
  have he : σ a * σ b = σ out := by simpa [Gate.row, Constraint.Holds] using hr
  unfold IsBit at ha hb
  rw [← he, ← ha, ← hb]
  cases readBit (σ a) <;> cases readBit (σ b) <;> simp [bit, readBit]

theorem checkScan_sound (σ : Var → Fr) (h1 : σ (.primary 0) = 1) (gates : List Gate)
    (limit : List Bool) (bits : List Var) (supports : Supports) (ones : List Var)
    (hS : supports.Sound σ) (hR : GadgetRows.Holds σ (gates.map Gate.row))
    (hC : checkScan gates limit bits supports ones = true) :
    StrictScan (ones.all (readBit ∘ σ)) limit (bits.map (readBit ∘ σ)) := by
  induction gates generalizing limit bits supports ones with
  | nil =>
    cases limit <;> cases bits <;> simp_all [checkScan, StrictScan]
  | cons g rest ih =>
    have hG := hR g.row (by simp)
    have hT : GadgetRows.Holds σ (rest.map Gate.row) := fun r hr => hR r (by simp [hr])
    cases g with
    | conjunction a b out =>
      cases ha : findSupport a supports with
      | none => simp [checkScan, ha] at hC
      | some xs =>
        cases hb : findSupport b supports with
        | none => simp [checkScan, ha, hb] at hC
        | some ys =>
          have hla := findSupport_sound σ supports hS a xs ha
          have hlb := findSupport_sound σ supports hS b ys hb
          have hc : checkScan rest limit bits ((out, xs ++ ys) :: supports) ones = true := by
            simpa only [checkScan, ha, hb] using hC
          apply ih _ _ _ _ _ hT hc
          intro v vs hm
          rcases List.mem_cons.mp hm with he | hm
          · have ⟨hv, hvbits⟩ := Prod.mk.inj he
            rw [hv, hvbits]
            refine ⟨Gate.bit_of_row σ h1 (.conjunction a b out) ?_ hG, ?_⟩
            · intro v hv
              simp only [Gate.uses, List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl
              · exact hla.1
              · exact hlb.1
            · rw [conj_read σ hla.1 hlb.1 hG, hla.2, hlb.2, List.all_append]
          · exact hS v vs hm
    | alloc out =>
      cases limit with
      | nil => simp [checkScan] at hC
      | cons k ks =>
        cases bits with
        | nil => cases k <;> simp [checkScan] at hC
        | cons v vs =>
          cases k with
          | false => simp [checkScan] at hC
          | true =>
            have ⟨hv, hc⟩ : v = out ∧
                checkScan rest ks vs ((out, [out]) :: supports) (out :: ones) = true := by
              simpa [checkScan] using hC
            subst v
            have hs : Supports.Sound ((out, [out]) :: supports) σ := by
              intro v bs hm
              rcases List.mem_cons.mp hm with he | hm
              · have ⟨hv, hvbits⟩ := Prod.mk.inj he
                rw [hv, hvbits]
                exact ⟨(GadgetRows.boolean_holds σ h1 out).mp hG, by simp⟩
              · exact hS v bs hm
            have he := ih ks vs ((out, [out]) :: supports) (out :: ones) hs hT hc
            simpa only [StrictScan, List.map_cons, List.all_cons, Function.comp_apply, Bool.and_comm] using he
    | conditional stop out =>
      cases limit with
      | nil => simp [checkScan] at hC
      | cons k ks =>
        cases bits with
        | nil => cases k <;> simp [checkScan] at hC
        | cons v vs =>
          cases k with
          | true => simp [checkScan] at hC
          | false =>
            cases hfind : findSupport stop supports with
            | none => simp [checkScan, hfind] at hC
            | some seen =>
              have ⟨⟨hv, hh⟩, hc⟩ : (v = out ∧ sameSupport seen ones = true) ∧
                  checkScan rest ks vs supports ones = true := by
                simpa only [checkScan, hfind, Bool.and_eq_true, decide_eq_true_eq] using hC
              subst v
              have hstop := findSupport_sound σ supports hS stop seen hfind
              have he := hstop.2.trans (sameSupport_all seen ones hh (readBit ∘ σ))
              have hg := ((GadgetRows.conditional_boolean_holds σ h1 stop out hstop.1).mp hG).2
              exact ⟨fun h => hg (he.trans h), ih ks vs supports ones hS hT hc⟩

/-- The selected modulus minus one, most significant bit first and with no
    extra leading zero. -/
def limitBits : List Bool := (List.range 255).reverse.map (Statement.jubjubQ - 1).testBit

set_option maxRecDepth 8192 in
theorem limitBits_value : bitsBE limitBits = Statement.jubjubQ - 1 := by decide

def Block.checkRange (b : Block) : Bool :=
  checkScan b.gates limitBits b.bits.reverse [] []

theorem Block.bits_canonical (b : Block) (σ : Var → Fr) (h1 : σ (.primary 0) = 1)
    (topology : accepts b.gates b.bits [] = true) (range : b.checkRange = true)
    (hR : GadgetRows.Holds σ b.rows) : bitsNat (b.bits.map (readBit ∘ σ)) = (σ b.coord).val := by
  have hs : StrictScan true limitBits (b.bits.reverse.map (readBit ∘ σ)) :=
    checkScan_sound σ h1 _ _ _ [] [] (by simp [Supports.Sound])
      (fun r hr => hR _ (List.mem_append_left _ hr)) range
  have hPacked := (b.bits_and_coordinate σ h1 topology hR).2.symm
  have hrep : bitsBE (b.bits.reverse.map (readBit ∘ σ)) = bitsNat (b.bits.map (readBit ∘ σ)) := by
    simp [bitsBE, List.map_reverse]
  exact hrep.symm.trans (strict_value _ _ limitBits_value hs _ (hrep.symm ▸ hPacked))

theorem Block.bits_length (b : Block) (σ : Var → Fr) (h1 : σ (.primary 0) = 1)
    (range : b.checkRange = true) (hR : GadgetRows.Holds σ b.rows) : b.bits.length = 255 := by
  have hs : StrictScan true limitBits (b.bits.reverse.map (readBit ∘ σ)) :=
    checkScan_sound σ h1 _ _ _ [] [] (by simp [Supports.Sound])
      (fun r hr => hR _ (List.mem_append_left _ hr)) range
  have hl := ((strictScan_iff true limitBits _).mp hs).1.symm
  simpa [limitBits] using hl

def ReprSite.checkRange (site : ReprSite) : Bool :=
  match site.compile with
  | none => false
  | some (u, v) => u.checkRange && v.checkRange

theorem compile_coord {start : Nat} {coord : Var} {b : Block} (h : compile start coord = some b) :
    b.coord = coord := by
  unfold compile at h
  simp only [Bind.bind, Option.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · dsimp only at h
    split at h
    · exact congrArg Block.coord (Option.some.inj h).symm
    · simp only [reduceCtorEq] at h

theorem ReprSite.compile_coords {site : ReprSite} {u v : Block} (h : site.compile = some (u, v)) :
    u.coord = site.point.x ∧ v.coord = site.point.y := by
  unfold ReprSite.compile at h
  simp only [Bind.bind, Option.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · rename_i u' hu
    dsimp only at h
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i v' hv
      have ⟨hxu, hxv⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hxu ▸ compile_coord hu, hxv ▸ compile_coord hv⟩

theorem bitsNat_bit (bs : List Bool) (i : Nat) :
    (bitsNat bs).testBit i = bs[i]?.getD false := by
  induction bs generalizing i with
  | nil => simp [bitsNat]
  | cons b tail ih =>
    cases i with
    | zero =>
      cases b <;> simp [bitsNat, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mod]
    | succ i =>
      have h : (b.toNat + 2 * bitsNat tail) / 2 = bitsNat tail := by cases b <;> simp; omega
      simp only [bitsNat, Nat.testBit_succ, h, List.getElem?_cons_succ, ih]

theorem leBits_bitsNat (bs : List Bool) : NoteTree.leBits bs.length (bitsNat bs) = bs := by
  apply List.ext_get
  · simp [NoteTree.leBits]
  · intro i hi hj
    have hi' : i < (List.ofFn (fun j : Fin bs.length => (bitsNat bs).testBit j.val)).length :=
      List.length_ofFn.symm ▸ hj
    change (List.ofFn (fun j : Fin bs.length => (bitsNat bs).testBit j.val))[i]'hi' = bs[i]'hj
    simp only [List.getElem_ofFn, bitsNat_bit, List.getElem?_eq_getElem hj, Option.getD_some]

/-- Checked strict unpackings fix each coordinate's unique Fr representative.
    Their actual selected concatenation is the point encoding, bit for bit. -/
theorem ReprSite.reprBits_of_checked (site : ReprSite) (s : R1CS.System) (a : Assignment)
    (h : Satisfied s a) (ports : List Var) (hc : site.checkPorts s ports = true)
    (range : site.checkRange = true) :
    ports.map (readBit ∘ a.get) = NoteTree.leBits 256 (site.point.read a.get).representation.toNat := by
  obtain ⟨u, v, sign, hcompile, hsign, hp, htu, htv, hm⟩ :=
    checkCompiledPorts_data site.compile site.firstRow s ports hc
  have hrange : u.checkRange = true ∧ v.checkRange = true := by
    unfold ReprSite.checkRange at range
    rw [hcompile] at range
    simpa only [Bool.and_eq_true] using range
  have hh := (RowFragment.mk site.firstRow (u.rows ++ v.rows)).holds s a h hm
  have hu : GadgetRows.Holds a.get u.rows := fun r hr => hh r (List.mem_append_left _ hr)
  have hv : GadgetRows.Holds a.get v.rows := fun r hr => hh r (List.mem_append_right _ hr)
  have h1 := get_one h
  have hU := u.bits_canonical a.get h1 htu hrange.1 hu
  have hV := v.bits_canonical a.get h1 htv hrange.2 hv
  have hvlen := v.bits_length a.get h1 hrange.2 hv
  have hcoords := ReprSite.compile_coords hcompile
  have signVal : (readBit (a.get sign)).toNat = (a.get site.point.x).val % 2 := by
    rw [← hcoords.1, ← hU]
    cases e : u.bits with
    | nil => simp [e] at hsign
    | cons hd tl =>
      simp only [e, List.head?_cons, Option.some.injEq] at hsign
      subst hd
      simp only [List.map_cons, Function.comp_apply, bitsNat]
      cases readBit (a.get sign) <;> simp
  have hlen : (ports.map (readBit ∘ a.get)).length = 256 := by
    simp [hp, hvlen]
  have hvalue : bitsNat (ports.map (readBit ∘ a.get)) =
      (a.get site.point.y).val + 2^255 * ((a.get site.point.x).val % 2) := by
    simp only [hp, List.map_append, List.map_cons, List.map_nil, Function.comp_apply,
      bitsNat_append, hV, List.length_map, hvlen, bitsNat, mul_zero, add_zero, signVal, hcoords.2]
  have hxlt : (a.get site.point.x).val < Statement.jubjubQ := (a.get site.point.x).val_lt
  have hylt : (a.get site.point.y).val < Statement.jubjubQ := (a.get site.point.y).val_lt
  have hfit := bitsNat_lt (ports.map (readBit ∘ a.get))
  rw [hlen, hvalue] at hfit
  have hrep : (site.point.read a.get).representation.toNat =
      (a.get site.point.y).val + 2^255 * ((a.get site.point.x).val % 2) := by
    simp [GadgetRows.XY.read, Statement.Coordinates.point, Statement.baseOfNat,
      Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt]
    exact hfit
  have he := leBits_bitsNat (ports.map (readBit ∘ a.get))
  rw [hlen, hvalue, ← hrep] at he
  exact he.symm

end Zcash.Pools.Sapling.Circuit.System.Strict
