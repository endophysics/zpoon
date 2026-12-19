module

public import Std

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.Bonsai

abbrev Bytes := List UInt8
abbrev Full32 := { b : Bytes // b.length = 32 }
abbrev Full64 := { b : Bytes // b.length = 64 }

/-- Only the verifier's unkeyed, zero-salt personalization domains. -/
inductive ShortDomain where
  | tree | wot
  deriving DecidableEq, Repr

inductive LongDomain where
  | tree | message | digest
  deriving DecidableEq, Repr

/-- Each interpretation denotes full-output, unkeyed sequential BLAKE2 with
    zero salt and the personalization selected by its domain. -/
structure Hashes where
  blake2s : ShortDomain → Bytes → Full32
  blake2b : LongDomain → Bytes → Full64

def bytes (b : ByteArray) : Bytes := b.data.toList
def zeros (n : Nat) : Bytes := List.replicate n 0
def ascii (s : String) : Bytes := s.toUTF8.data.toList
def be (n width : Nat) : Bytes :=
  (List.range width).map (fun i => UInt8.ofNat (n / 256 ^ (width - 1 - i) % 256))
def slice (b : Bytes) (start count : Nat) : Bytes := (b.drop start).take count
def node (b : Bytes) (offset : Nat) : Bytes := slice b offset 20
def first20 (b : Bytes) : Bytes := b.take 20

def shortPersonalization : ShortDomain → Bytes
  | .tree => zeros 8
  | .wot => ascii "ZPQWOTv1"

def longPersonalization : LongDomain → Bytes
  | .tree => zeros 16
  | .message => ascii "ZPQMSGv1" ++ zeros 8
  | .digest => ascii "ZPQDGSv1" ++ zeros 8

/-- A position is split using the height of its current layer. -/
structure Position where
  layer : Nat
  tree : Nat
  leaf : Nat
  deriving DecidableEq, Repr

def position (layer height index : Nat) : Position :=
  ⟨layer, index / 2^height, index % 2^height⟩

/-- Kinds 0..4 are respectively WOTS chain, WOTS public key, hypertree,
    FORS node and FORS roots. Words are encoded big-endian. -/
def address (p : Position) (kind w1 w2 w3 : Nat) : Bytes :=
  be p.layer 1 ++ be p.tree 8 ++ be kind 1 ++ be w1 4 ++ be w2 4 ++ be w3 4

def f (h : Hashes) (seed a x : Bytes) : Bytes :=
  first20 (h.blake2s .tree (seed ++ zeros 44 ++ a ++ x)).val

def hashNode (h : Hashes) (seed a l r : Bytes) : Bytes :=
  first20 (h.blake2s .tree (seed ++ zeros 44 ++ a ++ l ++ r)).val

def compress (h : Hashes) (seed a : Bytes) (xs : List Bytes) : Bytes :=
  first20 (h.blake2b .tree (seed ++ zeros 108 ++ a ++ xs.flatten)).val

def messagePrefix (ctx message : Bytes) : Option Bytes :=
  if ctx.length ≤ 255 then some ([0, UInt8.ofNat ctx.length] ++ ctx ++ message) else none

def digest (h : Hashes) (randomizer pk prefixed : Bytes) : Bytes :=
  let inner := (h.blake2b .message (randomizer ++ pk ++ prefixed)).val
  (h.blake2b .digest (randomizer ++ pk.take 20 ++ inner)).val

/-- Bits are numbered most-significant first. -/
def bits (b : Bytes) (start count : Nat) : Nat :=
  (List.range count).foldl (fun acc i =>
    acc * 2 + ((b.getD ((start+i)/8) 0).toNat / 2^(7-(start+i)%8)) % 2) 0

def forsIndices (d : Bytes) : List Nat :=
  (List.range 18).map (fun i => bits d (10*i) 10)

def selectedPosition (d : Bytes) : Nat := bits d 180 32

def digitHash (h : Hashes) (seed : Bytes) (p : Position) (value counter : Bytes) : Bytes :=
  (h.blake2s .wot
    (seed ++ address p 0 p.leaf 0 0 ++ value ++ counter)).val

def digits (d : Bytes) : List Nat := (List.range 53).map (fun i => bits d (1+3*i) 3)

def digitsOK (d : Bytes) : Bool := bits d 0 1 == 0 && (digits d).sum == 232

def pathStep (h : Hashes) (seed : Bytes) (p : Position) (kind : Nat)
    (state : Nat × Bytes) (entry : Bytes × Nat) : Nat × Bytes :=
  let (idx, current) := state
  let (sibling, level) := entry
  let parent := idx / 2
  let a := address p kind (if kind == 3 then p.leaf else 0) (level+1) parent
  (parent, if idx % 2 == 0 then hashNode h seed a current sibling
           else hashNode h seed a sibling current)

/-- Each sibling is consumed bottom first and the address names the parent. -/
def climb (h : Hashes) (seed : Bytes) (p : Position) (kind : Nat)
    (index : Nat) (leaf : Bytes) (siblings : List Bytes) : Bytes :=
  ((siblings.zipIdx).foldl (pathStep h seed p kind) (index, leaf)).2

def forsRoot (h : Hashes) (seed sig : Bytes) (p : Position) (d : Bytes) (i : Nat) : Bytes :=
  let idx := i * 1024 + bits d (i*10) 10
  let off := 20 + i*220
  let leaf := f h seed (address p 3 p.leaf 0 idx) (node sig off)
  let siblings := (List.range 10).map (fun j => node sig (off+20+j*20))
  climb h seed p 3 idx leaf siblings

def forsPublic (h : Hashes) (seed sig d : Bytes) : Bytes :=
  let p := position 0 8 (selectedPosition d)
  compress h seed (address p 4 p.leaf 0 0)
    ((List.range 18).map (forsRoot h seed sig p d))

def chainStep (h : Hashes) (seed : Bytes) (p : Position) (i start : Nat)
    (v : Bytes) (j : Nat) : Bytes :=
  f h seed (address p 0 p.leaf i (start+j)) v

def chain (h : Hashes) (seed : Bytes) (p : Position) (i start : Nat) (x : Bytes) : Bytes :=
  (List.range (7-start)).foldl (chainStep h seed p i start) x

def layerOffset (layer : Nat) : Nat := 3980 + layer * 1224

def layerHeight (layer : Nat) : Nat := if layer == 2 then 16 else 8

/-- The layer accepts any qualifying counter, including a nonminimal one. -/
def layer (h : Hashes) (seed sig : Bytes) (layer index : Nat) (value : Bytes) : Option Bytes := do
  let height := layerHeight layer
  let p := position layer height index
  let off := layerOffset layer
  let dh := digitHash h seed p value (slice sig off 4)
  if !digitsOK dh then none else
    let ds := digits dh
    let ends := (List.range 53).map (fun i => chain h seed p i (ds.getD i 0) (node sig (off+4+i*20)))
    let leaf := compress h seed (address p 1 p.leaf 0 0) ends
    let siblings := (List.range height).map (fun i => node sig (off+1064+i*20))
    some (climb h seed p 2 p.leaf leaf siblings)

/-- Intermediate roots expose the reconstruction for audit and comparison. -/
def reconstruct (h : Hashes) (pk message ctx sig : Bytes) : Option (Bytes × Bytes × Bytes × Bytes) := do
  if pk.length != 40 || sig.length != 7812 then none else
    let prefixed ← messagePrefix ctx message
    let seed := pk.take 20
    let d := digest h (node sig 0) pk prefixed
    let index := selectedPosition d
    let r0 := forsPublic h seed sig d
    let r1 ← layer h seed sig 0 index r0
    let r2 ← layer h seed sig 1 (index / 256) r1
    let r3 ← layer h seed sig 2 (index / 65536) r2
    some (r0,r1,r2,r3)

/-- An intermediate account naming each executable reconstruction stage. -/
def ConstructionValid (h : Hashes) (key message ctx signature : ByteArray) : Prop :=
  ∃ prefixed r0 r1 r2 r3,
    (bytes key).length = 40 ∧ (bytes signature).length = 7812 ∧
    messagePrefix (bytes ctx) (bytes message) = some prefixed ∧
    let seed := (bytes key).take 20
    let d := digest h (node (bytes signature) 0) (bytes key) prefixed
    let index := selectedPosition d
    r0 = forsPublic h seed (bytes signature) d ∧
    layer h seed (bytes signature) 0 index r0 = some r1 ∧
    layer h seed (bytes signature) 1 (index / 256) r1 = some r2 ∧
    layer h seed (bytes signature) 2 (index / 65536) r2 = some r3 ∧
    r3 = node (bytes key) 20

def verify (h : Hashes) (key message ctx signature : ByteArray) : Bool :=
  match reconstruct h (bytes key) (bytes message) (bytes ctx) (bytes signature) with
  | none => false
  | some (_,_,_,root) => root == node (bytes key) 20

theorem verify_construction_iff (h : Hashes) (key message ctx signature : ByteArray) :
    verify h key message ctx signature = true ↔ ConstructionValid h key message ctx signature := by
  simp [verify, reconstruct, ConstructionValid, bind, Option.bind, Bool.or_eq_true]
  split <;> simp_all
  all_goals repeat' (first | split at * | simp_all)

theorem signature_partition : 20 + 18 * (11 * 20) + (4 + 53*20 + 8*20) +
    (4 + 53*20 + 8*20) + (4 + 53*20 + 16*20) = 7812 := by decide

theorem fors_index_count (d : Bytes) : (forsIndices d).length = 18 := by simp [forsIndices]

theorem digit_count (d : Bytes) : (digits d).length = 53 := by simp [digits]

/-- A trace relation independently specifies a finite sequence of transitions. -/
inductive Trace {α β : Type} (step : α → β → α) : List β → α → α → Prop
  | nil (s) : Trace step [] s s
  | cons {x xs s middle result} :
      middle = step s x → Trace step xs middle result → Trace step (x :: xs) s result

theorem trace_iff {α β : Type} (step : α → β → α) (xs : List β) (s result : α) :
    Trace step xs s result ↔ xs.foldl step s = result := by
  induction xs generalizing s with
  | nil => constructor <;> intro h
           · cases h; rfl
           · simp only [List.foldl_nil] at h
             cases h
             exact .nil _
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons eq rest =>
        subst_vars
        exact (ih _).mp rest
    · intro h
      apply Trace.cons rfl
      exact (ih _).mpr h

/-- Path and chain relations expose every intermediate state, in source order. -/
def PathRel (h : Hashes) (seed : Bytes) (p : Position) (kind : Nat)
    (index : Nat) (leaf : Bytes) (siblings : List Bytes) (final : Nat × Bytes) : Prop :=
  Trace (pathStep h seed p kind) siblings.zipIdx (index, leaf) final

def ChainRel (h : Hashes) (seed : Bytes) (p : Position) (i start : Nat)
    (value result : Bytes) : Prop :=
  Trace (chainStep h seed p i start) (List.range (7-start)) value result

theorem chain_iff (h : Hashes) (seed : Bytes) (p : Position) (i start : Nat)
    (value result : Bytes) :
    ChainRel h seed p i start value result ↔ chain h seed p i start value = result := by
  exact trace_iff _ _ _ _

theorem climb_iff (h : Hashes) (seed : Bytes) (p : Position) (kind index : Nat)
    (leaf : Bytes) (siblings : List Bytes) (result : Bytes) :
    (∃ finalIndex, PathRel h seed p kind index leaf siblings (finalIndex, result)) ↔
      climb h seed p kind index leaf siblings = result := by
  simp only [PathRel, trace_iff, climb]
  cases e : List.foldl (pathStep h seed p kind) (index, leaf) siblings.zipIdx with
  | mk finalIndex value =>
    simp

/-- A layer relation quantifies the 53 chain endpoints and a path trace;
    it does not call the executable layer function. -/
def LayerRel (h : Hashes) (seed sig : Bytes) (layer index : Nat) (value result : Bytes) : Prop :=
  let height := layerHeight layer
  let p := position layer height index
  let off := layerOffset layer
  let dh := digitHash h seed p value (slice sig off 4)
  digitsOK dh = true ∧
  ∃ ends : Nat → Bytes,
    (∀ i, i < 53 → ChainRel h seed p i ((digits dh).getD i 0)
      (node sig (off+4+i*20)) (ends i)) ∧
    ∃ finalIndex,
      PathRel h seed p 2 p.leaf
        (compress h seed (address p 1 p.leaf 0 0) ((List.range 53).map ends))
        ((List.range height).map (fun i => node sig (off+1064+i*20)))
        (finalIndex, result)

theorem layer_iff (h : Hashes) (seed sig : Bytes) (n index : Nat) (value result : Bytes) :
    LayerRel h seed sig n index value result ↔ layer h seed sig n index value = some result := by
  simp only [LayerRel, chain_iff, climb_iff]
  unfold layer
  dsimp only
  split
  · simp_all
  · rename_i hcond
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨_, ends, hend, hpath⟩
      have heq : (List.range 53).map ends =
          (List.range 53).map (fun i => chain h seed (position n (layerHeight n) index) i
            ((digits (digitHash h seed (position n (layerHeight n) index) value
              (slice sig (layerOffset n) 4))).getD i 0)
            (node sig (layerOffset n + 4 + i * 20))) := by
        apply List.map_congr_left
        intro i hi
        exact (hend i (List.mem_range.mp hi)).symm
      simpa only [heq] using hpath
    · intro hpath
      refine ⟨?_, _, ?_, hpath⟩
      · simpa using hcond
      · intro i hi
        rfl

/-- Each FORS tree uses a global leaf index and its own ordered path. -/
def ForsRel (h : Hashes) (seed sig d result : Bytes) : Prop :=
  let p := position 0 8 (selectedPosition d)
  ∃ roots : Nat → Bytes,
    (∀ i, i < 18 →
      let idx := i * 1024 + bits d (i*10) 10
      let off := 20 + i*220
      ∃ finalIndex, PathRel h seed p 3 idx
        (f h seed (address p 3 p.leaf 0 idx) (node sig off))
        ((List.range 10).map (fun j => node sig (off+20+j*20)))
        (finalIndex, roots i)) ∧
    compress h seed (address p 4 p.leaf 0 0) ((List.range 18).map roots) = result

theorem fors_iff (h : Hashes) (seed sig d result : Bytes) :
    ForsRel h seed sig d result ↔ forsPublic h seed sig d = result := by
  simp only [ForsRel, climb_iff]
  constructor
  · rintro ⟨roots, hroot, hresult⟩
    have heq : (List.range 18).map roots =
        (List.range 18).map (forsRoot h seed sig (position 0 8 (selectedPosition d)) d) := by
      apply List.map_congr_left
      intro i hi
      have hh := hroot i (List.mem_range.mp hi)
      have hr : forsRoot h seed sig (position 0 8 (selectedPosition d)) d i = roots i := by
        simpa [forsRoot] using hh
      exact hr.symm
    simpa [forsPublic, ← heq] using hresult
  · intro hresult
    refine ⟨forsRoot h seed sig (position 0 8 (selectedPosition d)) d, ?_, ?_⟩
    · intro i hi
      rfl
    · simpa [forsPublic] using hresult

/-- Full verification relation with explicit FORS and chain/path witnesses. -/
def Valid (h : Hashes) (key message ctx signature : ByteArray) : Prop :=
  ∃ prefixed r0 r1 r2 r3,
    (bytes key).length = 40 ∧ (bytes signature).length = 7812 ∧
    messagePrefix (bytes ctx) (bytes message) = some prefixed ∧
    let seed := (bytes key).take 20
    let d := digest h (node (bytes signature) 0) (bytes key) prefixed
    let index := selectedPosition d
    ForsRel h seed (bytes signature) d r0 ∧
    LayerRel h seed (bytes signature) 0 index r0 r1 ∧
    LayerRel h seed (bytes signature) 1 (index / 256) r1 r2 ∧
    LayerRel h seed (bytes signature) 2 (index / 65536) r2 r3 ∧
    r3 = node (bytes key) 20

theorem verify_iff (h : Hashes) (key message ctx signature : ByteArray) :
    verify h key message ctx signature = true ↔ Valid h key message ctx signature := by
  rw [verify_construction_iff]
  simp only [ConstructionValid, Valid, fors_iff, layer_iff]
  simp only [eq_comm]

theorem bits_three_bound (d : Bytes) (start : Nat) : bits d start 3 ≤ 7 := by
  simp [bits, List.range, List.range.loop, List.foldl]
  omega

theorem digits_bounded (d : Bytes) : ∀ x ∈ digits d, x ≤ 7 := by
  intro x hx
  simp only [digits, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact bits_three_bound d _

theorem slice_length (b : Bytes) (start count : Nat)
    (bound : start + count ≤ b.length) : (slice b start count).length = count := by
  simp [slice, List.length_take, List.length_drop]
  omega

theorem node_length (b : Bytes) (offset : Nat)
    (bound : offset + 20 ≤ b.length) : (node b offset).length = 20 :=
  slice_length b offset 20 bound

/-- Fixed readback, retaining the final remainder so no bytes can disappear. -/
def splitFields : List Nat → Bytes → List Bytes × Bytes
  | [], b => ([], b)
  | n :: ns, b =>
      let rest := splitFields ns (b.drop n)
      (b.take n :: rest.1, rest.2)

theorem splitFields_reconstruct (sizes : List Nat) (b : Bytes) :
    (splitFields sizes b).1.flatten ++ (splitFields sizes b).2 = b := by
  induction sizes generalizing b with
  | nil => simp [splitFields]
  | cons n ns ih =>
    simp only [splitFields, List.flatten_cons, List.append_assoc]
    rw [ih]
    exact List.take_append_drop n b

theorem splitFields_shape (sizes : List Nat) (b : Bytes) (bound : sizes.sum ≤ b.length) :
    (splitFields sizes b).1.map List.length = sizes ∧
    (splitFields sizes b).2.length = b.length - sizes.sum := by
  induction sizes generalizing b with
  | nil => simp [splitFields]
  | cons n ns ih =>
    simp only [List.sum_cons] at bound
    have htail : ns.sum ≤ (b.drop n).length := by simp only [List.length_drop]; omega
    have h := ih (b.drop n) htail
    simp only [splitFields, List.map_cons, List.length_take]
    constructor
    · have hmin : min n b.length = n := by omega
      simp only [hmin, h.1]
    · rw [h.2]
      simp only [List.length_drop, List.sum_cons]
      omega

def signatureFieldSizes : List Nat := [20, 3960, 1064, 160, 1064, 160, 1064, 320]

theorem signature_field_sizes_sum : signatureFieldSizes.sum = 7812 := by decide

theorem signature_fields_exact (sig : Bytes) (size : sig.length = 7812) :
    (splitFields signatureFieldSizes sig).1.map List.length = signatureFieldSizes ∧
    (splitFields signatureFieldSizes sig).2 = [] := by
  have h := splitFields_shape signatureFieldSizes sig (by simp [signature_field_sizes_sum, size])
  refine ⟨h.1, ?_⟩
  have rem : (splitFields signatureFieldSizes sig).2.length = 0 := by
    rw [h.2, size, signature_field_sizes_sum]
  simpa using rem

theorem prefix_length (ctx message prefixed : Bytes)
    (h : messagePrefix ctx message = some prefixed) :
    ctx.length ≤ 255 ∧ prefixed.length = 2 + ctx.length + message.length := by
  unfold messagePrefix at h
  split at h
  · rename_i bound
    simp only [Option.some.injEq] at h
    subst prefixed
    refine ⟨bound, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
  · contradiction

theorem fors_sibling_shape (sig : Bytes) (tree : Nat) :
    ((List.range 10).map (fun j => node sig (20 + tree*220+20+j*20))).length = 10 := by simp

theorem layer_chain_shape (sig : Bytes) (n : Nat) :
    ((List.range 53).map (fun i => node sig (layerOffset n+4+i*20))).length = 53 := by simp

theorem layer_path_shape (sig : Bytes) (n : Nat) :
    ((List.range (layerHeight n)).map
      (fun i => node sig (layerOffset n+1064+i*20))).length = layerHeight n := by simp

theorem signature_readback (sig : Bytes) :
    (splitFields signatureFieldSizes sig).1.flatten ++
      (splitFields signatureFieldSizes sig).2 = sig :=
  splitFields_reconstruct signatureFieldSizes sig

theorem fors_node_readback (sig : Bytes) (size : sig.length = 7812)
    (tree sibling : Nat) (ht : tree < 18) (hs : sibling < 11) :
    (node sig (20 + tree*220 + sibling*20)).length = 20 := by
  apply node_length
  omega

theorem layer_chain_readback (sig : Bytes) (size : sig.length = 7812)
    (n i : Nat) (hn : n < 3) (hi : i < 53) :
    (node sig (layerOffset n + 4 + i*20)).length = 20 := by
  apply node_length
  simp only [layerOffset]
  omega

theorem layer_counter_readback (sig : Bytes) (size : sig.length = 7812)
    (n : Nat) (hn : n < 3) :
    (slice sig (layerOffset n) 4).length = 4 := by
  apply slice_length
  simp only [layerOffset]
  omega

theorem layer_path_readback (sig : Bytes) (size : sig.length = 7812)
    (n i : Nat) (hn : n < 3) (hi : i < layerHeight n) :
    (node sig (layerOffset n + 1064 + i*20)).length = 20 := by
  apply node_length
  simp only [layerOffset, layerHeight] at *
  split at hi <;> omega

theorem signature_field_bounds (i : Nat) (hi : i < 18) :
    20 + i * 220 + 220 ≤ 3980 := by omega

theorem signature_layer_bounds :
    layerOffset 0 = 3980 ∧ layerOffset 1 = 5204 ∧ layerOffset 2 = 6428 ∧
    layerOffset 0 + 1064 + 8*20 = 5204 ∧
    layerOffset 1 + 1064 + 8*20 = 6428 ∧
    layerOffset 2 + 1064 + 16*20 = 7812 := by decide

theorem be_length (n width : Nat) : (be n width).length = width := by simp [be]

theorem address_length (p : Position) (kind w1 w2 w3 : Nat) :
    (address p kind w1 w2 w3).length = 22 := by simp [address, be_length]

theorem digest_length (h : Hashes) (r pk prefixed : Bytes) :
    (digest h r pk prefixed).length = 64 :=
  (h.blake2b .digest _).property

theorem digitHash_length (h : Hashes) (seed : Bytes) (p : Position) (v counter : Bytes) :
    (digitHash h seed p v counter).length = 32 :=
  (h.blake2s .wot _).property

theorem f_input_length (seed a x : Bytes)
    (hs : seed.length = 20) (ha : a.length = 22) (hx : x.length = 20) :
    (seed ++ zeros 44 ++ a ++ x).length = 106 := by
  simp [zeros, hs, ha, hx]

theorem h_input_length (seed a l r : Bytes)
    (hs : seed.length = 20) (ha : a.length = 22)
    (hl : l.length = 20) (hr : r.length = 20) :
    (seed ++ zeros 44 ++ a ++ l ++ r).length = 126 := by
  simp [zeros, hs, ha, hl, hr]

theorem t_input_length (seed a : Bytes) (xs : List Bytes)
    (hs : seed.length = 20) (ha : a.length = 22) :
    (seed ++ zeros 108 ++ a ++ xs.flatten).length = 150 + xs.flatten.length := by
  simp only [List.length_append, zeros, List.length_replicate, hs, ha]

theorem node_vector_length (xs : List Bytes) (each : ∀ x ∈ xs, x.length = 20) :
    xs.flatten.length = 20 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.length = 20 := each x (by simp)
    have ht : ∀ y ∈ xs, y.length = 20 := by
      intro y hy
      exact each y (by simp [hy])
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [hx, ih ht]
    omega

theorem t_input_nodes_length (seed a : Bytes) (xs : List Bytes)
    (hs : seed.length = 20) (ha : a.length = 22)
    (each : ∀ x ∈ xs, x.length = 20) :
    (seed ++ zeros 108 ++ a ++ xs.flatten).length = 150 + 20 * xs.length := by
  rw [t_input_length seed a xs hs ha, node_vector_length xs each]

theorem fors_compress_input_length (seed a : Bytes) (xs : List Bytes)
    (hs : seed.length = 20) (ha : a.length = 22)
    (each : ∀ x ∈ xs, x.length = 20) (count : xs.length = 18) :
    (seed ++ zeros 108 ++ a ++ xs.flatten).length = 510 := by
  rw [t_input_nodes_length seed a xs hs ha each, count]

theorem wots_compress_input_length (seed a : Bytes) (xs : List Bytes)
    (hs : seed.length = 20) (ha : a.length = 22)
    (each : ∀ x ∈ xs, x.length = 20) (count : xs.length = 53) :
    (seed ++ zeros 108 ++ a ++ xs.flatten).length = 1210 := by
  rw [t_input_nodes_length seed a xs hs ha each, count]

theorem wot_input_length (seed value counter : Bytes) (p : Position)
    (hs : seed.length = 20) (hv : value.length = 20) (hc : counter.length = 4) :
    (seed ++ address p 0 p.leaf 0 0 ++ value ++ counter).length = 66 := by
  simp [address_length, hs, hv, hc]

theorem f_length (h : Hashes) (seed a x : Bytes) : (f h seed a x).length = 20 := by
  simp [f, first20, List.length_take, (h.blake2s _ _).property]

theorem hashNode_length (h : Hashes) (seed a l r : Bytes) :
    (hashNode h seed a l r).length = 20 := by
  simp [hashNode, first20, List.length_take, (h.blake2s _ _).property]

theorem compress_length (h : Hashes) (seed a : Bytes) (xs : List Bytes) :
    (compress h seed a xs).length = 20 := by
  simp [compress, first20, List.length_take, (h.blake2b _ _).property]

theorem chain_length (h : Hashes) (seed : Bytes) (p : Position) (i start : Nat)
    (x : Bytes) (hx : x.length = 20) : (chain h seed p i start x).length = 20 := by
  unfold chain
  generalize he : List.range (7-start) = steps
  clear he
  induction steps generalizing x with
  | nil => simpa
  | cons j steps ih =>
    simp only [List.foldl_cons]
    apply ih
    exact f_length h seed _ _

theorem climb_length (h : Hashes) (seed : Bytes) (p : Position) (kind index : Nat)
    (leaf : Bytes) (siblings : List Bytes) (hl : leaf.length = 20) :
    (climb h seed p kind index leaf siblings).length = 20 := by
  unfold climb
  generalize he : siblings.zipIdx = steps
  clear he
  have invariant : ∀ (steps : List (Bytes × Nat)) (state : Nat × Bytes),
      state.2.length = 20 → ((steps.foldl (pathStep h seed p kind) state).2).length = 20 := by
    intro steps
    induction steps with
    | nil => intro state hs; simpa using hs
    | cons entry rest ih =>
      intro state hs
      simp only [List.foldl_cons]
      apply ih
      cases state with
      | mk idx current =>
        cases entry with
        | mk sibling level =>
          simp only [pathStep]
          split <;> exact hashNode_length h seed _ _ _
  exact invariant steps (index, leaf) hl

theorem forsRoot_length (h : Hashes) (seed sig : Bytes) (p : Position) (d : Bytes) (i : Nat) :
    (forsRoot h seed sig p d i).length = 20 := by
  unfold forsRoot
  apply climb_length
  exact f_length h seed _ _

theorem forsPublic_length (h : Hashes) (seed sig d : Bytes) :
    (forsPublic h seed sig d).length = 20 :=
  compress_length h seed _ _

theorem layer_result_length (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value result : Bytes) (accepted : layer h seed sig n index value = some result) :
    result.length = 20 := by
  unfold layer at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · simp only [Option.some.injEq] at accepted
    rw [← accepted]
    apply climb_length
    exact compress_length h seed _ _

/-- Every qualifying vector has exactly 139 chain advances, regardless of counter. -/
theorem chain_advance_sum (ds : List Nat) (bounded : ∀ x ∈ ds, x ≤ 7)
    (count : ds.length = 53) (total : ds.sum = 232) :
    (ds.map (fun d => 7-d)).sum = 139 := by
  have invariant : ∀ xs : List Nat, (∀ x ∈ xs, x ≤ 7) →
      (xs.map (fun d => 7-d)).sum + xs.sum = 7 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hb
      have hx : x ≤ 7 := hb x (by simp)
      have ht : ∀ y ∈ xs, y ≤ 7 := by
        intro y hy
        exact hb y (by simp [hy])
      have := ih ht
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := invariant ds bounded
  omega

theorem qualifying_chain_cost (d : Bytes) (ok : digitsOK d = true) :
    ((digits d).map (fun n => 7-n)).sum = 139 := by
  simp only [digitsOK, Bool.and_eq_true, beq_iff_eq] at ok
  exact chain_advance_sum (digits d) (digits_bounded d) (digit_count d) ok.2

end Zcash.Experimental.NU8.Authorization.PQ.Bonsai
