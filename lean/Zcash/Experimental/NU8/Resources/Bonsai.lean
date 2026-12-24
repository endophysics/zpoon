module

public import Zcash.Experimental.NU8.Authorization.PQ.Bonsai

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Bonsai

open Zcash.Experimental.NU8.Authorization.PQ.Bonsai

/-- Hash input bytes exclude padding and parameter blocks. Compression blocks are
    the message blocks processed by sequential, unkeyed BLAKE2, including its
    final block. These counters do not measure list copying or machine time. -/
structure Cost where
  shortCalls : Nat
  shortBytes : Nat
  shortBlocks : Nat
  longCalls : Nat
  longBytes : Nat
  longBlocks : Nat
  deriving Repr, DecidableEq

def Cost.add (a b : Cost) : Cost :=
  ⟨a.shortCalls + b.shortCalls, a.shortBytes + b.shortBytes,
   a.shortBlocks + b.shortBlocks, a.longCalls + b.longCalls,
   a.longBytes + b.longBytes, a.longBlocks + b.longBlocks⟩

def zeroCost : Cost := ⟨0, 0, 0, 0, 0, 0⟩

/-- Digest plus the 18 FORS leaves and their ten-node paths, and the FORS
    public-key compression. The prefix has two framing bytes. -/
def initialCost (messageBytes contextBytes : Nat) : Cost :=
  ⟨198, 24588, 396, 3, 676 + messageBytes + contextBytes,
    5 + (62 + messageBytes + contextBytes + 127) / 128⟩

/-- One supplied-counter hash is always reached. A successful layer additionally
    executes its actual chains, compression, and authentication path. The exact
    139 chain advances are established by `qualifying_chain_cost`. -/
def layerCost (height : Nat) (accepted : Bool) : Cost :=
  if accepted then
    ⟨140 + height, 66 + 139 * 106 + height * 126,
      2 * (140 + height), 1, 1210, 10⟩
  else ⟨1, 66, 2, 0, 0, 0⟩

/-- The worst executed prefix, including a failed final root comparison. -/
def verifyCostBound (messageBytes contextBytes : Nat) : Cost :=
  ⟨650, 73020, 1300, 6, 4306 + messageBytes + contextBytes,
    35 + (62 + messageBytes + contextBytes + 127) / 128⟩

def Cost.Fits (a b : Cost) : Prop :=
  a.shortCalls ≤ b.shortCalls ∧ a.shortBytes ≤ b.shortBytes ∧
  a.shortBlocks ≤ b.shortBlocks ∧ a.longCalls ≤ b.longCalls ∧
  a.longBytes ≤ b.longBytes ∧ a.longBlocks ≤ b.longBlocks

/-- Each execution of `chain` folds exactly this many actual `chainStep`s. -/
theorem chain_step_count (start : Nat) :
    (List.range (7 - start)).length = 7 - start := by
  simp

/-- Fixed FORS and layer path lengths come from the production ranges. -/
theorem production_path_counts (sig : Bytes) (n : Nat) :
    ((List.range 10).map (fun j => node sig (20 + 20 + j * 20))).length = 10 ∧
    ((List.range 53).map (fun i => node sig (layerOffset n + 4 + i * 20))).length = 53 ∧
    ((List.range (layerHeight n)).map
      (fun i => node sig (layerOffset n + 1064 + i * 20))).length = layerHeight n := by
  simp

/-- The chain charge is a property of the supplied counter actually tested by
    the layer, rather than a bound on a signer searching for a counter. -/
theorem acceptedLayer_chainAdvances (h : Hashes) (seed sig : Bytes)
    (n index : Nat) (value result : Bytes)
    (accepted : layer h seed sig n index value = some result) :
    let p := position n (layerHeight n) index
    let dh := digitHash h seed p value (slice sig (layerOffset n) 4)
    ((digits dh).map (fun d => 7 - d)).sum = 139 := by
  apply qualifying_chain_cost
  unfold layer at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · rename_i good
    simpa using good

/-- Every counter is read from the exact four-byte field of the supplied
    signature, including when it causes the layer to fail. -/
theorem suppliedCounter_length (sig : Bytes) (size : sig.length = 7812)
    (n : Nat) (hn : n < 3) : (slice sig (layerOffset n) 4).length = 4 :=
  layer_counter_readback sig size n hn

/-- The two actual digest inputs have the advertised lengths on the wire. -/
theorem digestInputLengths (sig pk ctx message prefixed : Bytes)
    (sigSize : sig.length = 7812) (pkSize : pk.length = 40)
    (pref : messagePrefix ctx message = some prefixed) :
    (node sig 0 ++ pk ++ prefixed).length = 62 + ctx.length + message.length ∧
    (node sig 0 ++ pk.take 20 ++ List.replicate 64 (0 : UInt8)).length = 104 := by
  have hn : (node sig 0).length = 20 := by
    apply node_length
    omega
  have hp := (prefix_length ctx message prefixed pref).2
  simp only [List.length_append, List.length_take, List.length_replicate, hn, pkSize, hp]
  omega

/-- The first compression in the digest uses a complete 64-byte intermediate. -/
theorem digestSecondInputLength (h : Hashes) (randomizer pk prefixed : Bytes)
    (hr : randomizer.length = 20) (hp : pk.length = 40) :
    (randomizer ++ pk.take 20 ++
      (h.blake2b .message (randomizer ++ pk ++ prefixed)).val).length = 104 := by
  simp [hr, hp, (h.blake2b _ _).property]

/-- Stage-level accounting invokes the production digest, FORS reconstruction,
    and layer functions themselves. Branching on each actual layer result means
    a failed counter is charged but its chains and all later layers are not.
    The internal hash totals are derived from the fixed stage structure, not
    collected by a hash-callback instrumentation. No counter search or signature
    generation is performed. -/
def meteredVerify (h : Hashes) (key message ctx signature : ByteArray) : Bool × Cost :=
  let pk := bytes key
  let sig := bytes signature
  if pk.length != 40 || sig.length != 7812 then (false, zeroCost) else
  match messagePrefix (bytes ctx) (bytes message) with
  | none => (false, zeroCost)
  | some prefixed =>
    let seed := pk.take 20
    let d := digest h (node sig 0) pk prefixed
    let index := selectedPosition d
    let r0 := forsPublic h seed sig d
    let c := initialCost (bytes message).length (bytes ctx).length
    match layer h seed sig 0 index r0 with
    | none => (false, c.add (layerCost 8 false))
    | some r1 =>
      let c := c.add (layerCost 8 true)
      match layer h seed sig 1 (index / 256) r1 with
      | none => (false, c.add (layerCost 8 false))
      | some r2 =>
        let c := c.add (layerCost 8 true)
        match layer h seed sig 2 (index / 65536) r2 with
        | none => (false, c.add (layerCost 16 false))
        | some r3 => (r3 == node pk 20, c.add (layerCost 16 true))

/-- Metering does not alter the verifier's verdict, even for malformed inputs. -/
theorem meteredVerify_erasure (h : Hashes) (key message ctx signature : ByteArray) :
    (meteredVerify h key message ctx signature).1 = verify h key message ctx signature := by
  simp only [meteredVerify, verify, reconstruct]
  split <;> simp_all [Option.bind]
  all_goals repeat' (first | split at * | simp_all)

/-- The executable counters of every rejection or success fit the same bound,
    independently of a successful decode, counter, or root comparison. -/
theorem meteredVerify_fits (h : Hashes) (key message ctx signature : ByteArray) :
    Cost.Fits (meteredVerify h key message ctx signature).2
      (verifyCostBound (bytes message).length (bytes ctx).length) := by
  simp only [meteredVerify]
  split <;> simp_all [Cost.Fits, zeroCost, verifyCostBound]
  all_goals repeat' (first | split at * | simp_all [Cost.add, initialCost, layerCost])
  all_goals omega

/-- Instrumented evaluation of a fold whose step makes one short-hash call.
    The input width is sampled from the actual state before each step. -/
structure ShortRun (α : Type) where
  result : α
  calls : Nat
  bytes : Nat
  blocks : Nat

def countedFold {α β : Type} (step : α → β → α) (width : α → β → Nat) :
    List β → α → ShortRun α
  | [], s => ⟨s, 0, 0, 0⟩
  | x :: xs, s =>
    let n := width s x
    let r := countedFold step width xs (step s x)
    ⟨r.result, r.calls + 1, r.bytes + n, r.blocks + max 1 ((n + 63) / 64)⟩

theorem countedFold_result {α β : Type} (step : α → β → α)
    (width : α → β → Nat) (xs : List β) (s : α) :
    (countedFold step width xs s).result = xs.foldl step s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simpa [countedFold] using ih (step s x)

theorem countedFold_calls {α β : Type} (step : α → β → α)
    (width : α → β → Nat) (xs : List β) (s : α) :
    (countedFold step width xs s).calls = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [countedFold, ih, Nat.add_comm]

/-- Uniform-width folds count every actual iteration's bytes and blocks. -/
theorem countedFold_uniform {α β : Type} (step : α → β → α)
    (width : α → β → Nat) (P : α → Prop) (n : Nat)
    (preserve : ∀ s x, P s → P (step s x))
    (measured : ∀ s x, P s → width s x = n)
    (xs : List β) (s : α) (initial : P s) :
    (countedFold step width xs s).bytes = xs.length * n ∧
    (countedFold step width xs s).blocks = xs.length * max 1 ((n + 63) / 64) := by
  induction xs generalizing s with
  | nil => simp [countedFold]
  | cons x xs ih =>
    have h := ih (step s x) (preserve s x initial)
    simp only [countedFold, List.length_cons]
    rw [h.1, h.2, measured s x initial]
    simp [Nat.succ_mul, Nat.add_comm]

theorem countedFold_uniform_members {α β : Type} (step : α → β → α)
    (width : α → β → Nat) (P : α → Prop) (Q : β → Prop) (n : Nat)
    (preserve : ∀ s x, P s → Q x → P (step s x))
    (measured : ∀ s x, P s → Q x → width s x = n)
    (xs : List β) (s : α) (initial : P s) (entries : ∀ x ∈ xs, Q x) :
    (countedFold step width xs s).bytes = xs.length * n ∧
    (countedFold step width xs s).blocks = xs.length * max 1 ((n + 63) / 64) := by
  induction xs generalizing s with
  | nil => simp [countedFold]
  | cons x xs ih =>
    have qx : Q x := entries x (by simp)
    have qt : ∀ y ∈ xs, Q y := by
      intro y hy
      exact entries y (by simp [hy])
    have h := ih (step s x) (preserve s x initial qx) qt
    simp only [countedFold, List.length_cons]
    rw [h.1, h.2, measured s x initial qx]
    simp [Nat.succ_mul, Nat.add_comm]

/-- Chain widths are the actual BLAKE2s message lengths, before padding.
    The step itself is the owner's production `chainStep`. -/
def chainWidth (seed : Bytes) (p : Position) (i start : Nat)
    (value : Bytes) (j : Nat) : Nat :=
  (seed ++ zeros 44 ++ address p 0 p.leaf i (start + j) ++ value).length

def countedChain (h : Hashes) (seed : Bytes) (p : Position) (i start : Nat)
    (value : Bytes) : ShortRun Bytes :=
  countedFold (chainStep h seed p i start) (chainWidth seed p i start)
    (List.range (7 - start)) value

theorem countedChain_erasure (h : Hashes) (seed : Bytes) (p : Position)
    (i start : Nat) (value : Bytes) :
    (countedChain h seed p i start value).result = chain h seed p i start value := by
  exact countedFold_result _ _ _ _

theorem countedChain_calls (h : Hashes) (seed : Bytes) (p : Position)
    (i start : Nat) (value : Bytes) :
    (countedChain h seed p i start value).calls = 7 - start := by
  simp [countedChain, countedFold_calls]

/-- For fixed-width seed and input, the measured chain really consumes 106
    message bytes and two compression blocks on each executed step. -/
theorem countedChain_cost (h : Hashes) (seed : Bytes) (p : Position)
    (i start : Nat) (value : Bytes) (hs : seed.length = 20) (hv : value.length = 20) :
    (countedChain h seed p i start value).bytes = (7 - start) * 106 ∧
    (countedChain h seed p i start value).blocks = (7 - start) * 2 := by
  have preserve : ∀ v j, v.length = 20 → (chainStep h seed p i start v j).length = 20 := by
    intro v j _
    exact f_length h seed _ _
  have measured : ∀ v j, v.length = 20 → chainWidth seed p i start v j = 106 := by
    intro v j hv'
    exact f_input_length seed _ v hs (address_length p 0 p.leaf i (start + j)) hv'
  have cost := countedFold_uniform (chainStep h seed p i start) (chainWidth seed p i start)
    (fun v => v.length = 20) 106 preserve measured (List.range (7 - start)) value hv
  simpa [countedChain] using cost

/-- A path's input includes both the current node and the actual sibling.
    Their order may change, but their total length does not. -/
def pathWidth (seed : Bytes) (state : Nat × Bytes) (entry : Bytes × Nat) : Nat :=
  seed.length + 44 + 22 + state.2.length + entry.1.length

def countedClimb (h : Hashes) (seed : Bytes) (p : Position) (kind index : Nat)
    (leaf : Bytes) (siblings : List Bytes) : ShortRun (Nat × Bytes) :=
  countedFold (pathStep h seed p kind) (pathWidth seed) siblings.zipIdx (index, leaf)

theorem countedClimb_erasure (h : Hashes) (seed : Bytes) (p : Position)
    (kind index : Nat) (leaf : Bytes) (siblings : List Bytes) :
    (countedClimb h seed p kind index leaf siblings).result.2 =
      climb h seed p kind index leaf siblings := by
  change (countedFold (pathStep h seed p kind) (pathWidth seed) siblings.zipIdx
    (index, leaf)).result.2 = _
  rw [countedFold_result]
  rfl

theorem countedClimb_calls (h : Hashes) (seed : Bytes) (p : Position)
    (kind index : Nat) (leaf : Bytes) (siblings : List Bytes) :
    (countedClimb h seed p kind index leaf siblings).calls = siblings.length := by
  simp [countedClimb, countedFold_calls]

/-- The measured authentication path processes 126 message bytes and two
    blocks per sibling when all wire nodes have their prescribed width. -/
theorem countedClimb_cost (h : Hashes) (seed : Bytes) (p : Position)
    (kind index : Nat) (leaf : Bytes) (siblings : List Bytes)
    (hs : seed.length = 20) (hl : leaf.length = 20)
    (each : ∀ x ∈ siblings, x.length = 20) :
    (countedClimb h seed p kind index leaf siblings).bytes = siblings.length * 126 ∧
    (countedClimb h seed p kind index leaf siblings).blocks = siblings.length * 2 := by
  have preserve : ∀ state entry, state.2.length = 20 → entry.1.length = 20 →
      (pathStep h seed p kind state entry).2.length = 20 := by
    intro state entry _ _
    simp only [pathStep]
    split <;> exact hashNode_length h seed _ _ _
  have measured : ∀ state entry, state.2.length = 20 → entry.1.length = 20 →
      pathWidth seed state entry = 126 := by
    intro state entry hc he
    simp [pathWidth, hs, hc, he]
  have entries : ∀ entry ∈ siblings.zipIdx, entry.1.length = 20 := by
    intro entry he
    rcases entry with ⟨sibling, i⟩
    have hm := List.mem_zipIdx he
    have hi : i < siblings.length := by simpa using hm.2.1
    have eq : sibling = siblings[i] := by simpa using hm.2.2
    rw [eq]
    exact each _ (List.getElem_mem hi)
  have cost := countedFold_uniform_members (pathStep h seed p kind) (pathWidth seed)
    (fun s => s.2.length = 20) (fun e => e.1.length = 20) 126
    preserve measured siblings.zipIdx (index, leaf) hl entries
  simpa [countedClimb] using cost

/-- Width sampled by the path interpreter equals the exact hashNode input,
    for either ordering chosen by the production path step. -/
theorem pathWidth_exact (seed : Bytes) (p : Position) (kind : Nat)
    (state : Nat × Bytes) (entry : Bytes × Nat) :
    pathWidth seed state entry =
      (seed ++ zeros 44 ++
        address p kind (if kind == 3 then p.leaf else 0) (entry.2 + 1) (state.1 / 2) ++
        (if state.1 % 2 == 0 then state.2 else entry.1) ++
        (if state.1 % 2 == 0 then entry.1 else state.2)).length := by
  simp only [pathWidth, List.length_append, zeros, List.length_replicate, address_length]
  split <;> simp_all <;> omega

/-- Width sampled by the chain interpreter is exactly the message used by
    its owner's `f` call. -/
theorem chainWidth_exact (seed : Bytes) (p : Position) (i start : Nat)
    (value : Bytes) (j : Nat) :
    chainWidth seed p i start value j =
      (seed ++ zeros 44 ++ address p 0 p.leaf i (start + j) ++ value).length := rfl

/-- A FORS tree records its leaf-hash message and the measured path. -/
structure ForsRootRun where
  leafBytes : Nat
  path : ShortRun (Nat × Bytes)

def countedForsRoot (h : Hashes) (seed sig : Bytes) (p : Position)
    (d : Bytes) (i : Nat) : ForsRootRun :=
  let idx := i * 1024 + bits d (i * 10) 10
  let off := 20 + i * 220
  let a := address p 3 p.leaf 0 idx
  let input := node sig off
  let leaf := f h seed a input
  let siblings := (List.range 10).map (fun j => node sig (off + 20 + j * 20))
  ⟨(seed ++ zeros 44 ++ a ++ input).length, countedClimb h seed p 3 idx leaf siblings⟩

theorem countedForsRoot_erasure (h : Hashes) (seed sig : Bytes) (p : Position)
    (d : Bytes) (i : Nat) :
    (countedForsRoot h seed sig p d i).path.result.2 = forsRoot h seed sig p d i := by
  exact countedClimb_erasure h seed p 3 _ _ _

structure ForsRun where
  result : Bytes
  trees : List ForsRootRun
  compressionBytes : Nat

def countedForsPublic (h : Hashes) (seed sig d : Bytes) : ForsRun :=
  let p := position 0 8 (selectedPosition d)
  let trees := (List.range 18).map (countedForsRoot h seed sig p d)
  let roots := trees.map (fun tree => tree.path.result.2)
  let a := address p 4 p.leaf 0 0
  ⟨compress h seed a roots, trees, (seed ++ zeros 108 ++ a ++ roots.flatten).length⟩

theorem countedForsPublic_erasure (h : Hashes) (seed sig d : Bytes) :
    (countedForsPublic h seed sig d).result = forsPublic h seed sig d := by
  simp only [countedForsPublic, forsPublic, List.map_map]
  congr 1

/-- Each observed FORS leaf hashes exactly 106 bytes on fixed-size wire data. -/
theorem countedForsRoot_leafBytes (h : Hashes) (seed sig : Bytes) (p : Position)
    (d : Bytes) (i : Nat) (hs : seed.length = 20) (size : sig.length = 7812)
    (hi : i < 18) : (countedForsRoot h seed sig p d i).leafBytes = 106 := by
  apply f_input_length
  · exact hs
  · exact address_length _ _ _ _ _
  · simpa using fors_node_readback sig size i 0 hi (by omega)

/-- The measured FORS authentication path has ten actual node calls. -/
theorem countedForsRoot_pathCalls (h : Hashes) (seed sig : Bytes) (p : Position)
    (d : Bytes) (i : Nat) :
    (countedForsRoot h seed sig p d i).path.calls = 10 := by
  simp [countedForsRoot, countedClimb_calls]

theorem countedForsRoot_pathCost (h : Hashes) (seed sig : Bytes) (p : Position)
    (d : Bytes) (i : Nat) (hs : seed.length = 20) (size : sig.length = 7812)
    (hi : i < 18) :
    (countedForsRoot h seed sig p d i).path.bytes = 1260 ∧
    (countedForsRoot h seed sig p d i).path.blocks = 20 := by
  let idx := i * 1024 + bits d (i * 10) 10
  let off := 20 + i * 220
  let leaf := f h seed (address p 3 p.leaf 0 idx) (node sig off)
  let siblings := (List.range 10).map (fun j => node sig (off + 20 + j * 20))
  have each : ∀ x ∈ siblings, x.length = 20 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have readback := fors_node_readback sig size i (j + 1) hi (by
      have := List.mem_range.mp hj
      omega)
    have he : off + 20 + j * 20 = 20 + i * 220 + (j + 1) * 20 := by
      dsimp [off]
      omega
    rw [he]
    exact readback
  have cost := countedClimb_cost h seed p 3 idx leaf siblings hs (f_length h seed _ _) each
  simpa [countedForsRoot, idx, off, leaf, siblings] using cost

theorem countedForsPublic_compressionBytes (h : Hashes) (seed sig d : Bytes)
    (hs : seed.length = 20) :
    (countedForsPublic h seed sig d).compressionBytes = 510 := by
  simp only [countedForsPublic]
  apply fors_compress_input_length
  · exact hs
  · exact address_length _ _ _ _ _
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨run, ⟨i, _, rfl⟩, rfl⟩ := hx
    rw [countedForsRoot_erasure]
    exact forsRoot_length h seed sig _ d i
  · simp

/-- Observations from a single evaluated layer. Chain and path runs are retained
    separately so consumers can sum them without charging an opaque layer again. -/
structure LayerRun where
  result : Option Bytes
  digitBytes : Nat
  chains : List (ShortRun Bytes)
  compressionBytes : Nat
  path : Option (ShortRun (Nat × Bytes))

/-- The actual supplied counter is evaluated once. A failed digit test does not
    evaluate chains, the WOTS compression, or the authentication path. -/
def countedLayer (h : Hashes) (seed sig : Bytes) (n index : Nat) (value : Bytes) : LayerRun :=
  let height := layerHeight n
  let p := position n height index
  let off := layerOffset n
  let counter := slice sig off 4
  let digitBytes := (seed ++ address p 0 p.leaf 0 0 ++ value ++ counter).length
  let dh := digitHash h seed p value counter
  if !digitsOK dh then ⟨none, digitBytes, [], 0, none⟩ else
    let ds := digits dh
    let chains := (List.range 53).map (fun i =>
      countedChain h seed p i (ds.getD i 0) (node sig (off + 4 + i * 20)))
    let ends := chains.map ShortRun.result
    let a := address p 1 p.leaf 0 0
    let leaf := compress h seed a ends
    let siblings := (List.range height).map (fun i => node sig (off + 1064 + i * 20))
    let path := countedClimb h seed p 2 p.leaf leaf siblings
    ⟨some path.result.2, digitBytes, chains,
      (seed ++ zeros 108 ++ a ++ ends.flatten).length, some path⟩

theorem countedLayer_erasure (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) :
    (countedLayer h seed sig n index value).result = layer h seed sig n index value := by
  simp only [countedLayer, layer]
  split
  · rfl
  · simp only [List.map_map, countedClimb_erasure]
    congr 3
    apply List.map_congr_left
    intro i _
    exact countedChain_erasure _ _ _ _ _ _

/-- The counter is charged even on a failed layer; no later stage is visited. -/
theorem countedLayer_reject (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes)
    (bad : digitsOK (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4)) = false) :
    (countedLayer h seed sig n index value).result = none ∧
    (countedLayer h seed sig n index value).chains = [] ∧
    (countedLayer h seed sig n index value).compressionBytes = 0 ∧
    (countedLayer h seed sig n index value).path = none := by
  simp [countedLayer, bad]

/-- Fixed key, value and supplied-counter widths imply the exact digit-hash
    message width, regardless of whether that counter qualifies. -/
theorem countedLayer_digitBytes (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) (hs : seed.length = 20) (hv : value.length = 20)
    (size : sig.length = 7812) (hn : n < 3) :
    (countedLayer h seed sig n index value).digitBytes = 66 := by
  have hc := layer_counter_readback sig size n hn
  have hw := wot_input_length seed value (slice sig (layerOffset n) 4)
    (position n (layerHeight n) index) hs hv hc
  simp only [countedLayer]
  split <;> exact hw

/-- A reached successful layer compresses exactly the 53 measured chain ends. -/
theorem countedLayer_compressionBytes (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) (hs : seed.length = 20) (size : sig.length = 7812) (hn : n < 3)
    (good : digitsOK (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4)) = true) :
    (countedLayer h seed sig n index value).compressionBytes = 1210 := by
  simp only [countedLayer, good, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply wots_compress_input_length
  · exact hs
  · exact address_length _ _ _ _ _
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨run, ⟨i, hi, rfl⟩, rfl⟩ := hx
    rw [countedChain_erasure]
    apply chain_length
    exact layer_chain_readback sig size n i hn (List.mem_range.mp hi)
  · simp

/-- Each reached successful layer has the measured path prescribed by its
    height; all sibling widths are justified by the signature partition. -/
theorem countedLayer_pathCost (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) (hs : seed.length = 20) (size : sig.length = 7812) (hn : n < 3)
    (good : digitsOK (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4)) = true) :
    ∃ path, (countedLayer h seed sig n index value).path = some path ∧
      path.calls = layerHeight n ∧ path.bytes = layerHeight n * 126 ∧
      path.blocks = layerHeight n * 2 := by
  let p := position n (layerHeight n) index
  let ds := digits (digitHash h seed p value (slice sig (layerOffset n) 4))
  let ends := ((List.range 53).map (fun i =>
    countedChain h seed p i (ds.getD i 0) (node sig (layerOffset n + 4 + i * 20)))).map
      ShortRun.result
  let leaf := compress h seed (address p 1 p.leaf 0 0) ends
  let siblings := (List.range (layerHeight n)).map
    (fun i => node sig (layerOffset n + 1064 + i * 20))
  have each : ∀ x ∈ siblings, x.length = 20 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact layer_path_readback sig size n i hn (List.mem_range.mp hi)
  have cost := countedClimb_cost h seed p 2 p.leaf leaf siblings hs
    (compress_length h seed _ _) each
  refine ⟨countedClimb h seed p 2 p.leaf leaf siblings, ?_, ?_, ?_, ?_⟩
  · simp [countedLayer, good, p, ds, ends, leaf, siblings]
  · simpa [siblings] using countedClimb_calls h seed p 2 p.leaf leaf siblings
  · simpa [siblings] using cost.1
  · simpa [siblings] using cost.2

theorem digits_reindexed (d : Bytes) :
    (List.range 53).map (fun i => (digits d).getD i 0) = digits d := by
  apply List.ext_getElem
  · simp [digit_count]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- On an actual qualifying supplied counter the instrumented chains perform
    exactly 139 short-hash calls in total. -/
theorem countedLayer_chainCalls (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes)
    (good : digitsOK (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4)) = true) :
    ((countedLayer h seed sig n index value).chains.map ShortRun.calls).sum = 139 := by
  simp only [countedLayer, good, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_map]
  change ((List.range 53).map (fun i =>
    (countedChain h seed (position n (layerHeight n) index) i
      ((digits (digitHash h seed (position n (layerHeight n) index) value
        (slice sig (layerOffset n) 4))).getD i 0)
      (node sig (layerOffset n + 4 + i * 20))).calls)).sum = 139
  simp only [countedChain_calls]
  have eq := congrArg (fun ds : List Nat => (ds.map (fun x => 7 - x)).sum)
    (digits_reindexed (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4)))
  simp only [List.map_map] at eq
  change ((List.range 53).map (fun i => 7 -
    (digits (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4))).getD i 0)).sum = _ at eq
  rw [eq]
  exact qualifying_chain_cost _ good

theorem sum_scaled {α : Type} (xs : List α) (f g : α → Nat) (k : Nat)
    (each : ∀ x ∈ xs, f x = g x * k) :
    (xs.map f).sum = (xs.map g).sum * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := each x (by simp)
    have ht : ∀ y ∈ xs, f y = g y * k := by
      intro y hy
      exact each y (by simp [hy])
    simp only [List.map_cons, List.sum_cons]
    rw [hx, ih ht, Nat.add_mul]

/-- Aggregate measured chain input bytes and message blocks for a reached,
    qualifying layer on a complete wire signature. -/
theorem countedLayer_chainCost (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) (hs : seed.length = 20) (size : sig.length = 7812) (hn : n < 3)
    (good : digitsOK (digitHash h seed (position n (layerHeight n) index) value
      (slice sig (layerOffset n) 4)) = true) :
    ((countedLayer h seed sig n index value).chains.map ShortRun.bytes).sum = 14734 ∧
    ((countedLayer h seed sig n index value).chains.map ShortRun.blocks).sum = 278 := by
  let runs := (countedLayer h seed sig n index value).chains
  have each : ∀ run ∈ runs, run.bytes = run.calls * 106 ∧ run.blocks = run.calls * 2 := by
    intro run hr
    simp only [runs, countedLayer, good, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.mem_map] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have hc := countedChain_cost h seed (position n (layerHeight n) index) i
      ((digits (digitHash h seed (position n (layerHeight n) index) value
        (slice sig (layerOffset n) 4))).getD i 0)
      (node sig (layerOffset n + 4 + i * 20)) hs
      (layer_chain_readback sig size n i hn (List.mem_range.mp hi))
    simpa only [countedChain_calls] using hc
  have calls : (runs.map ShortRun.calls).sum = 139 := countedLayer_chainCalls h seed sig n index value good
  have hb := sum_scaled runs ShortRun.bytes ShortRun.calls 106 (fun r hr => (each r hr).1)
  have hk := sum_scaled runs ShortRun.blocks ShortRun.calls 2 (fun r hr => (each r hr).2)
  rw [calls] at hb hk
  exact ⟨hb, hk⟩

/-- Aggregate measured inner operations once, without an extra opaque layer
    charge. A path exists exactly when the compression was reached. -/
def LayerRun.cost (r : LayerRun) : Cost :=
  let pathCalls := (r.path.map (fun p => p.calls)).getD 0
  let pathBytes := (r.path.map (fun p => p.bytes)).getD 0
  let pathBlocks := (r.path.map (fun p => p.blocks)).getD 0
  let reached := r.path.isSome
  ⟨1 + (r.chains.map ShortRun.calls).sum + pathCalls,
    r.digitBytes + (r.chains.map ShortRun.bytes).sum + pathBytes,
    max 1 ((r.digitBytes + 63) / 64) +
      (r.chains.map ShortRun.blocks).sum + pathBlocks,
    if reached then 1 else 0,
    r.compressionBytes,
    if reached then max 1 ((r.compressionBytes + 127) / 128) else 0⟩

/-- The previously exposed stage cost equals the sum of the actual measured
    counter hash, chain steps, compression and path, including rejection. -/
theorem countedLayer_cost (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) (hs : seed.length = 20) (hv : value.length = 20)
    (size : sig.length = 7812) (hn : n < 3) :
    (countedLayer h seed sig n index value).cost =
      layerCost (layerHeight n) ((countedLayer h seed sig n index value).result.isSome) := by
  let dh := digitHash h seed (position n (layerHeight n) index) value
    (slice sig (layerOffset n) 4)
  have digit := countedLayer_digitBytes h seed sig n index value hs hv size hn
  cases hd : digitsOK dh with
  | false =>
    have bad := countedLayer_reject h seed sig n index value hd
    simp [LayerRun.cost, layerCost, digit, bad.1, bad.2.1, bad.2.2.1, bad.2.2.2]
  | true =>
    have calls := countedLayer_chainCalls h seed sig n index value hd
    have chain := countedLayer_chainCost h seed sig n index value hs size hn hd
    have comp := countedLayer_compressionBytes h seed sig n index value hs size hn hd
    obtain ⟨path, hp, hc, hb, hk⟩ :=
      countedLayer_pathCost h seed sig n index value hs size hn hd
    have result : (countedLayer h seed sig n index value).result.isSome = true := by
      simp [countedLayer, hd, dh]
    simp [LayerRun.cost, layerCost, digit, calls, chain.1, chain.2, comp,
      hp, hc, hb, hk, result]
    omega

theorem sum_constant {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (each : ∀ x ∈ xs, f x = n) : (xs.map f).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := each x (by simp)
    have ht : ∀ y ∈ xs, f y = n := by
      intro y hy
      exact each y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hx, ih ht, Nat.succ_mul, Nat.add_comm]

/-- Count each FORS leaf and measured path, and the one roots compression. -/
def ForsRun.cost (r : ForsRun) : Cost :=
  ⟨(r.trees.map (fun t => 1 + t.path.calls)).sum,
    (r.trees.map (fun t => t.leafBytes + t.path.bytes)).sum,
    (r.trees.map (fun t => max 1 ((t.leafBytes + 63) / 64) + t.path.blocks)).sum,
    1, r.compressionBytes, max 1 ((r.compressionBytes + 127) / 128)⟩

theorem countedForsPublic_cost (h : Hashes) (seed sig d : Bytes)
    (hs : seed.length = 20) (size : sig.length = 7812) :
    (countedForsPublic h seed sig d).cost = ⟨198, 24588, 396, 1, 510, 4⟩ := by
  let trees := (countedForsPublic h seed sig d).trees
  have count : trees.length = 18 := by simp [trees, countedForsPublic]
  have each : ∀ t ∈ trees, t.leafBytes = 106 ∧ t.path.calls = 10 ∧
      t.path.bytes = 1260 ∧ t.path.blocks = 20 := by
    intro t ht
    simp only [trees, countedForsPublic, List.mem_map] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hi := List.mem_range.mp hi
    have leaf := countedForsRoot_leafBytes h seed sig (position 0 8 (selectedPosition d)) d i hs size hi
    have calls := countedForsRoot_pathCalls h seed sig (position 0 8 (selectedPosition d)) d i
    have path := countedForsRoot_pathCost h seed sig (position 0 8 (selectedPosition d)) d i hs size hi
    exact ⟨leaf, calls, path.1, path.2⟩
  have calls := sum_constant trees (fun t => 1 + t.path.calls) 11 (by
    intro t ht
    simp [(each t ht).2.1])
  have bytes := sum_constant trees (fun t => t.leafBytes + t.path.bytes) 1366 (by
    intro t ht
    simp [(each t ht).1, (each t ht).2.2.1])
  have blocks := sum_constant trees (fun t => max 1 ((t.leafBytes + 63) / 64) + t.path.blocks) 22 (by
    intro t ht
    simp [(each t ht).1, (each t ht).2.2.2])
  have comp := countedForsPublic_compressionBytes h seed sig d hs
  simp only [count] at calls bytes blocks
  dsimp only [trees] at calls bytes blocks
  simp [ForsRun.cost, calls, bytes, blocks, comp]

/-- Evaluate the real verification prefix, recording only reached layer runs.
    Digest and FORS remain the owner's actual functions; the layer list does
    not claim to instrument their internal calls. -/
def countedVerifyLayers (h : Hashes) (key message ctx signature : ByteArray) :
    Bool × List LayerRun :=
  let pk := bytes key
  let sig := bytes signature
  if pk.length != 40 || sig.length != 7812 then (false, []) else
  match messagePrefix (bytes ctx) (bytes message) with
  | none => (false, [])
  | some prefixed =>
    let seed := pk.take 20
    let d := digest h (node sig 0) pk prefixed
    let index := selectedPosition d
    let r0 := forsPublic h seed sig d
    let l0 := countedLayer h seed sig 0 index r0
    match l0.result with
    | none => (false, [l0])
    | some r1 =>
      let l1 := countedLayer h seed sig 1 (index / 256) r1
      match l1.result with
      | none => (false, [l0, l1])
      | some r2 =>
        let l2 := countedLayer h seed sig 2 (index / 65536) r2
        match l2.result with
        | none => (false, [l0, l1, l2])
        | some r3 => (r3 == node pk 20, [l0, l1, l2])

theorem countedVerifyLayers_erasure (h : Hashes) (key message ctx signature : ByteArray) :
    (countedVerifyLayers h key message ctx signature).1 = verify h key message ctx signature := by
  simp only [countedVerifyLayers, verify, reconstruct, countedLayer_erasure]
  split <;> simp_all [Option.bind]
  all_goals repeat' (first | split at * | simp_all)

theorem countedVerifyLayers_atMostThree (h : Hashes) (key message ctx signature : ByteArray) :
    (countedVerifyLayers h key message ctx signature).2.length ≤ 3 := by
  simp only [countedVerifyLayers]
  all_goals repeat' (first | split at * | simp_all)

/-- Verification with observed FORS trees as well as reached WOTS layers.
    The digest calls remain the actual production digest. -/
structure VerificationRun where
  verdict : Bool
  fors : Option ForsRun
  layers : List LayerRun

def countedVerify (h : Hashes) (key message ctx signature : ByteArray) : VerificationRun :=
  let pk := bytes key
  let sig := bytes signature
  if pk.length != 40 || sig.length != 7812 then ⟨false, none, []⟩ else
  match messagePrefix (bytes ctx) (bytes message) with
  | none => ⟨false, none, []⟩
  | some prefixed =>
    let seed := pk.take 20
    let d := digest h (node sig 0) pk prefixed
    let index := selectedPosition d
    let fr := countedForsPublic h seed sig d
    let l0 := countedLayer h seed sig 0 index fr.result
    match l0.result with
    | none => ⟨false, some fr, [l0]⟩
    | some r1 =>
      let l1 := countedLayer h seed sig 1 (index / 256) r1
      match l1.result with
      | none => ⟨false, some fr, [l0, l1]⟩
      | some r2 =>
        let l2 := countedLayer h seed sig 2 (index / 65536) r2
        match l2.result with
        | none => ⟨false, some fr, [l0, l1, l2]⟩
        | some r3 => ⟨r3 == node pk 20, some fr, [l0, l1, l2]⟩

theorem countedVerify_erasure (h : Hashes) (key message ctx signature : ByteArray) :
    (countedVerify h key message ctx signature).verdict = verify h key message ctx signature := by
  simp only [countedVerify, verify, reconstruct, countedLayer_erasure, countedForsPublic_erasure]
  split <;> simp_all [Option.bind]
  all_goals repeat' (first | split at * | simp_all)

/-- Digest's two reached calls, with the input widths established by
    `digestInputLengths` and `digestSecondInputLength`. -/
def digestCost (messageBytes contextBytes : Nat) : Cost :=
  ⟨0, 0, 0, 2, 166 + messageBytes + contextBytes,
    1 + (62 + messageBytes + contextBytes + 127) / 128⟩

def layerRunsCost : List LayerRun → Cost
  | [] => zeroCost
  | r :: rs => r.cost.add (layerRunsCost rs)

/-- Aggregate the measured FORS and layer runs, with the two digest calls charged
    exactly when FORS was reached. -/
def VerificationRun.cost (messageBytes contextBytes : Nat) (r : VerificationRun) : Cost :=
  match r.fors with
  | none => zeroCost
  | some fr => (digestCost messageBytes contextBytes).add (fr.cost.add (layerRunsCost r.layers))

/-- The measured stage aggregation and selector's initial charge use the same
    units and do not double-charge the FORS compression. -/
theorem initialCost_refines (m c : Nat) :
    (digestCost m c).add ⟨198, 24588, 396, 1, 510, 4⟩ = initialCost m c := by
  simp [digestCost, Cost.add, initialCost]
  omega

/-- Layer refinement with erasure of the observed result. -/
theorem countedLayer_cost_erased (h : Hashes) (seed sig : Bytes) (n index : Nat)
    (value : Bytes) (hs : seed.length = 20) (hv : value.length = 20)
    (size : sig.length = 7812) (hn : n < 3) :
    (countedLayer h seed sig n index value).cost =
      layerCost (layerHeight n) ((layer h seed sig n index value).isSome) := by
  rw [countedLayer_cost h seed sig n index value hs hv size hn, countedLayer_erasure]

/-- Fixed key and signature wire lengths, with every supplied counter and
    rejection branch preserved, connect the actual-run totals to the selector's
    stage interpreter. -/
theorem countedVerify_cost_eq (h : Hashes) (key message ctx signature : ByteArray)
    (keySize : (bytes key).length = 40) (sigSize : (bytes signature).length = 7812) :
    (countedVerify h key message ctx signature).cost (bytes message).length (bytes ctx).length =
      (meteredVerify h key message ctx signature).2 := by
  have hs : ((bytes key).take 20).length = 20 := by
    simp [keySize]
  simp only [countedVerify, meteredVerify, keySize, sigSize, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i pref hp
    simp only [countedForsPublic_erasure, countedLayer_erasure]
    let seed := (bytes key).take 20
    let sig := bytes signature
    let d := digest h (node sig 0) (bytes key) pref
    let idx := selectedPosition d
    let r0 := forsPublic h seed sig d
    have hc0 := countedLayer_cost_erased h seed sig 0 idx r0 hs
      (forsPublic_length h seed sig d) sigSize (by decide)
    have hf := countedForsPublic_cost h seed sig d hs sigSize
    split
    · rename_i h0
      simp only [VerificationRun.cost, layerRunsCost]
      rw [hf, hc0, h0]
      simp [Cost.add, digestCost, initialCost, layerCost, zeroCost]
      omega
    · rename_i r1 h0
      have hv1 := layer_result_length h seed sig 0 idx r0 r1 h0
      have hc1 := countedLayer_cost_erased h seed sig 1 (idx / 256) r1 hs hv1 sigSize (by decide)
      split
      · rename_i h1
        simp only [VerificationRun.cost, layerRunsCost]
        rw [hf, hc0, hc1, h0, h1]
        simp [Cost.add, digestCost, initialCost, layerCost, layerHeight, zeroCost]
        omega
      · rename_i r2 h1
        have hv2 := layer_result_length h seed sig 1 (idx / 256) r1 r2 h1
        have hc2 := countedLayer_cost_erased h seed sig 2 (idx / 65536) r2 hs hv2 sigSize (by decide)
        split
        · rename_i h2
          simp only [VerificationRun.cost, layerRunsCost]
          rw [hf, hc0, hc1, hc2, h0, h1, h2]
          simp [Cost.add, digestCost, initialCost, layerCost, layerHeight, zeroCost]
          omega
        · rename_i r3 h2
          simp only [VerificationRun.cost, layerRunsCost]
          rw [hf, hc0, hc1, hc2, h0, h1, h2]
          simp [Cost.add, digestCost, initialCost, layerCost, layerHeight, zeroCost]
          omega

/-- Malformed key or signature lengths execute no digest, FORS, or layers;
    fixed-length inputs use the measured-stage refinement above. -/
theorem countedVerify_cost_eq_all (h : Hashes) (key message ctx signature : ByteArray) :
    (countedVerify h key message ctx signature).cost (bytes message).length (bytes ctx).length =
      (meteredVerify h key message ctx signature).2 := by
  by_cases hk : (bytes key).length = 40
  · by_cases hs : (bytes signature).length = 7812
    · exact countedVerify_cost_eq h key message ctx signature hk hs
    · simp [countedVerify, meteredVerify, VerificationRun.cost, hk, hs]
  · simp [countedVerify, meteredVerify, VerificationRun.cost, hk]

/-- Every measured success or maximal failure prefix fits the selector, with no
    premise that verification succeeds or the signature has valid wire length. -/
theorem countedVerify_fits (h : Hashes) (key message ctx signature : ByteArray) :
    Cost.Fits
      ((countedVerify h key message ctx signature).cost (bytes message).length (bytes ctx).length)
      (verifyCostBound (bytes message).length (bytes ctx).length) := by
  rw [countedVerify_cost_eq_all]
  exact meteredVerify_fits h key message ctx signature

end Zcash.Experimental.NU8.Resources.Bonsai
