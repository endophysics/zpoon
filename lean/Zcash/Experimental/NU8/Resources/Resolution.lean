module

public import Zcash.Experimental.NU8.Resources.Capacity
import Zcash.Experimental.NU8.Resources.Hash
import Zcash.Encoding.Fields.CompositionProofs
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.ResolutionCost
open Acceptance Zcash.Primitives.Blake2b256 Zcash.Transaction.Digest.V7
open Zcash.Network.Historical Zcash.Accounting.PoolEffects

open Zcash.Encoding.Fields

/-- Extent of the ordered, CompactSize-framed legacy spent-script root, before
the writer copies any payload. Both ZIP 244 and V7 use these frames. -/
def spentScriptBytes (r : Coins.Resolved) : Nat :=
  r.spent.foldl (fun n coin => match coin.payload with
    | .legacy o => n + varBytesWidth o.scriptPubKey.size
    | .pq _ => n) 0

/-- Retained *new* V7 preimage bytes, including every selected occurrence and
repeated site payload. The identity/authorization trace is owned by framing. -/
def signingBytes (x : Option Computed) : Nat :=
  x.elim 0 (fun s => s.work.elim 0 fun (coins, rows) =>
    8 * coins.legacy.length + varBytesVectorWidth coins.legacy (·.output.scriptPubKey) +
      42 * coins.pq.length + rows.foldl (fun n row => n + (129 + Build.suffixSize row)) 0)

private theorem foldl_sum_sizes (xs : List α) (width : α → Nat) (n : Nat) :
    xs.foldl (fun sz x => sz + width x) n = n + (xs.map width).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, Nat.add_assoc]

private theorem collect_fixed_size (xs : List α) (f : α → ByteArray) (k : Nat)
    (fixed : ∀ x, (f x).size = k) : (Build.collect xs f).size = k * xs.length := by
  have step (ys : List α) (out : ByteArray) :
      (ys.foldl (fun b x => b.fastAppend (f x)) out).size = out.size + k * ys.length := by
    induction ys generalizing out with
    | nil => simp
    | cons x ys ih =>
      rw [List.foldl_cons, ih, ByteArray.fastAppend_eq, ByteArray.size_append,
        fixed, List.length_cons, Nat.mul_succ]
      omega
  simpa [Build.collect] using step xs ByteArray.empty

private theorem suffix_size (s : Signing) : (Build.suffix s).bytes.size = Build.suffixSize s := by
  simp [Build.suffix, Build.suffixSize, ByteArray.fastAppend_eq, appendCompactSize64_size,
    show ∀ n, (ByteArray.emptyWithCapacity n).size = 0 from fun _ => rfl]

/-- Every new preimage retained by the local signing owner, not a budget
obtained by measuring an allocated preimage or by trusting a trace. -/
theorem signingBytes_exact (s : Computed) (coins : Zcash.Transaction.Digest.V7.Coins)
    (sites : List Signing) (selected : s.work = some (coins, sites)) (cached : Result)
    (observed : s.result = Coins.signCached s.query.scope cached (Build.sign coins sites)) :
    ((s.result.trace.drop cached.trace.length).map (·.request.input.size)).sum = signingBytes (some s) := by
  have dropped := List.drop_left (l₁ := cached.trace.map (·.request.input.size))
    (l₂ := Hash.signingLengths (Build.sign coins sites))
  rw [List.map_drop, observed, Hash.signCached_lengths]
  simp only [List.length_map] at dropped
  rw [dropped]
  have amounts := collect_fixed_size coins.legacy (fun x => Build.amount x.output.value) 8 (by
    intro x; simp [Build.amount, appendI64_size])
  have pq := collect_fixed_size coins.pq (fun x => Build.pqOutput x.output) 42 (by
    intro x; simp [Build.pqOutput, Build.amount, appendLE_size, appendI64_size])
  simp only [Hash.signingLengths, Build.sign, Hash.rootLengths, Hash.messageLengths, Message.size,
    List.nil_append, List.map_map, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero, amounts, pq, varBytesVector_size,
    signingBytes, Option.elim, selected, foldl_sum_sizes, Nat.zero_add]
  rw [show ((fun (s : Suffix) => 129 + s.bytes.size) ∘ Build.suffix) =
      fun s => 129 + Build.suffixSize s from funext (fun s => congrArg (129 + ·) (suffix_size s))]

/-- The old source relation's extent guard is instantiated reflexively here,
not with the capacity we set out to justify. No Ready/Allowed/Fits or valid
response premise is required for the V7 branch. -/
def Read (p : Coins.Parameters) (x : Coins.Occurrence) (f : Coins.Frame) : Prop :=
  Coins.OriginalOld {p with budget := x.source.remaining} x f ∨
    ∃ view result, Coins.modernFrameAt x.source = true ∧ Source x.source view ∧
      Agrees (some p.epoch) view.envelope.header.branch ∧
      Digests Model.hash (fields view) none result ∧
      result = purePlan Model.hash (Coins.rootsQuery p x).scope (Meaning.plan (fields view) none) ∧
      f = ⟨x,Coins.digestPoint result.txid,.modern view result⟩

theorem original {p x f} (h : Read p x f) (room : x.source.remaining ≤ p.budget) : Coins.Original p x f := by
  rcases h with old | modern
  · left
    cases old with
    | v5 v id marker _ selection epoch branch source => exact .v5 v id marker room selection epoch branch source
    | v6 v id marker _ selection epoch branch earlier source =>
      exact .v6 v id marker room selection epoch branch earlier source
  · obtain ⟨v,result,marker,source,branch,msg,meaning,rfl⟩ := modern
    right
    exact ⟨⟨Coins.rootsQuery p x,v,none,result⟩,marker,
      ⟨rfl,⟨source,Wire.V7.allowed source room,branch,rfl,
        Plan.fits_of_required _ _ (Nat.le_refl _)⟩,msg,meaning⟩,rfl⟩

private theorem walk {co h p parent i seen t xs rows u}
    (w : Coins.Walk co h (Read p) parent i seen t xs rows u)
    (room : ∀ x ∈ xs, x.source.remaining ≤ p.budget) :
    Coins.Walk co h (Coins.Original p) parent i seen t xs rows u := by
  induction w with
  | nil => exact .nil
  | cons a b c d e f g h j k _ ih =>
    exact .cons a (original b (room _ (by simp))) c d e f g h j k
      (ih fun _ mem => room _ (List.mem_cons_of_mem _ mem))

def Component (p : Profile) (q : Coins.Request) (out : Coins.Proposal) : Prop :=
  let base := q.parent.economics
  Zip219.Context p base.cut.candidate true ∧ Fees.Selected p base.cut ∧
  q.funding = .feesAndFields out.economics.funding ∧ out.economics.funding.cut = base.cut ∧
  (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) ∧
  ∃ t, Coins.Imported p.consensus base.cut q.parent.entries t ∧
    Coins.Walk p.consensus base.cut.height (Read q.parameters) (Coins.retainedIds q.parent)
      0 ∅ t q.transactions out.rows out.inventory ∧
    Coins.SignedRows q.parameters out.rows out.signatures ∧
    Coins.Assessed p base out.economics.funding out.rows out.economics

private theorem component {p q out} (h : Component p q out)
    (room : ∀ x ∈ q.transactions, x.source.remaining ≤ q.parameters.budget) :
    Coins.Component p q out := by
  obtain ⟨ctx,sel,funding,cut,range,t,loaded,w,sigs,assessed⟩ := h
  exact ⟨ctx,sel,funding,cut,range,t,loaded,walk w room,sigs,assessed⟩

inductive Rows (p : Coins.Parameters) : Nat → List Block.Row → Prop where
  | nil (i) : Rows p i []
  | cons (i r rs f) (capable : Block.Resolver.capable r = true)
      (ordinal : r.ordinal = i) (source : Read p (Block.Resolver.occurrence r) f)
      (identity : f.txid = r.txid) (roots : Block.Resolver.sameRoots r f = true)
      (tail : Rows p (i + 1) rs) : Rows p i (r :: rs)

private theorem rows {p i rs} (h : Rows p i rs)
    (room : ∀ r ∈ rs, r.source.remaining ≤ p.budget) : ResolutionRows p i rs := by
  induction h with
  | nil => exact .nil _
  | cons i r rs f a b src c d _ ih =>
    exact .cons i r rs f a b (original src (room r (by simp))) c d
      (ih fun _ mem => room _ (List.mem_cons_of_mem _ mem))

structure SourceResolution (q : Acceptance.Scope) (flight : Policy.Flight) (b : Block.Result)
    (proposal : Coins.Proposal) : Prop where
  schedule : Economics.Schedule q.before (resolutionSchedule q)
  profile : flight.context.profile = q.before.profile
  mode : flight.context.block.mode = .historyAuthorization
  parent : q.before.parent.economics.cut = flight.context.block.cut
  headerParent : b.view.header.parentHash.toWireBytes = flight.context.block.cut.parentId
  distinct : (b.rows.map Block.Row.txid).Nodup
  inventory : Rows (resolutionRequest q flight b).parameters 0 b.rows
  epoch : (resolutionRequest q flight b).parameters.epoch = Zcash.Network.NU8.branchId.toNat
  registered : Authorization.Registered
  coins : Component flight.context.profile (Authorization.normalize (resolutionRequest q flight b)) proposal

theorem SourceResolution.complete {q f b p} (h : SourceResolution q f b p)
    (room : ∀ r ∈ b.rows, r.source.remaining ≤ q.input.budget)
    (checked : Block.Checked) : Resolution q f b checked p := by
  refine ⟨h.schedule,h.profile,h.mode,h.parent,h.headerParent,h.distinct,rows h.inventory room,h.epoch,
    h.registered,component h.coins ?_⟩
  intro x mem
  simp only [Authorization.normalize, resolutionRequest, Block.Resolver.manifest, List.map_map,
    List.mem_map, Function.comp_apply] at mem
  obtain ⟨r, mem, rfl⟩ := mem
  exact room r mem

end Zcash.Experimental.NU8.Resources.ResolutionCost
