module
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Experimental.NU8.Acceptance.DomainProofs

/-! A specification of consensus field correspondence, not a second import path.
Keep object shape, nonnumeric syntax and resource limits fixed. Describe integer
values using JSON's unbounded getters, independently of the u32/i64 guards.
The iff below covers nested options and ordered vectors as well as scalars. -/
namespace Zcash.Runtime.Historical.Protocol.Wire
open Lean Zcash.Types Zcash.Network.Historical Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Acceptance

private def Reads (d : Json → Decode α) (j : Json) (x : α) : Prop := d j = .ok x
private def NatAt (j : Json) (n : Nat) : Prop := j.getNat? = .ok n
private def IntAt (j : Json) (n : Int) : Prop := j.getInt? = .ok n
private def Field (o : JObject) (k : String) (r : Json → α → Prop) (x : α) : Prop :=
  ∃ j, required o k = .ok j ∧ r j x
private def Maybe (r : Json → α → Prop) (j : Json) (v : Option α) : Prop :=
  match v with
  | none => j = .null
  | some x => j ≠ .null ∧ r j x
private def Optional (o : JObject) (k : String) (r : Json → α → Prop) (zero v : α) : Prop :=
  match o.get? k with
  | none => zero = v
  | some j => r j v

private def Exact (d : Json → Decode α) (r : Json → α → Prop) (p : α → Bool) : Prop :=
  ∀ j v, d j = .ok v ↔ r j v ∧ p v = true

private theorem unsigned : Exact u32 NatAt (fun x => x < 2^32) := by
  intro j v
  simpa only [decodeWireU32, NatAt, decide_eq_true_eq] using decodeWireU32_iff j v

private def fitsI64 (x : Int) : Bool := -(2^63 : Int) ≤ x && x < 2^63

private theorem signed : Exact i64 IntAt fitsI64 := by
  intro j v
  simpa only [decodeWireI64, IntAt, fitsI64, Bool.and_eq_true, decide_eq_true_eq] using decodeWireI64_iff j v

private theorem maybe {d : Json → Decode α} {r p} (h : Exact d r p) :
    Exact (nullable d) (Maybe r) (fun x => x.all p) := by
  have mapped (j : Json) (x : α) : (some <$> d j) = .ok (some x) ↔ d j = .ok x := by
    cases d j <;> simp [Functor.map, Except.map]
  have absent (j : Json) : (some <$> d j) ≠ .ok none := by
    cases d j <;> simp [Functor.map, Except.map]
  intro j v
  cases v <;> cases j <;> simp [nullable, Maybe, mapped, absent, h _ _, pure, Except.pure]

private theorem optional {d : Json → Decode α} {r p} (h : Exact d r p)
    (o : JObject) (k : String) (zero : α) (hz : p zero = true) (v : α) :
    optionalField o k d zero = .ok v ↔ Optional o k r zero v ∧ p v = true := by
  unfold optionalField Optional
  cases o.get? k with
  | some j => exact h j v
  | none => simp [pure, Except.pure]; intro hv; exact hv ▸ hz

private theorem bind_ok {x : Decode α} {f : α → Decode β} {v} :
    (x >>= f) = .ok v ↔ ∃ z, x = .ok z ∧ f z = .ok v := by
  cases x <;> simp [bind, Except.bind]

private inductive Rows (r : Json → α → Prop) : List Json → List α → Prop
  | nil : Rows r [] []
  | cons {j x js xs} : r j x → Rows r js xs → Rows r (j :: js) (x :: xs)

private def Vector (r : Json → α → Prop) (j : Json) (v : Array α) : Prop :=
  ∃ js, j.getArr? = .ok js ∧ js.size ≤ maxItems ∧ Rows r js.toList v.toList

private theorem folded {d : Json → Decode α} {r p} (h : Exact d r p)
    (js : List Json) (acc out : List α) :
    js.foldlM (fun a j => do pure ((← d j) :: a)) acc = .ok out ↔
    ∃ xs, Rows r js xs ∧ xs.all p = true ∧ xs.reverse ++ acc = out := by
  induction js generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq]
    constructor
    · intro e; exact ⟨[], .nil, rfl, e⟩
    · rintro ⟨_, rows, _, e⟩; cases rows; exact e
  | cons j js ih =>
    simp only [List.foldlM_cons, bind_ok, ih, h _ _]
    simp only [pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, ⟨x, ⟨hx,px⟩, rfl⟩, xs, rows, ps, e⟩
      exact ⟨x :: xs, .cons hx rows, by simp [px, ps], by simpa using e⟩
    · rintro ⟨_, rows, ps, e⟩
      cases rows with
      | cons hx tail =>
        simp only [List.all_cons, Bool.and_eq_true] at ps
        exact ⟨_, ⟨_, ⟨hx,ps.1⟩, rfl⟩, _, tail, ps.2, by simpa using e⟩

private theorem vector {d : Json → Decode α} {r p} (h : Exact d r p) :
    Exact (arrayValues d) (Vector r) (fun xs => xs.all p) := by
  intro j v
  have mapped : arrayValues d j = .ok v ↔ values d j = .ok v.toList := by
    unfold arrayValues
    cases values d j <;> simp [Except.map, ← Array.toList_inj]
  rw [mapped]
  unfold Vector values
  cases he : j.getArr? with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok js =>
    simp only [Except.mapError, bind_ok, Except.ok.injEq, exists_eq_left']
    by_cases large : js.size > maxItems
    · simp [large, Nat.not_le_of_lt large, fail, bind, Except.bind]
    · simp only [large, ↓reduceIte, bind_ok, ← Array.foldlM_toList, folded h,
        List.append_nil, Nat.le_of_not_gt large, true_and]
      simp only [pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro ⟨_, ⟨xs, rows, ps, rfl⟩, heq⟩
        simp only [List.reverse_reverse] at heq
        subst xs
        exact ⟨rows, by simpa using ps⟩
      · rintro ⟨rows, ps⟩
        exact ⟨_, ⟨_, rows, by simpa using ps, rfl⟩, by simp⟩

private def activationsFields (j : Json) (v : Activations) : Prop :=
  ∃ o, exactObject ["overwinter", "sapling", "blossom", "heartwood", "canopy", "nu5"] j ["nu6", "nu6_1", "nu6_2", "nu6_3", "nu7", "nu8"] = .ok o ∧
    Field o "overwinter" (Maybe NatAt) v.overwinter ∧
    Field o "sapling" (Maybe NatAt) v.sapling ∧
    Field o "blossom" (Maybe NatAt) v.blossom ∧
    Field o "heartwood" (Maybe NatAt) v.heartwood ∧
    Field o "canopy" (Maybe NatAt) v.canopy ∧
    Field o "nu5" (Maybe NatAt) v.nu5 ∧
    Optional o "nu6" (Maybe NatAt) none v.nu6 ∧
    Optional o "nu6_1" (Maybe NatAt) none v.nu6_1 ∧
    Optional o "nu6_2" (Maybe NatAt) none v.nu6_2 ∧
    Optional o "nu6_3" (Maybe NatAt) none v.nu6_3 ∧
    Optional o "nu7" (Maybe NatAt) none v.nu7 ∧
    Optional o "nu8" (Maybe NatAt) none v.nu8

private def activationsOK (v : Activations) : Bool :=
  (v.overwinter.all (fun x => x < 2^32)) &&
  (v.sapling.all (fun x => x < 2^32)) &&
  (v.blossom.all (fun x => x < 2^32)) &&
  (v.heartwood.all (fun x => x < 2^32)) &&
  (v.canopy.all (fun x => x < 2^32)) &&
  (v.nu5.all (fun x => x < 2^32)) &&
  (v.nu6.all (fun x => x < 2^32)) &&
  (v.nu6_1.all (fun x => x < 2^32)) &&
  (v.nu6_2.all (fun x => x < 2^32)) &&
  (v.nu6_3.all (fun x => x < 2^32)) &&
  (v.nu7.all (fun x => x < 2^32)) &&
  (v.nu8.all (fun x => x < 2^32))

private theorem activationsExact : Exact activations activationsFields activationsOK := by
  intro j v
  simp only [activations, bind_ok, pure, Except.pure, Except.ok.injEq, (maybe unsigned) _ _, optional
      (maybe unsigned) _ "nu6" none (by rfl) _, optional (maybe unsigned) _ "nu6_1" none (by rfl) _,
      optional (maybe unsigned) _ "nu6_2" none (by rfl) _, optional (maybe unsigned) _ "nu6_3" none
      (by rfl) _, optional (maybe unsigned) _ "nu7" none (by rfl) _, optional (maybe unsigned) _ "nu8"
      none (by rfl) _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, ⟨d1, c1⟩, j2, h2, a2, ⟨d2, c2⟩, j3, h3, a3, ⟨d3, c3⟩, j4, h4, a4, ⟨d4,
      c4⟩, j5, h5, a5, ⟨d5, c5⟩, j6, h6, a6, ⟨d6, c6⟩, a7, ⟨d7, c7⟩, a8, ⟨d8, c8⟩, a9, ⟨d9, c9⟩, a10,
      ⟨d10, c10⟩, a11, ⟨d11, c11⟩, a12, ⟨d12, c12⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, ⟨j6, h6,
      d6⟩, d7, d8, d9, d10, d11, d12⟩
    · simp only [activationsOK, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩
  · rintro ⟨fields, widths⟩
    simp only [activationsOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, ⟨j6, h6, d6⟩,
      d7, d8, d9, d10, d11, d12⟩ := fields
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩ := widths
    exact ⟨o, ho, j1, h1, _, ⟨d1, c1⟩, j2, h2, _, ⟨d2, c2⟩, j3, h3, _, ⟨d3, c3⟩, j4, h4, _, ⟨d4, c4⟩,
      j5, h5, _, ⟨d5, c5⟩, j6, h6, _, ⟨d6, c6⟩, _, ⟨d7, c7⟩, _, ⟨d8, c8⟩, _, ⟨d9, c9⟩, _, ⟨d10, c10⟩,
      _, ⟨d11, c11⟩, _, ⟨d12, c12⟩, rfl⟩

private def powFields (j : Json) (v : Pow) : Prop :=
  ∃ o, exactObject ["equihashN", "equihashK", "powLimit", "averagingWindow", "maxAdjustUp", "maxAdjustDown", "preBlossomSpacing", "postBlossomSpacing", "noRetargeting", "minDifficultyAfterParentHeight"] j = .ok o ∧
    (∃ h, Field o "powLimit" (Reads hash32) h ∧ Hash32.value h = v.powLimit) ∧
    Field o "equihashN" NatAt v.equihashN ∧
    Field o "equihashK" NatAt v.equihashK ∧
    Field o "averagingWindow" NatAt v.averagingWindow ∧
    Field o "maxAdjustUp" NatAt v.maxAdjustUp ∧
    Field o "maxAdjustDown" NatAt v.maxAdjustDown ∧
    Field o "preBlossomSpacing" NatAt v.preBlossomSpacing ∧
    Field o "postBlossomSpacing" NatAt v.postBlossomSpacing ∧
    Field o "noRetargeting" (Reads boolean) v.noRetargeting ∧
    Field o "minDifficultyAfterParentHeight" (Maybe NatAt) v.minDifficultyAfterParentHeight

private def powOK (v : Pow) : Bool :=
  (v.equihashN < 2^32) &&
  (v.equihashK < 2^32) &&
  (v.powLimit < 2^256) &&
  (v.averagingWindow < 2^32) &&
  (v.maxAdjustUp < 2^32) &&
  (v.maxAdjustDown < 2^32) &&
  (v.preBlossomSpacing < 2^32) &&
  (v.postBlossomSpacing < 2^32) &&
  (v.minDifficultyAfterParentHeight.all (fun x => x < 2^32))

private theorem powExact : Exact pow powFields powOK := by
  intro j v
  simp only [pow, bind_ok, pure, Except.pure, Except.ok.injEq, unsigned _ _, (maybe unsigned) _ _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, d1, j2, h2, a2, ⟨d2, c2⟩, j3, h3, a3, ⟨d3, c3⟩, j4, h4, a4, ⟨d4, c4⟩,
      j5, h5, a5, ⟨d5, c5⟩, j6, h6, a6, ⟨d6, c6⟩, j7, h7, a7, ⟨d7, c7⟩, j8, h8, a8, ⟨d8, c8⟩, j9, h9,
      a9, d9, j10, h10, a10, ⟨d10, c10⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨a1, ⟨j1, h1, d1⟩, rfl⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩,
      ⟨j6, h6, d6⟩, ⟨j7, h7, d7⟩, ⟨j8, h8, d8⟩, ⟨j9, h9, d9⟩, ⟨j10, h10, d10⟩⟩
    · simp only [powOK, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨c2, c3⟩, decide_eq_true a1.isLt⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c10⟩
  · rintro ⟨fields, widths⟩
    simp only [powOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨a1, ⟨j1, h1, d1⟩, eq⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩,
      ⟨j6, h6, d6⟩, ⟨j7, h7, d7⟩, ⟨j8, h8, d8⟩, ⟨j9, h9, d9⟩, ⟨j10, h10, d10⟩⟩ := fields
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c2, c3⟩, _⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c10⟩ := widths
    cases v; simp only at eq; subst_vars
    exact ⟨o, ho, j1, h1, _, d1, j2, h2, _, ⟨d2, c2⟩, j3, h3, _, ⟨d3, c3⟩, j4, h4, _, ⟨d4, c4⟩, j5,
      h5, _, ⟨d5, c5⟩, j6, h6, _, ⟨d6, c6⟩, j7, h7, _, ⟨d7, c7⟩, j8, h8, _, ⟨d8, c8⟩, j9, h9, _, d9,
      j10, h10, _, ⟨d10, c10⟩, rfl⟩

private def fundingStreamFields (j : Json) (v : FundingStream) : Prop :=
  ∃ o, exactObject ["id", "startHeight", "endHeight", "numerator", "denominator", "recipients"] j = .ok o ∧
    Field o "id" NatAt v.id ∧
    Field o "startHeight" NatAt v.startHeight ∧
    Field o "endHeight" NatAt v.endHeight ∧
    Field o "numerator" NatAt v.numerator ∧
    Field o "denominator" NatAt v.denominator ∧
    Field o "recipients" (Reads (arrayValues fundingRecipient)) v.recipients

private def fundingStreamOK (v : FundingStream) : Bool :=
  (v.id < 2^32) &&
  (v.startHeight < 2^32) &&
  (v.endHeight < 2^32) &&
  (v.numerator < 2^32) &&
  (v.denominator < 2^32)

private theorem fundingStreamExact : Exact fundingStream fundingStreamFields fundingStreamOK := by
  intro j v
  simp only [fundingStream, bind_ok, pure, Except.pure, Except.ok.injEq, unsigned _ _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, ⟨d1, c1⟩, j2, h2, a2, ⟨d2, c2⟩, j3, h3, a3, ⟨d3, c3⟩, j4, h4, a4, ⟨d4,
      c4⟩, j5, h5, a5, ⟨d5, c5⟩, j6, h6, a6, d6, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, ⟨j6, h6,
      d6⟩⟩
    · simp only [fundingStreamOK, Bool.and_eq_true]
      exact ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩
  · rintro ⟨fields, widths⟩
    simp only [fundingStreamOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, ⟨j6, h6, d6⟩⟩
      := fields
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := widths
    exact ⟨o, ho, j1, h1, _, ⟨d1, c1⟩, j2, h2, _, ⟨d2, c2⟩, j3, h3, _, ⟨d3, c3⟩, j4, h4, _, ⟨d4, c4⟩,
      j5, h5, _, ⟨d5, c5⟩, j6, h6, _, d6, rfl⟩

private def lockboxDisbursementFields (j : Json) (v : LockboxDisbursement) : Prop :=
  ∃ o, exactObject ["address", "scriptPubKey", "value"] j = .ok o ∧
    Field o "address" (Reads string) v.address ∧
    Field o "scriptPubKey" (Reads hexBytes) v.scriptPubKey ∧
    Field o "value" IntAt v.value

private def lockboxDisbursementOK (v : LockboxDisbursement) : Bool :=
  (fitsI64 v.value)

private theorem lockboxDisbursementExact : Exact lockboxDisbursement lockboxDisbursementFields lockboxDisbursementOK := by
  intro j v
  simp only [lockboxDisbursement, bind_ok, pure, Except.pure, Except.ok.injEq, signed _ _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, d1, j2, h2, a2, d2, j3, h3, a3, ⟨d3, c3⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩⟩
    · simp only [lockboxDisbursementOK]
      exact c3
  · rintro ⟨fields, widths⟩
    simp only [lockboxDisbursementOK] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩⟩ := fields
    exact ⟨o, ho, j1, h1, _, d1, j2, h2, _, d2, j3, h3, _, ⟨d3, widths⟩, rfl⟩

private def subsidyFields (j : Json) (v : Subsidy) : Prop :=
  ∃ o, exactObject ["maxMoney", "maxSubsidy", "slowStartInterval", "preBlossomHalvingInterval", "postBlossomHalvingInterval", "coinbaseMaturity", "coinbaseMustBeShielded", "founders", "fundingPeriodLength", "fundingStreams"] j ["lockboxDisbursements"] = .ok o ∧
    Field o "maxMoney" IntAt v.maxMoney ∧
    Field o "maxSubsidy" IntAt v.maxSubsidy ∧
    Field o "slowStartInterval" NatAt v.slowStartInterval ∧
    Field o "preBlossomHalvingInterval" NatAt v.preBlossomHalvingInterval ∧
    Field o "postBlossomHalvingInterval" NatAt v.postBlossomHalvingInterval ∧
    Field o "coinbaseMaturity" NatAt v.coinbaseMaturity ∧
    Field o "coinbaseMustBeShielded" (Reads boolean) v.coinbaseMustBeShielded ∧
    Field o "founders" (Reads (arrayValues founder)) v.founders ∧
    Field o "fundingPeriodLength" NatAt v.fundingPeriodLength ∧
    Field o "fundingStreams" (Vector fundingStreamFields) v.fundingStreams ∧
    Optional o "lockboxDisbursements" (Vector lockboxDisbursementFields) #[] v.lockboxDisbursements

private def subsidyOK (v : Subsidy) : Bool :=
  (fitsI64 v.maxMoney) &&
  (fitsI64 v.maxSubsidy) &&
  (v.slowStartInterval < 2^32) &&
  (v.preBlossomHalvingInterval < 2^32) &&
  (v.postBlossomHalvingInterval < 2^32) &&
  (v.coinbaseMaturity < 2^32) &&
  (v.fundingPeriodLength < 2^32) &&
  (v.fundingStreams.all fundingStreamOK) &&
  (v.lockboxDisbursements.all lockboxDisbursementOK)

private theorem subsidyExact : Exact subsidy subsidyFields subsidyOK := by
  intro j v
  simp only [subsidy, bind_ok, pure, Except.pure, Except.ok.injEq, signed _ _, unsigned _ _, (vector
      fundingStreamExact) _ _, optional (vector lockboxDisbursementExact) _ "lockboxDisbursements" #[]
      (by simp) _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, ⟨d1, c1⟩, j2, h2, a2, ⟨d2, c2⟩, j3, h3, a3, ⟨d3, c3⟩, j4, h4, a4, ⟨d4,
      c4⟩, j5, h5, a5, ⟨d5, c5⟩, j6, h6, a6, ⟨d6, c6⟩, j7, h7, a7, d7, j8, h8, a8, d8, j9, h9, a9,
      ⟨d9, c9⟩, j10, h10, a10, ⟨d10, c10⟩, a11, ⟨d11, c11⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, ⟨j6, h6,
      d6⟩, ⟨j7, h7, d7⟩, ⟨j8, h8, d8⟩, ⟨j9, h9, d9⟩, ⟨j10, h10, d10⟩, d11⟩
    · simp only [subsidyOK, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c9⟩, c10⟩, c11⟩
  · rintro ⟨fields, widths⟩
    simp only [subsidyOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, ⟨j6, h6, d6⟩,
      ⟨j7, h7, d7⟩, ⟨j8, h8, d8⟩, ⟨j9, h9, d9⟩, ⟨j10, h10, d10⟩, d11⟩ := fields
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c9⟩, c10⟩, c11⟩ := widths
    exact ⟨o, ho, j1, h1, _, ⟨d1, c1⟩, j2, h2, _, ⟨d2, c2⟩, j3, h3, _, ⟨d3, c3⟩, j4, h4, _, ⟨d4, c4⟩,
      j5, h5, _, ⟨d5, c5⟩, j6, h6, _, ⟨d6, c6⟩, j7, h7, _, d7, j8, h8, _, d8, j9, h9, _, ⟨d9, c9⟩,
      j10, h10, _, ⟨d10, c10⟩, _, ⟨d11, c11⟩, rfl⟩

private def balanceCheckpointFields (j : Json) (v : SproutBalanceCheckpoint) : Prop :=
  ∃ o, exactObject ["height", "blockHash", "value"] j = .ok o ∧
    Field o "height" NatAt v.height ∧
    Field o "blockHash" (Reads hash32) v.blockHash ∧
    Field o "value" IntAt v.value

private def balanceCheckpointOK (v : SproutBalanceCheckpoint) : Bool :=
  (v.height < 2^32) &&
  (fitsI64 v.value)

private theorem balanceCheckpointExact : Exact balanceCheckpoint balanceCheckpointFields balanceCheckpointOK := by
  intro j v
  simp only [balanceCheckpoint, bind_ok, pure, Except.pure, Except.ok.injEq, unsigned _ _, signed _ _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, ⟨d1, c1⟩, j2, h2, a2, d2, j3, h3, a3, ⟨d3, c3⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩⟩
    · simp only [balanceCheckpointOK, Bool.and_eq_true]
      exact ⟨c1, c3⟩
  · rintro ⟨fields, widths⟩
    simp only [balanceCheckpointOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩⟩ := fields
    obtain ⟨c1, c3⟩ := widths
    exact ⟨o, ho, j1, h1, _, ⟨d1, c1⟩, j2, h2, _, d2, j3, h3, _, ⟨d3, c3⟩, rfl⟩

private def exceptionsFields (j : Json) (v : Exceptions) : Prop :=
  ∃ o, exactObject ["localFutureSeconds", "mtpFutureFirstHeight", "mtpFutureSeconds", "zip209Enabled", "sproutBalanceCheckpoint"] j = .ok o ∧
    Field o "localFutureSeconds" NatAt v.localFutureSeconds ∧
    Field o "mtpFutureFirstHeight" (Maybe NatAt) v.mtpFutureFirstHeight ∧
    Field o "mtpFutureSeconds" NatAt v.mtpFutureSeconds ∧
    Field o "zip209Enabled" (Reads boolean) v.zip209Enabled ∧
    Field o "sproutBalanceCheckpoint" (Maybe balanceCheckpointFields) v.sproutBalanceCheckpoint

private def exceptionsOK (v : Exceptions) : Bool :=
  (v.localFutureSeconds < 2^32) &&
  (v.mtpFutureFirstHeight.all (fun x => x < 2^32)) &&
  (v.mtpFutureSeconds < 2^32) &&
  (v.sproutBalanceCheckpoint.all balanceCheckpointOK)

private theorem exceptionsExact : Exact exceptions exceptionsFields exceptionsOK := by
  intro j v
  simp only [exceptions, bind_ok, pure, Except.pure, Except.ok.injEq, unsigned _ _, (maybe unsigned) _
      _, (maybe balanceCheckpointExact) _ _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, ⟨d1, c1⟩, j2, h2, a2, ⟨d2, c2⟩, j3, h3, a3, ⟨d3, c3⟩, j4, h4, a4, d4,
      j5, h5, a5, ⟨d5, c5⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩⟩
    · simp only [exceptionsOK, Bool.and_eq_true]
      exact ⟨⟨⟨c1, c2⟩, c3⟩, c5⟩
  · rintro ⟨fields, widths⟩
    simp only [exceptionsOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩⟩ := fields
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c5⟩ := widths
    exact ⟨o, ho, j1, h1, _, ⟨d1, c1⟩, j2, h2, _, ⟨d2, c2⟩, j3, h3, _, ⟨d3, c3⟩, j4, h4, _, d4, j5,
      h5, _, ⟨d5, c5⟩, rfl⟩

private def nu7ParametersFields (j : Json) (v : Nu7Parameters) : Prop :=
  ∃ o, exactObject ["initialNsmValueBalance", "nsmReissuanceHeight"] j = .ok o ∧
    Field o "initialNsmValueBalance" IntAt v.initialNsmValueBalance ∧
    Field o "nsmReissuanceHeight" NatAt v.nsmReissuanceHeight

private def nu7ParametersOK (v : Nu7Parameters) : Bool :=
  (fitsI64 v.initialNsmValueBalance) &&
  (v.nsmReissuanceHeight < 2^32)

private theorem nu7ParametersExact : Exact nu7Parameters nu7ParametersFields nu7ParametersOK := by
  intro j v
  simp only [nu7Parameters, bind_ok, pure, Except.pure, Except.ok.injEq, signed _ _, unsigned _ _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, ⟨d1, c1⟩, j2, h2, a2, ⟨d2, c2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩⟩
    · simp only [nu7ParametersOK, Bool.and_eq_true]
      exact ⟨c1, c2⟩
  · rintro ⟨fields, widths⟩
    simp only [nu7ParametersOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩⟩ := fields
    obtain ⟨c1, c2⟩ := widths
    exact ⟨o, ho, j1, h1, _, ⟨d1, c1⟩, j2, h2, _, ⟨d2, c2⟩, rfl⟩

public def consensusFields (j : Json) (v : Consensus) : Prop :=
  ∃ o, exactObject ["genesis", "activations", "pow", "subsidy", "exceptions"] j ["orchardRestrictionStart", "nu7", "nu8Stop"] = .ok o ∧
    Field o "genesis" (Reads genesis) v.genesis ∧
    Field o "activations" activationsFields v.activations ∧
    Field o "pow" powFields v.pow ∧
    Field o "subsidy" subsidyFields v.subsidy ∧
    Field o "exceptions" exceptionsFields v.exceptions ∧
    Optional o "orchardRestrictionStart" (Maybe NatAt) none v.orchardRestrictionStart ∧
    Optional o "nu7" (Maybe nu7ParametersFields) none v.nu7 ∧
    Optional o "nu8Stop" (Maybe NatAt) none v.nu8Stop

private def consensusOK (v : Consensus) : Bool :=
  (activationsOK v.activations) &&
  (powOK v.pow) &&
  (subsidyOK v.subsidy) &&
  (exceptionsOK v.exceptions) &&
  (v.orchardRestrictionStart.all (fun x => x < 2^32)) &&
  (v.nu7.all nu7ParametersOK) &&
  (v.nu8Stop.all (fun x => x < 2^32))

private theorem consensusExact : Exact consensus consensusFields consensusOK := by
  intro j v
  simp only [consensus, bind_ok, pure, Except.pure, Except.ok.injEq, activationsExact _ _, powExact _
      _, subsidyExact _ _, exceptionsExact _ _, optional (maybe unsigned) _ "orchardRestrictionStart"
      none (by rfl) _, optional (maybe nu7ParametersExact) _ "nu7" none (by rfl) _, optional (maybe
      unsigned) _ "nu8Stop" none (by rfl) _]
  constructor
  · rintro ⟨o, ho, j1, h1, a1, d1, j2, h2, a2, ⟨d2, c2⟩, j3, h3, a3, ⟨d3, c3⟩, j4, h4, a4, ⟨d4, c4⟩,
      j5, h5, a5, ⟨d5, c5⟩, a6, ⟨d6, c6⟩, a7, ⟨d7, c7⟩, a8, ⟨d8, c8⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, d6, d7, d8⟩
    · simp only [consensusOK, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨c2, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩
  · rintro ⟨fields, widths⟩
    simp only [consensusOK, Bool.and_eq_true] at widths
    obtain ⟨o, ho, ⟨j1, h1, d1⟩, ⟨j2, h2, d2⟩, ⟨j3, h3, d3⟩, ⟨j4, h4, d4⟩, ⟨j5, h5, d5⟩, d6, d7, d8⟩
      := fields
    obtain ⟨⟨⟨⟨⟨⟨c2, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := widths
    exact ⟨o, ho, j1, h1, _, d1, j2, h2, _, ⟨d2, c2⟩, j3, h3, _, ⟨d3, c3⟩, j4, h4, _, ⟨d4, c4⟩, j5,
      h5, _, ⟨d5, c5⟩, _, ⟨d6, c6⟩, _, ⟨d7, c7⟩, _, ⟨d8, c8⟩, rfl⟩

/-- The production decoder succeeds precisely on the described field values
whose integer ranges fit. No normalization of absent or overflowing options. -/
public theorem decodeConsensus_iff (j : Json) (co : Consensus) :
    decodeConsensus j = .ok co ↔ consensusFields j co ∧ Deployment.WireIntegers co := by
  have mapped : decodeConsensus j = .ok co ↔ consensus j = .ok co := by
    unfold decodeConsensus
    cases consensus j <;> simp [Except.mapError]
  have checkpoint : balanceCheckpointOK = (fun c =>
      c.height < 2^32 && -(2^63 : Int) ≤ c.value && c.value < 2^63) := by
    funext c; simp only [balanceCheckpointOK, fitsI64, Bool.and_assoc]
  rw [mapped, consensusExact _ _]
  simp only [consensusOK, Deployment.WireIntegers, activationsOK, Zip219.schedule,
    powOK, subsidyOK, exceptionsOK, checkpoint, fitsI64, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl

/-- For an admissible deployment no extra integer gate remains at import.
Shape, bytes, vector resources and profile identity are not inferred from numbers. -/
public theorem admissible_decode_iff {p a} (h : Deployment.Admissible p a) (j : Json) :
    decodeConsensus j = .ok p.consensus ↔ consensusFields j p.consensus := by
  rw [decodeConsensus_iff, and_iff_left h.wireRepresentable.1]

end Zcash.Runtime.Historical.Protocol.Wire
