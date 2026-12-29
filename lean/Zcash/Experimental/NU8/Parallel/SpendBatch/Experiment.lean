module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.CountingBytes
public import Zcash.Experimental.NU8.Parallel.SpendBatch.Equation
public import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

abbrev coefficientSpace : Nat := 2 ^ 128

open Zcash.Encoding.Fields (byteAt byteValue littleEndianValue)

/-- A bounded slice of the native allocation as a vector of byte values. -/
def allocationBytes (bytes : ByteArray) (offset n : Nat) (extent : offset + n ≤ bytes.size) :
    Fin n → Fin 256 :=
  fun i =>
    have within : offset + i.val < bytes.size := by have := i.isLt; omega
    ⟨(bytes[offset + i.val]'within).toNat, UInt8.toNat_lt _⟩

private theorem littleEndianDrawEquiv_allocationBytes (bytes : ByteArray) (offset n : Nat)
    (extent : offset + n ≤ bytes.size) :
    (littleEndianDrawEquiv n (allocationBytes bytes offset n extent)).val =
      littleEndianValue bytes offset n := by
  induction n generalizing offset with
  | zero => rfl
  | succ n ih =>
    rw [littleEndianDrawEquiv_succ_val, Zcash.Encoding.Fields.littleEndianValue_succ]
    have within : offset < bytes.size := by omega
    have head : (allocationBytes bytes offset (n + 1) extent 0).val = byteValue bytes offset := by
      simp [allocationBytes, byteValue, byteAt, getElem?_pos bytes offset within]
    have tail : (fun i : Fin n => allocationBytes bytes offset (n + 1) extent i.succ) =
        allocationBytes bytes (offset + 1) n (by omega) := by
      funext i
      apply Fin.ext
      simp [allocationBytes, Nat.add_assoc, Nat.add_comm i.val 1]
    rw [head, tail, ih]

/-- Pack the exact allocation bytes as the worker's two consecutive
    little-endian `u64` reads, low word first, with no modular reduction. -/
theorem allocation_slot_eq_worker_words (bytes : ByteArray) (m : Nat) (extent : 16 * m = bytes.size)
    (i : Fin m) :
    byteDrawsEquiv m (fun j => allocationBytes bytes (16 * j.val) 16 (by
      have := j.isLt
      omega)) i =
      coefficientOfWords (littleEndianValue bytes (16 * i.val) 8).toUInt64
        (littleEndianValue bytes (16 * i.val + 8) 8).toUInt64 := by
  have within : 16 * i.val + 16 ≤ bytes.size := by have := i.isLt; omega
  exact Fin.ext ((littleEndianDrawEquiv_allocationBytes bytes (16 * i.val) 16 within).trans
    (coefficientOfWords_eq_littleEndian bytes (16 * i.val)).symm)

structure DrawHistory where
  size : Nat
  values : Draws coefficientSpace size
  admissible : AdmissiblePrior values

def DrawHistory.empty : DrawHistory := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

def DrawHistory.append (prior : DrawHistory) (x : Draws coefficientSpace m)
    (admit : Admitted prior.values x) : DrawHistory where
  size := prior.size + m
  values := Fin.addCases prior.values x
  admissible := (admitted_append _ _).mpr ⟨prior.admissible, admit⟩

/-- The typed key is the full plan owner (including generation), shielded
    position, width, chunk ordinal, and ordered original Action inventory. -/
structure ChunkSite where
  job : Parallel.JobId
  width : Width
  ordinal : Nat
  members : List Member

def Group.chunkSite (g : Group p) (width : Width) (i : Nat) (xs : List Member) : ChunkSite :=
  ⟨g.id, width, i, xs⟩

/-- An aggregate opportunity is a slice of a single, already frozen input.
    `before` is source order, not a caller-provided count of draws. -/
structure Opportunity where
  plan : Parallel.Plan
  group : Group plan
  width : Width
  before : List (List Member)
  members : List Member
  after : List (List Member)
  exact : group.chunks width = before ++ members :: after
  withinWorker : group.members.length ≤ 16
  admittedKeys : ∀ m ∈ group.members, m.ActionKeyAdmitted
  prior : DrawHistory
  priorFits : prior.size ≤ before.flatten.length

def Opportunity.site (s : Opportunity) : ChunkSite := s.group.chunkSite s.width s.before.length s.members

def Member.canDecode (m : Member) : Bool := m.decode.isSome

def encodingPrefixLength (xs : List Member) : Nat := (xs.takeWhile Member.canDecode).length

theorem encodingPrefixLength_le (xs : List Member) : encodingPrefixLength xs ≤ xs.length :=
  (List.takeWhile_prefix (l := xs) Member.canDecode).length_le

theorem Member.canDecode_iff (m : Member) : m.canDecode = true ↔ m.EncodingValid := by
  cases h : m.decode <;> simp [Member.canDecode, Member.EncodingValid, h]

theorem encodingPrefix_full {xs : List Member} : encodingPrefixLength xs = xs.length ↔
    ∀ x ∈ xs, x.EncodingValid := by
  simp_rw [← Member.canDecode_iff, ← List.takeWhile_eq_self_iff]
  exact ⟨fun h => (List.takeWhile_prefix (l := xs) Member.canDecode).eq_of_length h,
    congrArg List.length⟩

def Opportunity.drawCount (s : Opportunity) : Nat := encodingPrefixLength s.members

abbrev Opportunity.Raw (s : Opportunity) := Draws coefficientSpace s.drawCount

theorem Opportunity.prior_and_members_le (s : Opportunity) : s.prior.size + s.members.length ≤ 16 := by
  have shape := (congrArg (fun chunks : List (List Member) => chunks.flatten.length) s.exact)
  simp only [Group.chunks, partition_exact, List.flatten_append, List.flatten_cons, List.length_append] at shape
  have prior := s.priorFits
  have within := s.withinWorker
  omega

theorem Opportunity.prior_and_draws_le (s : Opportunity) : s.prior.size + s.drawCount ≤ 16 :=
  Nat.le_trans (Nat.add_le_add_left (encodingPrefixLength_le s.members) _) s.prior_and_members_le

/-- The pinned worker checks the whole allocation before serving any words.
    Provider errors are not charged as observed bytes or parser rejections. -/
inductive ProviderState where
  | available | unavailable | transport | fillFailure
  deriving DecidableEq

inductive Consumption where
  | exact | underread | overread | wrongCall
  deriving DecidableEq

structure Operations where
  provider : ProviderState
  consumption : Consumption
  deriving DecidableEq

inductive SamplerAbort where
  | unavailable | transport | fillFailure | drawCheck | underread | overread | wrongCall
  deriving DecidableEq

structure SamplerReply where
  verdict : Except SamplerAbort Bool
  /-- Logical allocation reported by the worker, not bytes supplied by the OS.
      No report exists after transport failure or the adapter's panic paths. -/
  randomBytes : Option Nat
  deriving DecidableEq

/-- Successor history exists on a completed aggregate (including a negative
    caused by a malformed suffix). No later chunk runs on an abort. -/
def Opportunity.idealEquation (s : Opportunity) (x : s.Raw) : Prop :=
  ∃ full : s.drawCount = s.members.length,
    chunkEquation s.members (fun j => x (Fin.cast full.symm j))

theorem Opportunity.idealEquation_iff_signedMSM (s : Opportunity) (x : s.Raw) :
    s.idealEquation x ↔ ∃ (full : s.drawCount = s.members.length)
      (d : Fin s.members.length → Zcash.Primitives.RedPallas.DecodedInputs),
      (∀ i : Fin s.members.length, s.members[i.val].decode = some (d i)) ∧
        signedMSM s.members d (fun i => x (Fin.cast full.symm i)) = .identity := by
  simp only [Opportunity.idealEquation, chunkEquation_iff_signedMSM]

def Opportunity.idealFalseAccept (s : Opportunity) (x : s.Raw) : Prop :=
  Admitted s.prior.values x ∧ s.idealEquation x ∧ s.members.all Member.individual ≠ true

noncomputable def Opportunity.evaluate (s : Opportunity) (x : s.Raw) (op : Operations) : SamplerReply := by
  classical
  exact match op.provider with
  | .unavailable => ⟨.error .unavailable, none⟩
  | .transport => ⟨.error .transport, none⟩
  | .available | .fillFailure =>
    if op.provider = .fillFailure ∧ s.drawCount ≠ 0 then ⟨.error .fillFailure, some 0⟩
    else if ¬ Admitted s.prior.values x then ⟨.error .drawCheck, some (16 * s.drawCount)⟩
    else match op.consumption with
      | .exact => ⟨.ok (decide (s.idealEquation x)), some (16 * s.drawCount)⟩
      | .underread => ⟨.error .underread, some (16 * s.drawCount)⟩
      | .overread => ⟨.error .overread, none⟩
      | .wrongCall => ⟨.error .wrongCall, none⟩

theorem Opportunity.completed (s : Opportunity) {x : s.Raw} {op : Operations} {b : Bool}
    (reply : (s.evaluate x op).verdict = .ok b) :
    Admitted s.prior.values x ∧ (s.idealEquation x ↔ b = true) ∧
      (s.evaluate x op).randomBytes = some (16 * s.drawCount) := by
  classical
  rcases op with ⟨provider, consumption⟩
  cases provider <;> cases consumption <;>
    by_cases h : s.drawCount = 0 <;> by_cases a : Admitted s.prior.values x <;>
    simp_all [Opportunity.evaluate, eq_comm]

theorem Opportunity.positive_falseAccept (s : Opportunity) {x : s.Raw} {op : Operations}
    (reply : (s.evaluate x op).verdict = .ok true) (invalid : s.members.all Member.individual ≠ true) :
    s.idealFalseAccept x := by
  obtain ⟨admit, eq, _⟩ := s.completed reply
  exact ⟨admit, eq.mpr rfl, invalid⟩

theorem Opportunity.malformed_ne_positive (s : Opportunity) {x : s.Raw} {op : Operations}
    (malformed : ∃ m ∈ s.members, ¬ m.EncodingValid) : (s.evaluate x op).verdict ≠ .ok true := by
  intro yes
  obtain ⟨_, eq, _⟩ := s.completed yes
  obtain ⟨m, mem, bad⟩ := malformed
  obtain ⟨full, _⟩ := eq.mpr rfl
  exact bad ((encodingPrefix_full.mp full) m mem)

theorem Opportunity.draw_check_iff (s : Opportunity) (x : s.Raw) :
    (s.evaluate x ⟨.available, .exact⟩).verdict = .error .drawCheck ↔ ¬ Admitted s.prior.values x := by
  classical
  by_cases a : Admitted s.prior.values x <;> simp [Opportunity.evaluate, a]

private theorem chunk_pivot {xs : List Member} {z : Draws coefficientSpace xs.length}
    (equation : chunkEquation xs z) (invalid : xs.all Member.individual ≠ true) :
    ∃ i, OneCompletion i (chunkEquation xs) := by
  obtain ⟨E, residues, _⟩ := equation
  have bad : ∃ j, E j ≠ .identity := by
    by_contra! h
    apply invalid
    rw [List.all_eq_true]
    intro m mem
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    exact (xs[i].individual_eq_true_iff).mpr (residues ⟨i, lt⟩ |>.trans (congrArg some (h ⟨i, lt⟩)))
  obtain ⟨j, nonzero⟩ := bad
  refine ⟨j, ?_⟩
  intro x y hx hy off
  obtain ⟨X, ex, totalX⟩ := hx
  obtain ⟨Y, ey, totalY⟩ := hy
  have sameX : X = E := funext fun i => Option.some.inj ((ex i).symm.trans (residues i))
  have sameY : Y = E := funext fun i => Option.some.inj ((ey i).symm.trans (residues i))
  exact one_completion j nonzero (sameX ▸ totalX) (sameY ▸ totalY) off

private theorem Opportunity.pivot (s : Opportunity) {x : s.Raw} (bad : s.idealFalseAccept x) :
    ∃ j, OneCompletion j (fun y : s.Raw => s.idealEquation y ∧ s.members.all Member.individual ≠ true) := by
  obtain ⟨_, ⟨full, eq⟩, invalid⟩ := bad
  obtain ⟨j, unique⟩ := chunk_pivot eq invalid
  refine ⟨Fin.cast full.symm j, ?_⟩
  intro a b ha hb off
  obtain ⟨_, ea⟩ := ha.1
  obtain ⟨_, eb⟩ := hb.1
  have equal := unique (fun k => a (Fin.cast full.symm k)) (fun k => b (Fin.cast full.symm k))
    ea eb (fun k ne => off _ (fun h => ne (by simpa using congrArg (Fin.cast full) h)))
  funext k
  simpa using congrFun equal (Fin.cast full k)

/-- The unconditional error is over one raw allocation, including rejections
    of zero and duplicates as aborts, never as acceptance. -/
theorem Opportunity.raw_false_accept_le (s : Opportunity) :
    rawProbability s.idealFalseAccept ≤ 1 / (coefficientSpace : ℚ) := by
  classical
  by_cases existsBad : ∃ x, s.idealFalseAccept x
  · obtain ⟨x, bad⟩ := existsBad
    obtain ⟨j, unique⟩ := s.pivot bad
    exact raw_falseAccept_le s.prior.values unique
  · have empty : IsEmpty {x // s.idealFalseAccept x} := ⟨fun x => existsBad ⟨x.1, x.2⟩⟩
    simp [rawProbability, eventCount]

/-- This is conditional on draw checks passing, not on a positive aggregate. -/
theorem Opportunity.admitted_false_accept_le (s : Opportunity) :
    admittedProbability s.prior.values
      (fun x => s.idealEquation x ∧ s.members.all Member.individual ≠ true) ≤
      1 / ((coefficientSpace - s.prior.size - s.drawCount : Nat) : ℚ) := by
  classical
  by_cases existsBad : ∃ x, s.idealFalseAccept x
  · obtain ⟨x, bad⟩ := existsBad
    obtain ⟨j, unique⟩ := s.pivot bad
    exact admitted_falseAccept_le s.prior.values s.prior.admissible
      (s.prior_and_draws_le.trans_lt (by decide)) unique
  · have empty : IsEmpty {x // s.idealFalseAccept x} := ⟨fun x => existsBad ⟨x.1, x.2⟩⟩
    change (eventCount s.idealFalseAccept : ℚ) / _ ≤ _
    simp [eventCount]

theorem Opportunity.admitted_available (s : Opportunity) :
    ∃ x : s.Raw, Admitted s.prior.values x :=
  admitted_nonempty s.prior.values s.prior.admissible (s.prior_and_draws_le.trans_lt (by decide))

theorem Opportunity.all_valid_positive (s : Opportunity) (x : s.Raw)
    (admit : Admitted s.prior.values x) (valid : s.members.all Member.individual = true) :
    s.evaluate x ⟨.available, .exact⟩ = ⟨.ok true, some (16 * s.drawCount)⟩ := by
  classical
  have full : s.drawCount = s.members.length := encodingPrefix_full.mpr (fun x hx =>
    (Member.encodingValid_iff_residual _).mpr ⟨_, x.individual_eq_true_iff.mp
      (List.all_eq_true.mp valid x hx)⟩)
  have hits : s.idealEquation x :=
    ⟨full, chunkEquation_all_valid fun i => List.all_eq_true.mp valid _ (List.getElem_mem i.isLt)⟩
  simp [Opportunity.evaluate, admit, hits]

theorem Opportunity.singleton_no_error (s : Opportunity) (x : s.Raw) {m : Member}
    (singleton : s.members = [m]) : ¬ s.idealFalseAccept x := by
  rintro ⟨admit, ⟨full, hit⟩, invalid⟩
  let i : Fin s.members.length := ⟨0, by simp [singleton]⟩
  have nz := (admit.1 (Fin.cast full.symm i)).1
  generalize he : (fun j => x (Fin.cast full.symm j) : Draws coefficientSpace s.members.length) = z at hit
  have nz' : (z i).val ≠ 0 := by
    rw [← he]
    exact nz
  have keep : ∀ (ys : List Member) (equal : ys = [m]) (z : Draws coefficientSpace ys.length),
      (z ⟨0, by simp [equal]⟩).val ≠ 0 → chunkEquation ys z → m.individual = true := by
    intro ys equal z zn eq
    subst ys
    exact (chunkEquation_singleton_iff zn).mp eq
  exact invalid (by simp [singleton, keep _ singleton z nz' hit])

end Zcash.Experimental.NU8.Parallel.SpendBatch
