module

public import Zcash.Runtime.NU8SourceSaplingLayout
public import Zcash.Transaction.V7.Shielded.IndexProofs
import Std.Data.HashMap.Lemmas

@[expose] public section

namespace Zcash.Runtime.NU8SourceSapling
open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Validation.Historical.SaplingAuthorization (spend_exact output_exact)

private theorem original_start {count c xs next} (seqs : Steps (BytesSpec 192) count c xs next)
    {i : Nat} {s : Span} (hit : xs[i]? = some s) : s.start = c.position + 192*i := by
  induction seqs generalizing i with
  | nil => simp at hit
  | cons field _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst s
      simpa using field.2.1
    | succ i =>
      have later := ih (by simpa using hit)
      have advance := field.1.position_eq
      omega

private theorem no_alias {α : Type} {count c next} {xs : List α} {spans : List Span} {span : α → Span}
    (seqs : Steps (BytesSpec 192) count c spans next) (layout : xs.map span = spans)
    {i j : Nat} {a b : α} (atA : xs[i]? = some a) (atB : xs[j]? = some b)
    (same : (span a).start = (span b).start) : i = j := by
  have ha := original_start seqs (s := span a) (i := i) (by simp [← layout,List.getElem?_map,atA])
  have hb := original_start seqs (s := span b) (i := j) (by simp [← layout,List.getElem?_map,atB])
  omega

private theorem fold_get {α : Type} {key : α → Nat} {value : α → List Hash32} {s : α}
    (ls : List α) (init : SaplingHints)
    (same : ∀ a ∈ ls, key a = key s → value a = value s)
    (present : s ∈ ls ∨ init[key s]? = some (value s)) :
    (ls.foldl (fun (map : SaplingHints) a => map.insert (key a) (value a)) init)[key s]? = some (value s) := by
  induction ls generalizing init with
  | nil => exact present.resolve_left (by simp)
  | cons a rest ih =>
    apply ih _ (fun b mem => same b (List.mem_cons_of_mem _ mem))
    rcases present with mem | prior
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact Or.inr (by simp)
      · exact Or.inl tail
    · apply Or.inr
      by_cases eq : key a = key s
      · simp [eq,same a List.mem_cons_self eq]
      · rw [Std.HashMap.getElem?_insert]
        simpa [eq,Ne.symm eq] using prior

private def spendCalls (p : SaplingPlan) (rep : SaplingRepresentation) (ss : List Spend) (i : Nat) : List Call :=
  (ss.zipIdx i).flatMap (fun (s,j) => [saplingSpendProof p rep j s,saplingSpendSignature rep j s])

private theorem spendCall_count (p rep ss i) : (spendCalls p rep ss i).length = 2*ss.length := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    simp only [spendCalls,List.zipIdx_cons,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons]
    change (spendCalls p rep ss (i+1)).length + 1 + 1 = _
    rw [ih]
    omega

private theorem spendCall_at {p rep ss} (i : Nat) {n : Nat} {s} (hit : ss[n]? = some s) :
    (spendCalls p rep ss i)[2*n]? = some (saplingSpendProof p rep (i+n) s) := by
  induction ss generalizing i n with
  | nil => simp at hit
  | cons a ss ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst s
      simp [spendCalls,List.zipIdx_cons]
    | succ n =>
      have found := ih (i+1) (n := n) (by simpa using hit)
      simpa only [spendCalls,List.zipIdx_cons,List.flatMap_cons,List.cons_append,List.nil_append,
        show 2*(n+1) = 2*n+1+1 by omega,List.getElem?_cons_succ,
        show i+1+n = i+(n+1) by omega] using found

private theorem spendInsert {p rep} {s : Spend} {i : Nat} (hit : p.spends[i]? = some s) (hints : SaplingHints) :
    saplingInsertRow (SourceArguments.render (saplingCalls Coordinates.group p rep)).toArray (2*i) s.proof.start hints =
      hints.insert s.proof.start ((rep.spend s).instanceValues.map encodeBase) := by
  have len := spendCall_count p rep p.spends 0
  have hi := (List.getElem?_eq_some_iff.mp hit).1
  have within : 2*i < (spendCalls p rep p.spends 0).length := by omega
  have atCall := spendCall_at (p := p) (rep := rep) 0 hit
  unfold saplingInsertRow
  change (match (SourceArguments.render ((spendCalls p rep p.spends 0 ++ _) ++ _)).toArray[2*i]? with
    | some ⟨⟨_, .proof [row] _⟩, _⟩ => hints.insert s.proof.start row
    | _ => hints) = _
  simp only [List.getElem?_toArray,SourceArguments.render,List.getElem?_map]
  rw [List.getElem?_append_left (Nat.lt_of_lt_of_le within (by simp)),List.getElem?_append_left within,atCall]
  rfl

private theorem outputInsert {p rep} {o : Authorization.Shielded.Output} {i : Nat}
    (hit : p.outputs[i]? = some o) (hints : SaplingHints) :
    saplingInsertRow (SourceArguments.render (saplingCalls Coordinates.group p rep)).toArray
        (2*p.spends.length+i) o.proof.start hints =
      hints.insert o.proof.start ((rep.output o).instanceValues.map encodeBase) := by
  let first := spendCalls p rep p.spends 0
  let second := p.outputs.zipIdx.map (fun (o,i) => saplingOutputProof p rep i o)
  have len : first.length = 2*p.spends.length := spendCall_count p rep p.spends 0
  have hi := (List.getElem?_eq_some_iff.mp hit).1
  have within : 2*p.spends.length+i < (first ++ second).length := by
    simp [len,second]; omega
  have bound : first.length ≤ 2*p.spends.length+i := by omega
  unfold saplingInsertRow
  change (match (SourceArguments.render ((first ++ second) ++ _)).toArray[2*p.spends.length+i]? with
    | some ⟨⟨_, .proof [row] _⟩, _⟩ => hints.insert o.proof.start row
    | _ => hints) = _
  simp only [List.getElem?_toArray,SourceArguments.render,List.getElem?_map]
  rw [List.getElem?_append_left within,List.getElem?_append_right bound,len,Nat.add_sub_cancel_left]
  simp [second,List.getElem?_zipIdx,hit,saplingOutputProof]

private theorem fold_congr_in {α β : Type} {f g : β → α → β} (xs : List α) (init : β)
    (eq : ∀ a ∈ xs, ∀ b, f b a = g b a) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons,eq a List.mem_cons_self]
    exact ih _ (fun b mem => eq b (List.mem_cons_of_mem _ mem))

private theorem packed_hints (p : SaplingPlan) (rep : SaplingRepresentation) :
    saplingHints p (SourceArguments.render (saplingCalls Coordinates.group p rep)) =
      (p.spends.zipIdx.foldl (fun (m : SaplingHints) (s,_) => m.insert s.proof.start ((rep.spend s).instanceValues.map encodeBase)) {},
       p.outputs.zipIdx.foldl (fun (m : SaplingHints) (o,_) => m.insert o.proof.start ((rep.output o).instanceValues.map encodeBase)) {}) := by
  simp only [saplingHints, List.forIn_pure_yield_eq_foldl]
  change (_,_) = _
  congr 1
  · apply fold_congr_in
    rintro ⟨s,i⟩ member b
    exact spendInsert (List.mk_mem_zipIdx_iff_getElem?.mp member) b
  · apply fold_congr_in
    rintro ⟨o,i⟩ member b
    exact outputInsert (List.mk_mem_zipIdx_iff_getElem?.mp member) b

/-- The native compatibility layout is derived from original V7 spans and
canonical represented points and fields; no hint success or round trip is
required from the caller. -/
theorem modern_layout_of_source {p rep} (body : Zcash.Transaction.V7.Shielded.Sapling.BodySpec
    p.source.owner.effectCursor p.source.owner.authCursor p.source.body)
    (spendSpans : p.spends.map Spend.proof = p.source.body.auth.spendProofs)
    (outputSpans : p.outputs.map Authorization.Shielded.Output.proof = p.source.body.auth.outputProofs)
    (spends : ∀ s ∈ p.spends, Zcash.Validation.Historical.SaplingAuthorization.SpendSource Coordinates.group
      (saplingSharedAnchor p) s.effect (rep.spend s))
    (outputs : ∀ o ∈ p.outputs, Zcash.Validation.Historical.SaplingAuthorization.OutputSource Coordinates.group
      o.effect (rep.output o)) :
    SourceArguments.modernSapling p (saplingBindingKey Coordinates.group p rep).representation
      (saplingCalls Coordinates.group p rep) := by
  obtain ⟨_,_,_,_,_,spansS,_,spansO,_⟩ := body.2.2
  let hints := saplingHints p (SourceArguments.render (saplingCalls Coordinates.group p rep))
  have ss (s) (member : s ∈ p.spends) :
      saplingSpendHint p hints.1 s = some ⟨rep.spend s,spends s member⟩ := by
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    have lookup : hints.1[s.proof.start]? = some ((rep.spend s).instanceValues.map encodeBase) := by
      rw [show hints = _ from packed_hints p rep]
      apply fold_get (s := (s,i)) _ _ _ (Or.inl (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
      rintro ⟨other,j⟩ mem eq
      have reached := List.mk_mem_zipIdx_iff_getElem?.mp mem
      have index := no_alias spansS spendSpans reached hit eq
      subst j
      rw [hit] at reached
      cases reached
      rfl
    have exactRead := spend_exact (spends s member)
    simp only [saplingSpendHint,bind,Option.bind,lookup,List.map_map,Function.comp_def,encodeBase_value]
    change (match Zcash.Validation.Historical.SaplingAuthorization.spend Coordinates.group
        (saplingSharedAnchor p) s.effect ((rep.spend s).instanceValues.map Fin.val) with
      | .ok value => some value
      | .error _ => none) = _
    rw [exactRead]
  have oo (o) (member : o ∈ p.outputs) :
      saplingOutputHint hints.2 o = some ⟨rep.output o,outputs o member⟩ := by
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    have lookup : hints.2[o.proof.start]? = some ((rep.output o).instanceValues.map encodeBase) := by
      rw [show hints = _ from packed_hints p rep]
      apply fold_get (s := (o,i)) _ _ _ (Or.inl (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
      rintro ⟨other,j⟩ mem eq
      have reached := List.mk_mem_zipIdx_iff_getElem?.mp mem
      have index := no_alias spansO outputSpans reached hit eq
      subst j
      rw [hit] at reached
      cases reached
      rfl
    have exactRead := output_exact (outputs o member)
    simp [saplingOutputHint,lookup,bind,Option.bind,List.map_map,Function.comp_def,exactRead]
  have spendEq (s) (mem : s ∈ p.spends) : (saplingRepresentation p hints).spend s = rep.spend s := by
    simp [saplingRepresentation,ss s mem]
  have outputEq (o) (mem : o ∈ p.outputs) : (saplingRepresentation p hints).output o = rep.output o := by
    simp [saplingRepresentation,oo o mem]
  have key : saplingBindingKey Coordinates.group p (saplingRepresentation p hints) =
      saplingBindingKey Coordinates.group p rep := by
    unfold saplingBindingKey
    congr 1
    · apply List.map_congr_left; intro s mem; rw [spendEq s mem]
    · apply List.map_congr_left; intro o mem; rw [outputEq o mem]
  have calls : saplingCalls Coordinates.group p (saplingRepresentation p hints) = saplingCalls Coordinates.group p rep := by
    unfold saplingCalls saplingCallsWithKey
    rw [key]
    congr 2
    · apply List.flatMap_congr
      rintro ⟨s,i⟩ member
      simp [saplingSpendProof,saplingSpendSignature,
        spendEq s (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp member))]
    · apply List.map_congr_left
      rintro ⟨o,i⟩ member
      simp [saplingOutputProof,outputEq o (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp member))]
  exact ⟨hints,fun s mem => by simp [ss s mem],fun o mem => by simp [oo o mem],
    by rw [calls],congrArg Point.representation key.symm,calls.symm⟩

end Zcash.Runtime.NU8SourceSapling
