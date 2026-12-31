module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V7.Spec
public import Zcash.Transaction.Digest.V7.Build
public import Zcash.Transaction.Digest.V7.StagedProofs
import Zcash.Encoding.Fields.CompositionProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Primitives.Blake2b256 Zcash.Encoding.Fields
open Zcash.Transaction.Digest.V5 (domain)

namespace Build

private theorem fold (f : α → ByteArray) (xs : List α) (out : ByteArray) :
    xs.foldl (fun b x => b ++ f x) out = out ++ Meaning.each f xs := by
  induction xs generalizing out with
  | nil => simp [Meaning.each]
  | cons x xs ih => rw [List.foldl_cons, ih, Meaning.each, ByteArray.append_assoc]

theorem collect_fields (xs : List α) (f : α → ByteArray) : collect xs f = Meaning.each f xs := by
  simp only [collect, ByteArray.fastAppend_eq, fold, ByteArray.empty_append]

private theorem transparent_fields (t : TransparentFields) : transparent t = Meaning.transparent t := by
  cases h : t.lockTime <;>
    simp only [transparent, Meaning.transparent, leaf, pqEffects, collect_fields, h,
      Meaning.counted, Option.elim, ByteArray.append_assoc] <;> rfl

private theorem spend_fields (ss) : spends ss = Meaning.spends ss := by
  cases ss <;> simp [spends, Meaning.spends, leaf, collect_fields]

private theorem output_fields (os) : outputs os = Meaning.outputs os := by
  cases os <;> simp [outputs, Meaning.outputs, leaf, collect_fields]

/-- The non-transposed per-item contributions, conditional inner empty hashes,
flags, lock time and all physical coinbase counts are fixed before evaluation. -/
theorem effect_fields (x : Effect) : effect x = Meaning.effect x := by
  cases x with
  | transparent t => exact transparent_fields t
  | coinbase c => simp only [effect, Meaning.effect, coinbase, collect_fields]; rfl
  | sapling ss os => rw [effect, Meaning.effect, spend_fields, output_fields]
  | protocol p xs f => cases p <;> simp only [effect, protocol, collect_fields] <;> rfl

theorem authorization_fields (x : Authorization) : authorization x = Meaning.authorization x := by
  cases x with
  | protocol p a => cases p <;> simp only [authorization, collect_fields] <;> rfl
  | _ => simp only [authorization, collect_fields]; rfl

private theorem tagged_fields (xs : List (Envelope.Entry α)) (f g : α → Message)
    (fields : ∀ a, f a = g a) : tagged xs f = Meaning.tagged g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Message.cat (.cat (.bytes (key x.key)) (f x.body)) (tagged xs f) = _
    rw [fields, ih]; rfl

theorem identity_fields (e : Effects) : identity e = Meaning.identityTree e := by
  simp only [identity, collect_fields, tagged_fields e.bundles _ _ effect_fields]; rfl

theorem auth_fields (branch as) : auth branch as = Meaning.authTree branch as := by
  simp only [auth, tagged_fields as _ _ authorization_fields]; rfl

private theorem suffix_fields (s : Signing) : suffix s =
    ⟨Meaning.request s.site.id, Meaning.tag s.site.id.key ++ s.context⟩ := by
  have h : kindCode s.site.id.kind = Meaning.ordinal s.site.id.kind := by cases s.site.id.kind <;> rfl
  simp only [suffix, h, ByteArray.fastAppend_eq, Meaning.tag, Meaning.cs]
  rw [appendCompactSize64_prefix _ s.site.id.key.variant]
  rfl

theorem sign_fields (c sites) : sign c sites = Meaning.signing c sites := by
  have scripts : varBytesVector c.legacy (·.output.scriptPubKey) = Meaning.scripts c := by
    rw [varBytesVector_bytes]
    unfold Meaning.scripts
    induction c.legacy with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons, Meaning.each, ih]
      simp only [appendVarBytes, ByteArray.fastAppend_eq]
      rfl
  simp only [sign, collect_fields, scripts, funext suffix_fields]; rfl

theorem plan_fields (f work) : Meaning.Trees f work (plan f work) := by
  refine ⟨identity_fields _, auth_fields _ _, ?_⟩
  cases work with
  | none => rfl
  | some w => exact congrArg some (sign_fields w.1 w.2)

end Build

/-- Explicit direct digest equations. The shared `eval` is the structural
interpreter of bytes, ordered concatenation and a single personalized hash. -/
structure Digests (hash : Interpretation) (f : Fields) (work : Option (Coins × List Signing))
    (result : Result) : Prop where
  txid : result.txid = (Meaning.identityTree f.effects).eval hash
  auth : result.auth = (Meaning.authTree f.effects.header.branch f.auths).eval hash
  signatures : result.signatures = match work with
    | none => []
    | some (coins, sites) => sites.map fun s =>
        hash (domain "ZcashSigHash_v7_") (Meaning.preimage hash result.txid coins s)

theorem Meaning.Trees.realize {f work plan} (tree : Meaning.Trees f work plan)
    (hash : Interpretation) (scope : Scope) : Digests hash f work (purePlan hash scope plan) := by
  constructor
  · rw [purePlan_txid, tree.txid]
  · rw [purePlan_auth, tree.auth]
  · rw [purePlan_signatures, tree.signatures, purePlan_txid]
    cases work with
    | none => rfl
    | some w =>
      simp only [Option.map, Meaning.signing, List.map_map, Function.comp_def,
        Staged.signatureInput_eq, Meaning.preimage, ByteArray.append_assoc]
      rfl

/-- Equality of effect fields suffices even with unrelated authorization,
context, occurrence tags and requested sites. No collision premise is used. -/
theorem Digests.same_txid {hash f g left right r s} (a : Digests hash f left r)
    (b : Digests hash g right s) (effects : f.effects = g.effects) : r.txid = s.txid := by
  rw [a.txid, b.txid, effects]

theorem Digests.same_roots {hash f left right r s} (a : Digests hash f left r)
    (b : Digests hash f right s) : r.txid = s.txid ∧ r.auth = s.auth :=
  ⟨a.same_txid b rfl, a.auth.trans b.auth.symm⟩

/-- A proof, anchor or signature substitution may affect eligibility. For two
successful constructions with the same effect fields, coins and selected
site/context rows, neither auth data nor the demand operand enters signing. -/
theorem Digests.same_signatures {hash f g coins rows r s}
    (a : Digests hash f (some (coins, rows)) r) (b : Digests hash g (some (coins, rows)) s)
    (effects : f.effects = g.effects) : r.signatures = s.signatures := by
  rw [a.signatures, b.signatures, a.same_txid b effects]

/-- Commitment to changed fields is a preimage statement, not injectivity of
BLAKE. This includes a change anywhere in either ordered spent vector. -/
theorem spent_dependency (c d : Coins)
    (changed : Meaning.amounts c ≠ Meaning.amounts d ∨ Meaning.scripts c ≠ Meaning.scripts d ∨
      Meaning.pqSpent c ≠ Meaning.pqSpent d) (rows other : List Signing) :
    (Build.sign c rows).amounts.body ≠ (Build.sign d other).amounts.body ∨
    (Build.sign c rows).scripts.body ≠ (Build.sign d other).scripts.body ∨
    (Build.sign c rows).pqSpent.body ≠ (Build.sign d other).pqSpent.body := by
  rw [Build.sign_fields, Build.sign_fields]
  simpa only [Meaning.signing, ne_eq, Message.bytes.injEq] using changed

theorem header_dependency (a b : Effects) (changed : Meaning.header a.header ≠ Meaning.header b.header) :
    (Build.identity a).body ≠ (Build.identity b).body := by
  rw [Build.identity_fields, Build.identity_fields]
  intro h
  exact changed (Message.bytes.inj (Message.hash.inj (Message.cat.inj h).1).2.2)

end Zcash.Transaction.Digest.V7
