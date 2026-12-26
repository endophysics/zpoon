module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.ShieldedCheckedTreeProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.ShieldedHistoryAdequacy

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ShieldedInventory
open Zcash.Validation.Historical.UtxoProvenance
open Zcash.Chain.Historical.ShieldedHistory
open Zcash.Pools.Orchard.NoteTree
open NoteTreeValidation (InitialRootAgreement)

-- These intentionally incomplete contracts isolate the two implications and
-- the stored-value equality of the actual inventory predicate.
def SoundOnly (table : HashSet) (keys : List Hash32) : Prop :=
  ∀ key value, table[key]? = some value → value = key ∧ key ∈ keys

def CompleteOnly (table : HashSet) (keys : List Hash32) : Prop :=
  ∀ key, key ∈ keys → table[key]? = some key

def MembershipOnly (table : HashSet) (keys : List Hash32) : Prop :=
  ∀ key value, table[key]? = some value → key ∈ keys

def a : Hash32 := 1
def b : Hash32 := 2
def c : Hash32 := 3

def missing : HashSet := ∅
def extra : HashSet := (∅ : HashSet).insert a a |>.insert b b
def wrong : HashSet := (∅ : HashSet).insert a b
def valid : HashSet := (∅ : HashSet).insert a a

private theorem ab : a ≠ b := by decide
private theorem ac : a ≠ c := by decide
private theorem bc : b ≠ c := by decide

private theorem validExact : Exact valid [a] := by
  simpa [valid] using (exact_empty.insert a)

private theorem extraExact : Exact extra [b, a] := by
  simpa [extra] using ((exact_empty.insert a).insert b)

-- An empty map satisfies soundness vacuously, but omits the required key.
theorem missingKey : SoundOnly missing [a] ∧ ¬ Exact missing [a] := by
  constructor
  · intro key value found
    have no := (exact_empty key value).1 found
    simp at no
  · intro exact
    have found := (exact a a).2 ⟨rfl, by simp⟩
    have no := (exact_empty a a).1 found
    simp at no

-- Completeness alone allows an additional self-valued key.
theorem extraKey : CompleteOnly extra [a] ∧ ¬ Exact extra [a] := by
  constructor
  · intro key member
    have same : key = a := by simpa using member
    subst key
    exact (extraExact a a).2 ⟨rfl, by simp⟩
  · intro exact
    have found := (extraExact b b).2 ⟨rfl, by simp⟩
    have member := ((exact b b).1 found).2
    have same : b = a := by simpa using member
    exact ab same.symm

-- Membership without payload equality admits an entry a ↦ b.
theorem wrongValue : MembershipOnly wrong [a] ∧ ¬ Exact wrong [a] := by
  have found : wrong[a]? = some b := by
    simp [wrong, Std.TreeMap.getElem?_insert]
  constructor
  · intro key value lookup
    simp only [wrong, Std.TreeMap.getElem?_insert] at lookup
    split at lookup
    · rename_i equal
      have same := Std.LawfulEqCmp.eq_of_compare equal
      simp [same]
    · have impossible := (exact_empty key value).1 lookup
      simp at impossible
  · intro exact
    exact ab ((exact a b).1 found).1.symm

theorem exactPositive : Exact valid [a] := validExact

-- The unchanged Exact predicate requires an earlier root after a later root,
-- forbids a foreign one, and permits repeated registrations of the same root.
theorem earlierAndForeign :
    extra[a]? = some a ∧ extra[b]? = some b ∧ extra[c]? = none ∧
      Exact extra [a, b, a] := by
  refine ⟨(extraExact a a).2 ⟨rfl, by simp⟩,
    (extraExact b b).2 ⟨rfl, by simp⟩, ?_, ?_⟩
  · apply (extraExact.absent_iff c).2
    simp [Ne.symm ac, Ne.symm bc]
  · intro key value
    rw [extraExact]
    simp [or_comm, or_left_comm, or_assoc]

open Lean Elab Command

private meta partial def mentions (name : Name) : Expr → Bool
  | .const n _ => n == name
  | .app f x => mentions name f || mentions name x
  | .lam _ t b _ | .forallE _ t b _ => mentions name t || mentions name b
  | .letE _ t v b _ => mentions name t || mentions name v || mentions name b
  | .mdata _ e | .proj _ _ e => mentions name e
  | _ => false

private meta partial def forbiddenPremise : Expr → Bool
  | .forallE _ domain body _ =>
      mentions ``CheckedTree domain || mentions ``NoteTreeValidation.TreeRepresents domain ||
        mentions ``SourceNativeJob domain || forbiddenPremise body
  | _ => false

-- Check the exported endpoint before elaborating its unchanged consumer.
run_cmd do
  let env ← getEnv
  let some (.thmInfo info) := env.find? ``FixedNoteHistory.acceptedCut |
    throwError "missing checked-history endpoint"
  if forbiddenPremise info.type then
    throwError "shielded-history forbidden consumer premise"

-- No supplied parent representation or native whole-append truth is needed.
theorem genesisConsumer {sha hash sinsemilla blocks state}
    (history : FixedNoteHistory sha hash sinsemilla blocks state)
    (initial : InitialRootAgreement sinsemilla) (pool : ActionAuthorization.Pool) :
    CheckedTree sinsemilla pool blocks state :=
  ((history.acceptedCut initial).2 pool).2

run_cmd do
  let env ← getEnv
  let some (.thmInfo info) := env.find? ``genesisConsumer | throwError "missing genesis consumer"
  if forbiddenPremise info.type then
    throwError "shielded-history forbidden consumer premise"
  unless (ConstantInfo.thmInfo info).getUsedConstantsAsSet.contains ``FixedNoteHistory.acceptedCut do
    throwError "genesis consumer no longer derives acceptedCut"
  let allowed : NameSet := [``propext, ``Classical.choice, ``Quot.sound].foldl
    (fun set name => set.insert name) {}
  for name in [``missingKey, ``extraKey, ``wrongValue, ``exactPositive, ``earlierAndForeign, ``genesisConsumer] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "unexpected axiom in {name}: {dependency}"

end Tests.ShieldedHistoryAdequacy
