module

public import Zcash.Types
public import Zcash.Pools.Transparent.Spec

@[expose] public section

namespace Zcash.Pools.Transparent.Offline
open Zcash.Types


open Zcash.Pools.Transparent (Output Utxo ReadEntry TxInput Change UtxoTable)
open Zcash.Types (Hash32 OutPoint)

/-- The candidate height and the selected network's coinbase-spend policy. -/
structure Policy where
  height : Nat
  maturity : Nat
  allowUnshieldedCoinbase : Bool
  hasTransparentOutputs : Bool
  transactionIndex : Nat
  blockOutputOwners : Std.TreeMap Nat Nat

/-- An explicit finite footprint and the block-local spent set. Missing rows are
missing context; a present row with no value is an authenticated absence. The
reverse trace permits constant-time recording of each ordered state effect. -/
structure State where
  rows : UtxoTable
  spent : Std.TreeMap Nat Unit
  journalRev : List Change

/-- Observable output of sequential input resolution. -/
structure Resolved where
  state : State
  previousOutputs : List Output

/-- Snapshot values retain their exact output and positive origin metadata. -/
def EntryValid (parentHeight : Nat) (entry : ReadEntry) : Prop :=
  match entry.value with
  | none => True
  | some utxo =>
      Zcash.Accounting.ValidAmount false utxo.output.value ∧
        0 < utxo.height.toNat ∧ utxo.height.toNat ≤ parentHeight

instance (parentHeight : Nat) (entry : ReadEntry) : Decidable (EntryValid parentHeight entry) := by
  unfold EntryValid
  split <;> infer_instance

/-- One independent, non-overwriting insertion into the supplied footprint. -/
def LoadStep (parentHeight : Nat) (before after : UtxoTable) (entry : ReadEntry) : Prop :=
  EntryValid parentHeight entry ∧ before.get? entry.point.key = none ∧
    after = before.insert entry.point.key entry

/-- Interpretation of all explicit seed rows, retaining duplicate rejection. -/
inductive Loads (parentHeight : Nat) : UtxoTable → List ReadEntry → UtxoTable → Prop where
  | nil (table : UtxoTable) : Loads parentHeight table [] table
  | cons {before middle after : UtxoTable} {entry : ReadEntry} {entries : List ReadEntry} :
      LoadStep parentHeight before middle entry → Loads parentHeight middle entries after →
        Loads parentHeight before (entry :: entries) after

/-- Spendability is a mathematical statement about origin, value and candidate
height. It is neither a checker equation nor a host-provided validity flag. -/
def Spendable (policy : Policy) (utxo : Utxo) : Prop :=
  Zcash.Accounting.ValidAmount false utxo.output.value ∧
    0 < utxo.height.toNat ∧ utxo.height.toNat ≤ policy.height ∧
      (utxo.coinbase = false ∨
        (utxo.height.toNat + policy.maturity ≤ policy.height ∧
          (policy.allowUnshieldedCoinbase = true ∨ policy.hasTransparentOutputs = false)))

instance (policy : Policy) (utxo : Utxo) : Decidable (Spendable policy utxo) := by
  unfold Spendable
  infer_instance

/-- A candidate output takes precedence over a parent output with the same
outpoint. Therefore forward/self-spends must be rejected before row resolution. -/
def CreationPrecedesSpend (policy : Policy) (point : OutPoint) : Prop :=
  match policy.blockOutputOwners.get? point.key with
  | none => True
  | some owner => owner < policy.transactionIndex

instance (policy : Policy) (point : OutPoint) : Decidable (CreationPrecedesSpend policy point) := by
  unfold CreationPrecedesSpend
  split <;> infer_instance

/-- The pinned source helper panics outside this domain. A domain failure is
operational/unsupported, not a completed consensus rejection. -/
def SourceSpendDomain (policy : Policy) (utxo : Utxo) : Prop :=
  utxo.coinbase = false ∨ utxo.height.toNat + policy.maturity ≤ 2147483647

instance (policy : Policy) (utxo : Utxo) : Decidable (SourceSpendDomain policy utxo) := by
  unfold SourceSpendDomain
  infer_instance

/-- A single spend consumes exactly the referenced present value, records its
full before-image, and cannot consume a block-local outpoint twice. -/
def SpendStep (policy : Policy) (before after : State) (input : TxInput)
    (previous : Output) : Prop :=
  ∃ utxo,
    input.point.isNull = false ∧ input.coinbaseHeight = none ∧
      CreationPrecedesSpend policy input.point ∧
        before.spent.get? input.point.key = none ∧
          before.rows.get? input.point.key = some { point := input.point, value := some utxo } ∧
            SourceSpendDomain policy utxo ∧
              Spendable policy utxo ∧ previous = utxo.output ∧
            after = {
              rows := before.rows.insert input.point.key { point := input.point, value := none }
              spent := before.spent.insert input.point.key ()
              journalRev := { point := input.point, before := some utxo, after := none } :: before.journalRev
            }

/-- Ordered input resolution specifies the exact previous-output vector used by
all later arithmetic and cryptographic requests. -/
inductive Spends (policy : Policy) : State → List TxInput → Resolved → Prop where
  | nil (state : State) : Spends policy state [] { state, previousOutputs := [] }
  | cons {before middle : State} {input : TxInput} {inputs : List TxInput}
      {previous : Output} {later : Resolved} :
      SpendStep policy before middle input previous → Spends policy middle inputs later →
        Spends policy before (input :: inputs)
          { state := later.state, previousOutputs := previous :: later.previousOutputs }

/-- Output indices are represented exactly in the selected wire domain. -/
def OutputPoint (transactionId : Hash32) (index : Nat) : OutPoint :=
  { hash := transactionId, index := UInt32.ofNat index }

/-- Creation preserves the exact output and origin and the true before-image.
There is no invented BIP30 vacancy rule: modern source uniqueness assumptions
and source-domain assertions are recorded separately from consensus predicates. -/
def CreateStep (height : UInt32) (coinbase : Bool) (transactionId : Hash32) (index : Nat)
    (before after : State) (output : Output) : Prop :=
  index ≤ 4294967295 ∧
    let point := OutputPoint transactionId index
    ∃ old,
      before.rows.get? point.key = some { point, value := old } ∧
        after = {
          rows := before.rows.insert point.key
            { point, value := some { output, height, coinbase } }
          spent := before.spent
          journalRev := {
            point := point
            before := old
            after := some { output, height, coinbase }
          } :: before.journalRev
        }

/-- Sequential creation assigns the original output order, without eliding
zero-valued or unspendable-script outputs from the declared state relation. -/
inductive Creates (height : UInt32) (coinbase : Bool) (transactionId : Hash32) :
    Nat → State → List Output → State → Prop where
  | nil (index : Nat) (state : State) : Creates height coinbase transactionId index state [] state
  | cons {index : Nat} {before middle after : State} {output : Output} {outputs : List Output} :
      CreateStep height coinbase transactionId index before middle output →
        Creates height coinbase transactionId (index + 1) middle outputs after →
          Creates height coinbase transactionId index before (output :: outputs) after

/-- Signed shielded contributions to the ordinary transaction's remaining value.
A positive balance supplies transparent value; a negative balance consumes it. -/
structure ShieldedFlow where
  sapling : Int
  orchard : Int
  ironwood : Int

/-- The exact checked sequence used for an ordinary transaction's remaining value. -/
def NumericFee (inputTotal outputTotal : Int) (flow : ShieldedFlow) (fee : Int) : Prop :=
  Zcash.Accounting.ValidAmount true flow.sapling ∧
    Zcash.Accounting.ValidAmount true flow.orchard ∧
      Zcash.Accounting.ValidAmount true flow.ironwood ∧
        Zcash.Accounting.ValidAmount true (inputTotal - outputTotal) ∧
          Zcash.Accounting.ValidAmount true (inputTotal - outputTotal + flow.sapling) ∧
            Zcash.Accounting.ValidAmount true (inputTotal - outputTotal + flow.sapling + flow.orchard) ∧
              Zcash.Accounting.ValidAmount false (inputTotal - outputTotal + flow.sapling + flow.orchard + flow.ironwood) ∧
                fee = inputTotal - outputTotal + flow.sapling + flow.orchard + flow.ironwood

/-- The independent UTXO/value relation for an ordinary transaction. Transaction
shape, timing and shielded membership obligations are separate conjuncts of the
full block relation; cryptographic success is not assumed here. -/
def Transaction (policy : Policy) (transactionId : Hash32) (inputs : List TxInput)
    (outputs : List Output) (flow : ShieldedFlow) (before after : State)
    (previous : List Output) (fee inputTotal outputTotal : Int) : Prop :=
  ∃ resolved,
    Spends policy before inputs resolved ∧ previous = resolved.previousOutputs ∧
      Zcash.Pools.Transparent.OutputPrefixTotal 0 resolved.previousOutputs inputTotal ∧
        Zcash.Pools.Transparent.OutputPrefixTotal 0 outputs outputTotal ∧
          NumericFee inputTotal outputTotal flow fee ∧
            Creates (UInt32.ofNat policy.height) false transactionId 0 resolved.state outputs after

end Zcash.Pools.Transparent.Offline
