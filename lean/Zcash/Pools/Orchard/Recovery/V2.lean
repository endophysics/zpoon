module

public import Zcash.Pools.Orchard.Recovery.LocalExec

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery.V2

/-- `actiondesc` admits a canonical `cv` including the identity. The two
    field elements are canonical integers; in particular rho is the actual
    old nullifier, not a reduction of arbitrary wire bytes. -/
def ActionEncoding (i : Input) : Prop :=
  (Zcash.Primitives.Pallas.decodeBytes (wire i.cv)).isSome = true ∧
    i.nullifier.toNat < baseModulus ∧ i.cmx.toNat < baseModulus

instance (i : Input) : Decidable (ActionEncoding i) := by
  unfold ActionEncoding
  infer_instance

/-- `decryptovk` uses the full original ephemeral-key bytes, and the coinbase
    consensus rule fixes OVK to 32 zero bytes (`OutgoingClause`). The shared
    outgoing clause admits exactly the canonical nonzero scalar and canonical
    nonidentity recipient: `concreteorchardkeyagreement` types the inputs to
    KAAgree in GF(r)* and Pallas*, not merely the larger decoding domains. -/
def PlaintextClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  i.encCiphertext.size = 580 ∧
  p.pointMul w.esk n.pkd = some w.shared ∧ w.shared.size = 32 ∧ w.shared ≠ zeros 32 ∧
  w.kdf = p.blake256 "Zcash_OrchardKDF".toUTF8 (w.shared ++ wire i.ephemeralKey) ∧
  w.kdf.size = 32 ∧ n.plaintext.size = 564 ∧ n.version = 2 ∧
  p.aead w.kdf (zeros 12) ByteArray.empty i.encCiphertext = some n.plaintext

/-- Earlier Orchard uses PRFexpand(rseed, [5] || rho), not HRcm. `psi`
    uses a base-field reduction, and `rcm` a scalar-field reduction. Neither
    reduction excludes zero. DiversifyHash retries the fixed empty message
    on identity; the resulting diversified base belongs to Pallas*. -/
def SeedClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  ∃ eskHash psiHash rcmHash,
    eskHash = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 4 ++ wire i.nullifier) ∧
    eskHash.size = 64 ∧ le 32 (number eskHash % scalarModulus) = w.esk ∧
    diversifyPrimitive p n.diversifier = w.gd ∧ w.gd.size = 32 ∧ w.gd ≠ zeros 32 ∧
    psiHash = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 9 ++ wire i.nullifier) ∧
    psiHash.size = 64 ∧ w.psi = le 32 (number psiHash % baseModulus) ∧
    rcmHash = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 5 ++ wire i.nullifier) ∧
    rcmHash.size = 64 ∧ w.rcm = le 32 (number rcmHash % scalarModulus)

/-- Independent pre-NU6.3 Orchard recovery. Authentication certifies the
    entire 564-byte note, including the memo (not just the funding projection).
    Commitment bottom is a failure, but the canonical extraction of a blinded
    identity is zero and is not by itself a failure. The Action's `rk`, proof,
    signature, and its eligibility in context are checked by other rules. -/
def Related (p : Primitives) (i : Input) (n : Note) : Prop :=
  ActionEncoding i ∧ ∃ w,
    OutgoingClause p i n w ∧ PlaintextClause p i n w ∧ SeedClause p i n w ∧
    CommitmentClause p i n w ∧ wire i.ephemeralKey ≠ zeros 32 ∧ EphemeralClause p i n w

/-- The extra operation is confined to the Orchard V2 program, not a
    caller-selected mode on Ironwood operations. -/
inductive Request where
  | common (op : Recovery.Operation)
  | rcm (seed rho : ByteArray)

def Request.role : Request → String
  | .common op => op.role
  | .rcm .. => "rcm-v2"

def Request.input : Request → ByteArray
  | .common op => op.input
  | .rcm seed rho => "Zcash_ExpandSeed".toUTF8 ++ seed ++ ByteArray.empty.push 5 ++ rho

def Request.Valid : Request → Prop
  | .common op => op.Valid
  | .rcm seed rho => seed.size = 32 ∧ rho.size = 32

instance (req : Request) : Decidable req.Valid := by
  cases req <;> unfold Request.Valid <;> infer_instance

def Request.width : Request → Nat
  | .common op => op.width
  | .rcm .. => 64

def Request.failure : Request → Error
  | .common op => Recovery.Plan.failure op
  | .rcm .. => .exceptional

def Request.eval (p : Primitives) : Request → Option ByteArray
  | .common op => op.eval p
  | .rcm seed rho => some (p.blake512 "Zcash_ExpandSeed".toUTF8 (seed ++ ByteArray.empty.push 5 ++ rho))

def Request.answer : Request → Option ByteArray
  | .common op => LocalExec.answer op
  | .rcm seed rho => some ((Zcash.Primitives.Blake2b512.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 5 ++ rho)).val)

/-- Same exact primitive interpretations as in the local Ironwood executor.
    The default record's out-of-domain entries are never reached. -/
def primitives : Primitives := localPrimitives
  ⟨fun _ _ => .empty, fun _ _ => .empty, fun _ _ _ _ => none,
   fun _ => none, fun _ _ => none, fun _ _ => .empty, fun _ _ => none,
   fun _ _ => none, fun _ _ => none, fun _ => none⟩

inductive Plan (α : Type) where
  | done (value : α)
  | failed (error : Error)
  | request (request : Request) (next : ByteArray → Plan α)

namespace Plan

def bind : Plan α → (α → Plan β) → Plan β
  | .done a, f => f a
  | .failed e, _ => .failed e
  | .request req next, f => .request req (fun b => bind (next b) f)

instance : Monad Plan where
  pure := .done
  bind := bind

def require (condition : Bool) (error : Error) : Plan Unit :=
  if condition then .done () else .failed error

def ask (op : Recovery.Operation) : Plan ByteArray :=
  .request (.common op) .done

end Plan

/-- Build requests solely from the original Action and reached local bytes. -/
def plan (i : Input) : Plan Note := do
  Plan.require (i.encCiphertext.size == 580 && i.outCiphertext.size == 80) .actionWidth
  Plan.require (decide (ActionEncoding i)) .exceptional
  let cv := wire i.cv
  let rho := wire i.nullifier
  let cmx := wire i.cmx
  let epk := wire i.ephemeralKey
  let ock ← Plan.ask (.Ock cv cmx epk)
  let out ← Plan.ask (.Out ock i.outCiphertext)
  let pkd := part out 0 32
  let esk := part out 32 32
  Plan.require (number esk > 0 && number esk < scalarModulus) .outgoingScalar
  let affine ← Plan.ask (.Pkd pkd)
  Plan.require (validPoint pkd affine) .outgoingPoint
  let shared ← Plan.ask (.Shared esk pkd)
  Plan.require (shared != zeros 32) .outgoingPoint
  let kdf ← Plan.ask (.Kdf shared epk)
  let plaintext ← Plan.ask (.Note kdf i.encCiphertext)
  Plan.require (plaintext[0]! == 2) .plaintextVersion
  let d := part plaintext 1 11
  let value := part plaintext 12 8
  let seed := part plaintext 20 32
  let expandedEsk ← Plan.ask (.Esk seed rho)
  Plan.require (le 32 (number expandedEsk % scalarModulus) == esk) .eskMismatch
  let gd ← Plan.ask (.Gd d)
  Plan.require (gd != zeros 32) .exceptional
  let expandedPsi ← Plan.ask (.Psi seed rho)
  let psi := le 32 (number expandedPsi % baseModulus)
  let expandedRcm ← (Plan.request (.rcm seed rho) Plan.done)
  let rcm := le 32 (number expandedRcm % scalarModulus)
  let commitment ← Plan.ask (.Commit rcm gd pkd value rho psi)
  Plan.require (commitment == cmx) .commitmentMismatch
  let derivedEpk ← Plan.ask (.Epk esk gd)
  Plan.require (derivedEpk == epk && epk != zeros 32) .ephemeralKeyMismatch
  pure ⟨plaintext, pkd⟩

def execute (program : Plan α) (calls : List Call := []) : Except LocalExec.Stop (α × List Call) :=
  match program with
  | .done a => .ok (a, calls.reverse)
  | .failed e => .error ⟨e, none, calls.reverse⟩
  | .request req next =>
    if !(decide req.Valid) then .error ⟨.transcript, some req.role, calls.reverse⟩ else
    match req.answer with
    | none => .error ⟨req.failure, some req.role, calls.reverse⟩
    | some out =>
      if out.size = req.width then execute (next out) (⟨req.role, req.input, out⟩ :: calls)
      else .error ⟨.transcript, some req.role, calls.reverse⟩

/-- Earlier Orchard coinbase recovery with the zero outgoing viewing key. -/
def recover (input : Input) : Except LocalExec.Stop (Note × List Call) :=
  execute (plan input)

end Zcash.Pools.Orchard.Recovery.V2
