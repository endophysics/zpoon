module

public import Zcash.Pools.Transparent.Script.VM.Values

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- BIP 66, including the final, non-DER hash-type byte. -/
def StrictDER (s : ByteArray) : Prop :=
  9 ≤ s.size ∧ s.size ≤ 73 ∧ byte s 0 = 48 ∧ byte s 1 = s.size - 3 ∧
  let r := byte s 3
  5 + r < s.size ∧
  let t := byte s (5 + r)
  r + t + 7 = s.size ∧ byte s 2 = 2 ∧ 0 < r ∧ byte s 4 < 128 ∧
  (r ≤ 1 ∨ byte s 4 ≠ 0 ∨ 128 ≤ byte s 5) ∧
  byte s (r + 4) = 2 ∧ 0 < t ∧ byte s (r + 6) < 128 ∧
  (t ≤ 1 ∨ byte s (r + 6) ≠ 0 ∨ 128 ≤ byte s (r + 7))

instance (s : ByteArray) : Decidable (StrictDER s) := by
  unfold StrictDER
  infer_instance

/-- CPubKey's syntactic admission, not point or scalar validation. -/
def KeySyntax (key : ByteArray) : Prop :=
  (key.size = 33 ∧ (byte key 0 = 2 ∨ byte key 0 = 3)) ∨
  (key.size = 65 ∧ (byte key 0 = 4 ∨ byte key 0 = 6 ∨ byte key 0 = 7))

instance (key : ByteArray) : Decidable (KeySyntax key) := by
  unfold KeySyntax
  infer_instance

def AllowedTag (tag : UInt8) : Prop := tag.toNat = 1 ∨ tag.toNat = 2 ∨
  tag.toNat = 3 ∨ tag.toNat = 129 ∨ tag.toNat = 130 ∨ tag.toNat = 131

instance (tag : UInt8) : Decidable (AllowedTag tag) := by
  unfold AllowedTag
  infer_instance

/-- The low five bits, not just the six modern encodings, select SINGLE. -/
def isSingle (tag : UInt8) : Prop := tag.toNat % 32 = 3
instance (tag : UInt8) : Decidable (isSingle tag) := by
  unfold isSingle
  infer_instance

/-- On the modern admitted domain the masked rule is exactly the original
two SINGLE bytes. -/
theorem modern_single_equivalence (tag : UInt8) (valid : AllowedTag tag) :
    isSingle tag ↔ tag.toNat = 3 ∨ tag.toNat = 131 := by
  unfold AllowedTag at valid
  unfold isSingle
  omega

def PolicyTag (ctx : Context) (tag : UInt8) : Prop :=
  ctx.policy ≠ .modern ∨ AllowedTag tag

instance (ctx : Context) (tag : UInt8) : Decidable (PolicyTag ctx tag) := by
  unfold PolicyTag
  infer_instance

def MissingSingle (ctx : Context) (tag : UInt8) : Prop :=
  ctx.policy ≠ .zip ∧ isSingle tag ∧ ctx.outputCount ≤ ctx.inputIndex

instance (ctx : Context) (tag : UInt8) : Decidable (MissingSingle ctx tag) := by
  unfold MissingSingle
  infer_instance

def missingResult (ctx : Context) : Except Failure Bool :=
  if ctx.policy = .sprout then .ok false else .error .single

def makeTrial (candidate : Candidate) : Trial :=
  ⟨candidate, candidate.operand.extract 0 (candidate.operand.size - 1),
    candidate.operand[candidate.operand.size - 1]?.getD 0⟩

/-- One reached candidate, including attempts that fail before any digest. -/
inductive Checked (ctx : Context) (c : Candidate) : List Event → Except Failure Bool → Prop where
  | der (bad : c.operand.size ≠ 0) (invalid : ¬ StrictDER c.operand) :
      Checked ctx c [.attempt c] (.error .der)
  | empty (h : c.operand.size = 0) : Checked ctx c [.attempt c] (.ok false)
  | key (nonempty : c.operand.size ≠ 0) (der : StrictDER c.operand)
      (bad : ¬ KeySyntax c.key) : Checked ctx c [.attempt c] (.ok false)
  | suffix (nonempty : c.operand.size ≠ 0) (der : StrictDER c.operand)
      (key : KeySyntax c.key) (bad : c.operand ≠ (makeTrial c).der.push (makeTrial c).tag) :
      Checked ctx c [.attempt c] (.error .der)
  | tag (nonempty : c.operand.size ≠ 0) (der : StrictDER c.operand)
      (key : KeySyntax c.key) (suffix : c.operand = (makeTrial c).der.push (makeTrial c).tag)
      (bad : ¬ PolicyTag ctx (makeTrial c).tag) : Checked ctx c [.attempt c] (.error .hashType)
  | single (nonempty : c.operand.size ≠ 0) (der : StrictDER c.operand)
      (key : KeySyntax c.key) (suffix : c.operand = (makeTrial c).der.push (makeTrial c).tag)
      (tag : PolicyTag ctx (makeTrial c).tag) (missing : MissingSingle ctx (makeTrial c).tag) :
      Checked ctx c [.attempt c] (missingResult ctx)
  | verify (nonempty : c.operand.size ≠ 0) (der : StrictDER c.operand)
      (key : KeySyntax c.key) (suffix : c.operand = (makeTrial c).der.push (makeTrial c).tag)
      (tag : PolicyTag ctx (makeTrial c).tag)
      (available : ¬ MissingSingle ctx (makeTrial c).tag)
      (width : digest.size = 32) :
      Checked ctx c [.attempt c, .verify (makeTrial c) digest b] (.ok b)

/-- Ordered top-first matching. The insufficient-remaining-keys rule stops before
another candidate is inspected. Indices count occurrences, not byte equality. -/
inductive Search (ctx : Context) (site : Site) :
    Nat → Nat → List ByteArray → List ByteArray → List Event → Except Failure Bool → Prop where
  | complete : Search ctx site si ki [] keys [] (.ok true)
  | short (nonempty : sigs ≠ []) (short : keys.length < sigs.length) :
      Search ctx site si ki sigs keys [] (.ok false)
  | fail (enough : (sig :: sigs).length ≤ (key :: keys).length)
      (check : Checked ctx ⟨site, si, ki, sig, key⟩ events (.error err)) :
      Search ctx site si ki (sig :: sigs) (key :: keys) events (.error err)
  | step (enough : (sig :: sigs).length ≤ (key :: keys).length)
      (check : Checked ctx ⟨site, si, ki, sig, key⟩ first (.ok b))
      (next : Search ctx site (if b then si + 1 else si) (ki + 1)
        (if b then sigs else sig :: sigs) keys rest result) :
      Search ctx site si ki (sig :: sigs) (key :: keys) (first ++ rest) result

/-- The preflight requires the extra argument, which is consumed after the trials. -/
def finish (site : Site) (ops : Nat) (tail : List ByteArray) (multi : Bool)
    (ok : Bool) : Except Failure (Nat × List ByteArray) :=
  let remaining := if multi then tail.drop 1 else tail
  if multi && tail.isEmpty then .error .underflow
  else if site.opcode = 173 ∨ site.opcode = 175 then
    if ok then .ok (ops, remaining) else .error .verify
  else .ok (ops, boolean ok :: remaining)

/-- Structural argument layout, after the opcode's own cost was charged. -/
structure SigningLayout where
  ops : Nat
  keys : List ByteArray
  signatures : List ByteArray
  tail : List ByteArray
  multi : Bool

/-- Independently stated preconditions for each structural failure or layout. -/
inductive Layout (site : Site) (ops : Nat) : List ByteArray → Except Failure SigningLayout → Prop where
  | sigUnderflow (small : stack.length < 2) (single : site.opcode = 172 ∨ site.opcode = 173) :
      Layout site ops stack (.error .underflow)
  | sig (single : site.opcode = 172 ∨ site.opcode = 173) :
      Layout site ops (key :: sig :: tail) (.ok ⟨ops, [key], [sig], tail, false⟩)
  | missing (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) :
      Layout site ops [] (.error .underflow)
  | keyWidth (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (wide : n.size > 4) :
      Layout site ops (n :: stack) (.error .numeric)
  | keyRange (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (bad : number n < 0 ∨ 20 < number n) :
      Layout site ops (n :: stack) (.error .keyCount)
  | cost (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (range : 0 ≤ number n ∧ number n ≤ 20) (high : 201 < ops + (number n).toNat) :
      Layout site ops (n :: stack) (.error .opCount)
  | keysMissing (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (range : 0 ≤ number n ∧ number n ≤ 20) (cost : ops + (number n).toNat ≤ 201)
      (short : stack.length ≤ (number n).toNat) : Layout site ops (n :: stack) (.error .underflow)
  | sigWidth (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (range : 0 ≤ number n ∧ number n ≤ 20) (cost : ops + (number n).toNat ≤ 201)
      (found : stack[(number n).toNat]? = some m) (wide : m.size > 4) :
      Layout site ops (n :: stack) (.error .numeric)
  | sigRange (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (range : 0 ≤ number n ∧ number n ≤ 20) (cost : ops + (number n).toNat ≤ 201)
      (found : stack[(number n).toNat]? = some m) (narrow : m.size ≤ 4)
      (bad : number m < 0 ∨ (number n).toNat < number m) :
      Layout site ops (n :: stack) (.error .signatureCount)
  | sigsMissing (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (range : 0 ≤ number n ∧ number n ≤ 20) (cost : ops + (number n).toNat ≤ 201)
      (found : stack[(number n).toNat]? = some m) (narrow : m.size ≤ 4)
      (valid : 0 ≤ number m ∧ number m ≤ (number n).toNat)
      (short : (stack.drop ((number n).toNat + 1)).length ≤ (number m).toNat) :
      Layout site ops (n :: stack) (.error .underflow)
  | ready (multi : site.opcode ≠ 172 ∧ site.opcode ≠ 173) (width : n.size ≤ 4)
      (range : 0 ≤ number n ∧ number n ≤ 20) (cost : ops + (number n).toNat ≤ 201)
      (found : stack[(number n).toNat]? = some m) (narrow : m.size ≤ 4)
      (valid : 0 ≤ number m ∧ number m ≤ (number n).toNat)
      (enough : (number m).toNat < (stack.drop ((number n).toNat + 1)).length) :
      Layout site ops (n :: stack) (.ok ⟨ops + (number n).toNat,
        stack.take (number n).toNat,
        (stack.drop ((number n).toNat + 1)).take (number m).toNat,
        (stack.drop ((number n).toNat + 1)).drop (number m).toNat, true⟩)

/-- Every nonempty operand in a successfully decoded signature layout ends in 01.
The multisignature dummy and operands in skipped branches are not included. -/
def OperandPolicy (l : SigningLayout) : Prop :=
  ∀ s ∈ l.signatures, s.size = 0 ∨ s[s.size - 1]?.getD 0 = 1

instance (l : SigningLayout) : Decidable (OperandPolicy l) := by
  unfold OperandPolicy
  infer_instance

/-- Declarative big-step signature execution, independent of the suspension tree. -/
inductive Signing (ctx : Context) (site : Site) (ops : Nat) (stack : List ByteArray) :
    List Event → Except Failure (Nat × List ByteArray) → Prop where
  | bad (layout : Layout site ops stack (.error e)) : Signing ctx site ops stack [] (.error e)
  | policy (layout : Layout site ops stack (.ok l))
      (required : ctx.requireAll = true) (bad : ¬ OperandPolicy l) :
      Signing ctx site ops stack [] (.error .hashType)
  | failed (layout : Layout site ops stack (.ok l))
      (policy : ctx.requireAll = false ∨ OperandPolicy l)
      (search : Search ctx site 0 0 l.signatures l.keys events (.error e)) :
      Signing ctx site ops stack events (.error e)
  | done (layout : Layout site ops stack (.ok l))
      (policy : ctx.requireAll = false ∨ OperandPolicy l)
      (search : Search ctx site 0 0 l.signatures l.keys events (.ok b)) :
      Signing ctx site ops stack events (finish site l.ops l.tail l.multi b)

end Zcash.Pools.Transparent.Script.VM
