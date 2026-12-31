module

public import Zcash.Runtime.Historical.CompactJson
public import Zcash.Runtime.SignatureDigest.Blake2b
public import Zcash.Pools.Transparent.Script.VM.Types

@[expose] public section

namespace Zcash.Runtime.Historical.ScriptBackend

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256

/-- The supervisor and Rust both count LF. The Lean reader counts payload. -/
def maxFrame : Nat := 40 * 1024 * 1024
def maxBatch : Nat := 1024
def maxContextBytes : Nat := 1024 * 1024
def streamChunkBytes : Nat := 1024 * 1024

/-- The reply adds an array envelope, each raw request verbatim, a JSON
object wrapper, and a quoted 32-byte digest (or a shorter bool/null). -/
def replyOverhead : Nat := 24 + 66

def contextWidth (j : Json) : Option Nat := Zcash.Runtime.Historical.CompactJson.measure 29 j

def ContextFits (j : Json) : Prop := ∃ n, contextWidth j = some n ∧ n ≤ maxContextBytes

def SiteFits (site : VM.Site) : Prop :=
  site.program.size ≤ 10000 ∧ site.pc < 2 ^ 32 ∧ site.ordinal < 2 ^ 32 ∧ site.opcode < 256

instance (site : VM.Site) : Decidable (SiteFits site) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def CandidateFits (c : VM.Candidate) : Prop :=
  SiteFits c.site ∧ c.signatureIndex < 2 ^ 32 ∧ c.keyIndex < 2 ^ 32 ∧
  c.operand.size ≤ 520 ∧ c.key.size ≤ 520

instance (c : VM.Candidate) : Decidable (CandidateFits c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def EventFieldsFit : VM.Event → Prop
  | .attempt _ => False
  | .hash site _ input output => SiteFits site ∧ input.size ≤ Batch.maxInputBytes ∧ output.size = 0
  | .verify trial digest answer => CandidateFits trial.candidate ∧ trial.der.size ≤ 520 ∧
      trial.candidate.operand = trial.der.push trial.tag ∧ digest.size = 32 ∧ answer = false

instance (e : VM.Event) : Decidable (EventFieldsFit e) := by
  cases e <;> unfold EventFieldsFit <;> infer_instance

def EventFits (context : Json) (event : VM.Event) : Prop :=
  ContextFits context ∧ EventFieldsFit event

theorem hash_fits {context site algorithm input} (ctx : ContextFits context)
    (s : SiteFits site) (h : input.size ≤ Batch.maxInputBytes) :
    EventFits context (.hash site algorithm input .empty) := ⟨ctx, s, h, rfl⟩

theorem verify_fits {context trial digest} (ctx : ContextFits context)
    (c : CandidateFits trial.candidate) (der : trial.der.size ≤ 520)
    (tag : trial.candidate.operand = trial.der.push trial.tag) (width : digest.size = 32) :
    EventFits context (.verify trial digest false) := ⟨ctx, c, der, tag, width, rfl⟩

/-- Amount and coordinate domains for both regular and incremental BLAKE.
The 16 MiB Rust guard applies to the transported piece, not the preimage. -/
def BlakeFits (r : Batch.Request) : Prop :=
  r.input.size < 2 ^ 64 ∧ r.job < 2 ^ 64 ∧ r.occurrence < 2 ^ 64 ∧ r.index < 2 ^ 64 ∧
  r.signingRequest.all (· < 2 ^ 64) ∧ r.version.all (fun v => v == 3 || v == 4 || v == 6)

instance (r : Batch.Request) : Decidable (BlakeFits r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- `Json` is retained for structural echo comparison. Rendering an object
once here lets the batch renderer join already-sized rows without first
constructing an oversized encoded array. -/
structure Wire where
  json : Json
  render : Unit → String

def Wire.body (w : Wire) : String := w.render ()

namespace Wire

-- Only the fixed ASCII schema labels use this constructor. Arbitrary JSON
-- strings, including those in context, go through the compact JSON renderer.
def label (s : String) : String := "\"" ++ s ++ "\""
def symbol (s : String) : Wire := ⟨.str s, fun _ => label s⟩
def nat (n : Nat) : Wire := ⟨toJson n, fun _ => toString n⟩
def optionalNat : Option Nat → Wire
  | none => ⟨.null, fun _ => "null"⟩
  | some n => nat n

def bool (b : Bool) : Wire := ⟨.bool b, fun _ => if b then "true" else "false"⟩

def hexStep (s : String) (u : UInt8) : String :=
  (s.push (u.toNat / 16).digitChar).push (u.toNat % 16).digitChar

def hexText (bytes : ByteArray) : String := bytes.data.foldl hexStep ""

def hex (bytes : ByteArray) : Wire :=
  let s := hexText bytes
  ⟨.str s, fun _ => "\"" ++ s ++ "\""⟩

def context (j : Json) : Wire := ⟨j, fun _ => Zcash.Runtime.Historical.CompactJson.core 29 j⟩

def field (kv : String × Wire) : String := label kv.1 ++ ":" ++ kv.2.body

def object (fields : List (String × Wire)) : Wire :=
  ⟨Json.mkObj (fields.map fun (name, value) => (name, value.json)), fun _ =>
    match fields with
    | [] => "{}"
    | f :: fs => Zcash.Runtime.Historical.CompactJson.joinAcc field ("{" ++ field f) fs ++ "}"⟩

/-- One compact frame, with an explicit LF. -/
def line : List Wire → String
  | [] => "[]\n"
  | r :: rs => Zcash.Runtime.Historical.CompactJson.joinAcc Wire.body ("[" ++ r.body) rs ++ "]\n"

/-- Rust's `RawValue` writer preserves the exact request bytes. -/
def echoed (request result : Wire) : Wire :=
  ⟨Json.mkObj [("request", request.json), ("result", result.json)], fun _ =>
    "{\"request\":" ++ request.body ++ ",\"result\":" ++ result.body ++ "}"⟩

end Wire

def phaseName : VM.Phase → String
  | .unlock => "unlock" | .lock => "lock" | .redeem => "redeem"

def algorithmName : VM.Algorithm → String
  | .ripemd160 => "ripemd160" | .sha1 => "sha1" | .sha256 => "sha256"
  | .hash160 => "hash160" | .hash256 => "hash256"

def siteFields (s : VM.Site) : List (String × Wire) :=
  [("phase", .symbol (phaseName s.phase)), ("program", .hex s.program),
   ("pc", .nat s.pc), ("opcode", .nat s.opcode), ("ordinal", .nat s.ordinal)]

def candidateFields (c : VM.Candidate) : List (String × Wire) :=
  siteFields c.site ++ [("signatureIndex", .nat c.signatureIndex),
    ("keyIndex", .nat c.keyIndex), ("operand", .hex c.operand), ("key", .hex c.key)]

def eventFields : VM.Event → List (String × Wire)
  | .attempt c => ("kind", .symbol "attempt") :: candidateFields c
  | .hash s a input output => ("kind", .symbol "hash") :: siteFields s ++
      [("algorithm", .symbol (algorithmName a)), ("input", .hex input), ("output", .hex output)]
  | .verify t digest result => ("kind", .symbol "verify") :: candidateFields t.candidate ++
      [("der", .hex t.der), ("tag", .nat t.tag.toNat), ("digest", .hex digest), ("result", .bool result)]

def eventWire (context : Json) (event : VM.Event) : Wire :=
  .object [("kind", .symbol "event"), ("context", .context context), ("event", .object (eventFields event))]

def blakeIdentity (r : Batch.Request) : Wire := .object [
  ("job", .nat r.job), ("occurrence", .nat r.occurrence),
  ("stage", .symbol (Zcash.Runtime.SignatureDigest.stageName r.stage)), ("index", .nat r.index),
  ("signingRequest", .optionalNat r.signingRequest), ("version", .optionalNat r.version)]

/-- A streamed request carries its original identity and personalization on
*every* piece. Ordinals are byte offsets, independent of wire partitioning. -/
def blakeWire (r : Batch.Request) (input : ByteArray)
    (piece : Option (Nat × Bool) := none) : Wire := .object <|
  [("kind", .symbol "blake"), ("identity", blakeIdentity r),
   ("personalization", .hex r.personalization.val)] ++
  (match piece with | none => [] | some (offset, last) => [("offset", .nat offset), ("last", .bool last)]) ++
  [("input", .hex input)]

def streamEnd (r : Batch.Request) (offset : Nat) : Nat :=
  min (offset + streamChunkBytes) r.input.size

def streamWire (r : Batch.Request) (offset : Nat) : Wire :=
  let after := streamEnd r offset
  blakeWire r (r.input.extract offset after) (some (offset, decide (after = r.input.size)))

/-- Charge row JSON, its possible separator, the echoed-result envelope and
maximum result. The enclosing array and LF are charged separately. -/
def blakeCost (r : Batch.Request) : Nat :=
  if r.input.size ≤ Batch.maxInputBytes then 2 * r.input.size + 512 else maxFrame

/-- Take one stable, nonempty (if its first item fits) prefix before hex or
JSON allocation. Unfit singleton preimages are streamed, not hashed alone. -/
def takeBatch {α : Type} (cost : α → Nat) (available : Nat) (count : Nat) (xs : List α) :
    List α × List α :=
  match count, xs with
  | 0, xs => ([], xs)
  | _+1, [] => ([], [])
  | n+1, x::xs =>
    if cost x ≤ available then
      let (front, remaining) := takeBatch cost (available - cost x) n xs
      (x :: front, remaining)
    else ([], x :: xs)

theorem takeBatch_spec {α : Type} (cost : α → Nat) (available count : Nat) (xs : List α) :
    let (front, rest) := takeBatch cost available count xs
    front ++ rest = xs ∧ front.length ≤ count ∧ (front.map cost).sum ≤ available := by
  induction count generalizing xs available with
  | zero => simp [takeBatch]
  | succ n ih =>
    cases xs with
    | nil => simp [takeBatch]
    | cons x xs =>
      simp only [takeBatch]
      split
      · rename_i h
        cases eq : takeBatch cost (available - cost x) n xs with
        | mk front rest =>
          have spec := ih (available - cost x) xs
          rw [eq] at spec
          obtain ⟨same, count, bytes⟩ := spec
          simp [same, count]
          omega
      · simp

theorem takeBatch_remaining {α : Type} (cost : α → Nat) (available count : Nat) (xs : List α) :
    (takeBatch cost available count xs).2.length ≤ xs.length := by
  have h := takeBatch_spec cost available count xs
  cases eq : takeBatch cost available count xs with
  | mk front rest =>
    rw [eq] at h
    have same := congrArg List.length h.1
    simp [eq] at *
    omega

end Zcash.Runtime.Historical.ScriptBackend
