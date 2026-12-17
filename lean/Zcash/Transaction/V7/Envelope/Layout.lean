module

public import Zcash.Transaction.V7.Envelope.Spec

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

def lookupFrom {α} : List (Located α) → Nat → Nat → Option (Nat × Located α)
  | [], _, _ => none
  | x :: xs, t, i => if x.item.key.typeId = t then some (i, x) else lookupFrom xs t (i + 1)

def lookup {α} (xs : List (Located α)) (typeId : Nat) : Option (Nat × Located α) :=
  lookupFrom xs typeId 0

structure Join where
  variant : Option Nat
  delta : Option (Nat × Located Int)
  effect : Option (Nat × Located Span)
  auth : Option (Nat × Located Span)
  deriving DecidableEq

def View.join (v : View) (typeId : Nat) : Join :=
  let d := lookup v.deltas typeId
  let e := lookup v.effects typeId
  let a := lookup v.auths typeId
  let variant := match d with
    | some (_, x) => some x.item.key.variant
    | none => match e with
      | some (_, x) => some x.item.key.variant
      | none => a.map (fun x => x.2.item.key.variant)
  ⟨variant, d, e, a⟩

def Join.deltaValue (j : Join) : Int :=
  match j.delta with
  | none => 0
  | some (_, x) => x.item.body

def View.headerSpans (v : View) : List Span :=
  let p := v.cursor.position
  [⟨p, p + 4⟩, ⟨p + 4, p + 8⟩, ⟨p + 8, p + 12⟩, ⟨p + 12, p + 16⟩]

end Zcash.Transaction.V7.Envelope
