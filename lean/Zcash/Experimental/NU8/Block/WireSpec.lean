module

public import Zcash.Block.Framing.Spec
public import Zcash.Transaction.Supported.Spec
public import Zcash.Transaction.V7.Envelope.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Wire

open Zcash.Encoding.Fields

inductive Tx where
  | old (v : Zcash.Transaction.Supported.View)
  | v7 (v : Zcash.Transaction.V7.Envelope.View)
  deriving DecidableEq

inductive TxValue where
  | old (v : Zcash.Transaction.Supported.Value)
  | v7 (v : Zcash.Transaction.V7.Envelope.Value)
  deriving DecidableEq

def Tx.cursor : Tx → Cursor
  | .old v => v.cursor
  | .v7 v => v.cursor

def Tx.span : Tx → Span
  | .old v => v.span
  | .v7 v => v.span

def Tx.source (tx : Tx) : Cursor := ⟨tx.cursor.bytes, tx.span.start, tx.span.stop⟩

def Tx.next (tx : Tx) : Cursor := { tx.cursor with position := tx.span.stop }

def Tx.materialize : Tx → TxValue
  | .old v => .old v.materialize
  | .v7 v => .v7 v.materialize

def Tx.replaceSource (bytes : ByteArray) (limit : Nat) : Tx → Tx
  | .old v => .old (v.replaceSource bytes limit)
  | .v7 v => .v7 { v with cursor := { v.cursor with bytes, limit } }

def TxSpec (c : Cursor) (tx : Tx) (n : Cursor) : Prop :=
  match tx with
  | .old v => Zcash.Transaction.Supported.ViewWireSpec c v n
  | .v7 v => Zcash.Transaction.V7.Envelope.ViewWireSpec c v n

abbrev View := Zcash.Block.Framing.View Tx
abbrev Value := Zcash.Block.Framing.Value TxValue
abbrev ViewWireSpec := Zcash.Block.Framing.WireSpec TxSpec

def View.materialize (view : View) : Value :=
  Zcash.Block.Framing.View.materialize Tx.materialize view

end Zcash.Experimental.NU8.Block.Wire
