module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Transaction.JoinSplitAuthorization.Spec

@[expose] public section

namespace Zcash.Transaction.JoinSplitAuthorization

open Zcash.Encoding.Fields

/-- Read the transaction-level JoinSplit authorization tail as exact source
ranges; no authorization is read by the zero-JoinSplit branch. -/
def readAuthorization (cursor : Cursor) : Except DecodeError (AuthorizationView × Cursor) := do
  let (publicKey, afterPublicKey) ← readBytes 32 cursor
  let (signature, next) ← readBytes 64 afterPublicKey
  pure ({ publicKey, signature }, next)

/-- Read exactly one fixed-width authorization for a nonempty JoinSplit list. -/
def readAuthorizationOption (joinSplits : List α) (cursor : Cursor) :
    Except DecodeError (Option AuthorizationView × Cursor) := do
  if joinSplits.isEmpty then
    pure (none, cursor)
  else
    let (tail, next) ← readAuthorization cursor
    pure (some tail, next)

/-- Append an authorization tail without altering already-written bytes. -/
def appendAuthorization (out : ByteArray) (authorization : AuthorizationValue) : ByteArray :=
  (out.fastAppend authorization.publicKey).fastAppend authorization.signature

/-- Append the transaction-wide tail when its checked value supplies one. -/
def appendAuthorizationOption (out : ByteArray) : Option AuthorizationValue → ByteArray
  | none => out
  | some authorization => appendAuthorization out authorization

end Zcash.Transaction.JoinSplitAuthorization
