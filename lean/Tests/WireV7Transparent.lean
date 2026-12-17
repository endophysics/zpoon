module

import Zcash.Transaction.V7.Transparent.Assembly
import Zcash.Transaction.V7.Transparent.Sites
meta import Zcash.Transaction.V7.Transparent.Assembly
meta import Zcash.Transaction.V7.Transparent.Sites

namespace Tests.WireV7Transparent
open Zcash.Encoding.Fields Zcash.Types Zcash.Transaction.V7 Zcash.Transaction.V7.Transparent

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError name)
  IO.println name

private def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0x31⟩
private def inp : Input := ⟨⟨1, 7⟩, 9⟩
private def rec0 : AuthValue := ⟨⟨#[0]⟩, .empty⟩
private def pqout : PQOutput := ⟨1, 0, 1, 2⟩
private def good : Value := ⟨[inp], [⟨1, .empty⟩], [inp], [pqout], some 0,
  some ⟨[rec0], [rec0]⟩⟩

#eval check "transparent-writer-mixed" (encode good).isOk
#eval check "transparent-writer-empty" (!(encode ⟨[], [], [], [], none, none⟩).isOk)
#eval check "transparent-writer-short-legacy" (!(encode {good with auth := some ⟨[], [rec0]⟩}).isOk)
#eval check "transparent-writer-short-pq" (!(encode {good with auth := some ⟨[rec0], []⟩}).isOk)
#eval check "transparent-writer-wrong-kind" (!(encode {good with auth := some ⟨[rec0,rec0], []⟩}).isOk)
#eval check "transparent-writer-extra-auth" (!(encode {good with auth := some ⟨[rec0,rec0], [rec0]⟩}).isOk)
#eval check "transparent-writer-missing-auth" (!(encode {good with auth := none}).isOk)
#eval check "transparent-writer-missing-lock" (!(encode {good with lockTime := none}).isOk)
#eval check "transparent-writer-surplus-lock" (!(encode {good with inputs := [], pqInputs := [], auth := none}).isOk)
#eval check "transparent-writer-surplus-auth" (!(encode {good with inputs := [], pqInputs := [], lockTime := none}).isOk)
#eval check "transparent-writer-empty-info" (!(encode {good with auth := some ⟨[⟨.empty,.empty⟩], [rec0]⟩}).isOk)
#eval check "transparent-writer-zero-extra" (!(encode {good with auth := some ⟨[⟨⟨#[0,1]⟩,.empty⟩], [rec0]⟩}).isOk)
#eval check "transparent-writer-unknown-info" (encode {good with auth := some ⟨[⟨⟨#[2,1]⟩,.empty⟩], [rec0]⟩}).isOk
#eval check "transparent-writer-i64-low" (encode {good with pqOutputs := [{pqout with value := -(2^63)}]}).isOk
#eval check "transparent-writer-i64-high" (encode {good with pqOutputs := [{pqout with value := 2^63-1}]}).isOk
#eval check "transparent-writer-i64-underflow" (!(encode {good with pqOutputs := [{pqout with value := -(2^63)-1}]}).isOk)
#eval check "transparent-writer-i64-overflow" (!(encode {good with outputs := [⟨2^63,.empty⟩]}).isOk)
#eval check "transparent-hash-width-short" ((Hash32.ofWireBytes (bytes 31)).isNone)
#eval check "transparent-hash-width-exact" ((Hash32.ofWireBytes (bytes 32)).isSome)
#eval check "transparent-hash-width-long" ((Hash32.ofWireBytes (bytes 33)).isNone)
#eval check "transparent-index-last" (wordIndex 4294967295 == some 0xffffffff)
#eval check "transparent-index-overflow" (wordIndex 4294967296 == none)

private def source : ByteArray := ⟨#[1,2,3,4,5]⟩
private def env : Envelope.View := ⟨⟨source,0,5⟩, ⟨0,0,0,0⟩, [], 0, [], 0, [], 5⟩
private def loc : Envelope.Located Span := ⟨0, ⟨⟨0,0⟩, ⟨1,3⟩⟩⟩
#eval check "transparent-callback-exact" (Envelope.runPayload env loc (fun c => .ok ((), {c with position := 3}))).isOk
#eval check "transparent-callback-overrun" (!(Envelope.runPayload env loc (fun c => .ok ((), {c with position := 4}))).isOk)
#eval check "transparent-callback-bytes" (!(Envelope.runPayload env loc (fun c => .ok ((), {c with bytes := bytes 5, position := 3}))).isOk)
#eval check "transparent-callback-bound" (!(Envelope.runPayload env loc (fun c => .ok ((), {c with limit := 4, position := 3}))).isOk)

private def owner : Owner := ⟨env, (0,loc), none, none⟩
private def site : Site := ⟨owner, .pq, 0, ⟨0,inp⟩, ⟨⟨0,1⟩,⟨1,1⟩⟩⟩
#eval check "transparent-supplied-kind-match" (agrees site ⟨.pq, inp.previousOutput⟩)
#eval check "transparent-supplied-kind-mismatch" (!(agrees site ⟨.legacy, inp.previousOutput⟩))
#eval check "transparent-supplied-outpoint-mismatch" (!(agrees site ⟨.pq, ⟨1,8⟩⟩))
#eval check "transparent-money-negative" (!(moneyRange (-1)))
#eval check "transparent-money-max" (moneyRange 2100000000000000)
#eval check "transparent-money-over" (!(moneyRange 2100000000000001))
#eval check "transparent-pq-null" (!(nonNull ⟨0,⟨⟨0,0xffffffff⟩,0⟩⟩))
#eval check "transparent-pq-nonnull" (nonNull ⟨0,inp⟩)

private def bundle : Owned :=
  ⟨owner, ⟨⟨[⟨0,inp⟩], [⟨1,⟨0,0⟩⟩, ⟨0,⟨0,0⟩⟩], [⟨0,inp⟩],
    [⟨0,pqout⟩, ⟨0,pqout⟩], some 0⟩,
    some ⟨[⟨⟨0,1⟩,⟨1,1⟩⟩], [⟨⟨0,1⟩,⟨1,1⟩⟩]⟩⟩⟩
#eval check "transparent-outputs-shared-ordinals" (((outputs bundle).map (·.ordinal)) == [0,1,2,3])
#eval check "transparent-outputs-local-indices" (((outputs bundle).map (·.index)) == [0,1,0,1])
#eval check "transparent-local-legacy-values" (!(localChecks {bundle with body.effects.outputs := [⟨-1,⟨0,0⟩⟩]}).legacyValues)
#eval check "transparent-local-pq-pair" (!(localChecks {bundle with body.effects.pqOutputs := [⟨0,{pqout with scheme := 2}⟩]}).pqCreation)
#eval check "transparent-local-pq-value" (!(localChecks {bundle with body.effects.pqOutputs := [⟨0,{pqout with value := -1}⟩]}).pqCreation)
#eval check "transparent-local-legacy-variant" (!(localChecks bundle).legacyVariants)
#eval check "transparent-local-pq-variant" (!(localChecks bundle).pqVariants)
private def coinbaseOwner : Owner := {owner with envelope.effects := [⟨0,⟨⟨1,0⟩,⟨0,0⟩⟩⟩]}
#eval check "transparent-local-coinbase-inputs" (!(localChecks {bundle with owner := coinbaseOwner}).coinbaseInputs)
#eval check "transparent-local-noncoinbase-inputs" ((localChecks bundle).coinbaseInputs)
end Tests.WireV7Transparent
