module

public import Zcash.Transaction.Digest.V7.Source
public import Zcash.Transaction.V7.Transparent.Writer
public import Zcash.Transaction.V7.Shielded.Writer
public import Zcash.Transaction.V7.Envelope.Writer

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Encoding.Fields

/-- Re-encode the decomposed values, not the original payload span. -/
def appendEffect (out : ByteArray) : Effect → ByteArray
  | .transparent x => Transparent.appendEffects out
      ⟨x.inputs, x.outputs, x.pqInputs, x.pqOutputs, x.lockTime, none⟩
  | .coinbase x =>
      let out := appendLE out 4 x.height
      let out := appendLE out 8 x.subsidy.toNat
      let out := appendCounted out Coinbase.appendDeposit x.deposits
      let out := appendVarBytes out x.minerData
      let out := appendCounted out Coinbase.appendSignal x.signals
      x.pollDigest.elim out (fun digest => out ++ digest)
  | .sapling spends outputs =>
      appendCounted (appendCounted out Zcash.Pools.Sapling.WireV5.Spend.append spends)
        Zcash.Pools.Sapling.WireV5.Output.append outputs
  | .protocol _ actions flags =>
      appendLE (appendCounted out Zcash.Pools.Orchard.WireV5.Action.append actions) 1 flags.toNat

def appendAuthorization (out : ByteArray) : Authorization → ByteArray
  | .transparent x => Transparent.appendAuth out x
  | .sapling x => Shielded.Sapling.appendAuth out x
  | .protocol _ x => Shielded.Protocol.appendAuth out x

/-- Encode only the decomposed fields. No original cursor or source buffer is
available to this function. -/
def Fields.reassemble (f : Fields) : ByteArray :=
  Envelope.append .empty ⟨f.effects.header, f.effects.deltas,
    f.effects.bundles.map (fun x => ⟨x.key, appendEffect .empty x.body⟩),
    f.auths.map (fun x => ⟨x.key, appendAuthorization .empty x.body⟩)⟩

end Zcash.Transaction.Digest.V7
