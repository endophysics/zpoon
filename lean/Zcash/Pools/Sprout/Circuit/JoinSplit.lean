module

public import Zcash.Pools.Sprout.Circuit.JoinSplitInput
public import Zcash.Pools.Sprout.Circuit.Note
public import Zcash.Pools.Sprout.Circuit.PathCore
public import Zcash.Pools.Sprout.Circuit.JoinSplitPorts

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Types Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

def oldProgram (source : Source) (slot : Slot) (hSig anchor : Vector Bit 256) : Program OldPorts := do
  let value ← valueProgram (source.read 0 fun d => (d.2.old slot).note.value)
  let secret ← allocBits (secretWord (source.read 0 fun d => (d.2.old slot).secret))
  let rho ← allocBits (hashWord (source.read 0 fun d => (d.2.old slot).note.rho))
  let trapdoor ← allocBits (hashWord (source.read 0 fun d => (d.2.old slot).note.trapdoor))
  let address ← addressProgram secret
  let nullifier ← nullifierProgram secret rho
  let mac ← macProgram (slot != 0) secret hSig
  let leaf ← commitmentProgram address (valueMSB value) rho trapdoor
  let path ← pathProgram anchor leaf (valueLC value)
    (fun level => hashWord (source.read 0 fun d => (d.2.old slot).path.siblings.get level))
    (fun level => source.read false fun d => (d.2.old slot).path.position.val.testBit level.val)
    (source.read false fun d => (d.2.old slot).enforcePath)
  return ⟨value, secret, rho, trapdoor, address, nullifier, mac, path⟩

def newProgram (source : Source) (slot : Slot) (phi : Vector Bit 252)
    (hSig : Vector Bit 256) : Program NewPorts := do
  let value ← valueProgram (source.read 0 fun d => (d.2.new slot).value)
  let rho ← rhoProgram (slot != 0) phi hSig
  let address ← allocBits (hashWord (source.read 0 fun d => (d.2.new slot).addressKey))
  let trapdoor ← allocBits (hashWord (source.read 0 fun d => (d.2.new slot).trapdoor))
  let commitment ← commitmentProgram address (valueMSB value) rho trapdoor
  return ⟨value, address, rho, trapdoor, commitment⟩

def sourceSum (source : Source) : UInt64 :=
  source.read 0 fun d => d.1.vpubOld + (d.2.old 0).note.value + (d.2.old 1).note.value

/-- Transliteration of the selected archived `sprout::JoinSplit::synthesize`
    before public packing, with two input and two output slots. -/
def core (source : Source) : Program Layout := do
  let header ← headerProgram source
  let old0 ← oldProgram source 0 header.hSig header.anchor
  let old1 ← oldProgram source 1 header.hSig header.anchor
  let total ← balanceBoundProgram header.vpubOld old0.value old1.value (sourceSum source)
  let new0 ← newProgram source 0 header.phi header.hSig
  let new1 ← newProgram source 1 header.phi header.hSig
  balanceProgram header.vpubOld old0.value old1.value header.vpubNew new0.value new1.value
  return ⟨header.vpubOld, header.vpubNew, header.anchor, header.hSig, header.phi,
    #v[old0, old1], total, #v[new0, new1]⟩

/-- The phase-2 recorder appends density rows after Bellman's public
    multipacking. No QAP evaluation padding is added here. -/
def program (source : Source) : Program Layout := do
  let layout ← core source
  packRows ((publicWires layout).map Bit.lc) (List.range 9)
  densityRows (List.range 10)
  return layout

/-- Witness producer from original fields and an independent semantic
    witness. SHA, path selection and arithmetic scratch wires are generated
    by the same allocation schedule that generates the rows. In particular
    zero-valued old slots retain the supplied enforcement flag. -/
def produce (p : PublicInputs) (w : Witness) : Assignment :=
  ((program (some (p, w))).run Build.empty).2.assignment

end Zcash.Pools.Sprout.Circuit.JoinSplit
