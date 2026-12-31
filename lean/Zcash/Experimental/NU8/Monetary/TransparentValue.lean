module

public import Zcash.Experimental.NU8.Acceptance.State

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary
open Zcash.Types

/-- Read the typed retained entries directly. Neither immaturity nor an
unsatisfied spending condition removes a retained asset. -/
def typedEntriesValue (entries : List (OutPoint × Coins.Coin)) : Int :=
  entries.foldl (fun total e => total + e.2.payload.value) 0

def typedCoinValue (s : Acceptance.State) : Int := typedEntriesValue s.entries

/-- Only source-ineligible physical outputs contribute to this loss. In
particular, PQ outputs never contribute and skipping does not renumber slots. -/
def skippedContribution (o : Coins.Payload) : Int := if Coins.Eligible o then 0 else o.value

def skippedPayloadValue (os : List Coins.Payload) : Int :=
  os.foldl (fun total o => total + skippedContribution o) 0

/-- Physical payloads with their original output ordinals, in source order. -/
def skippedSlots (f : Coins.Frame) : List (Coins.Payload × Nat) :=
  f.outputs.zipIdx.filter fun (o, _) => decide (¬ Coins.Eligible o)

/-- Lists of rows and output slots are traversed in wire order, preserving
the multiplicity of identical outputs. -/
def skippedOutputValue (rs : List Coins.Resolved) : Int :=
  rs.foldl (fun total r => r.frame.outputs.foldl (fun acc o => acc + skippedContribution o) total) 0

end Zcash.Experimental.NU8.Monetary
