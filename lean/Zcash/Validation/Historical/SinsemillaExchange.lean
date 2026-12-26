module

public import Zcash.Primitives.Sinsemilla.Concrete
public import Zcash.Validation.Historical.NoteTreeStaged

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteSinsemilla

open Zcash.Pools.Orchard.NoteTree Zcash.Primitives.Sinsemilla
open Zcash.Primitives.Pallas.Generators (S merkleQ)
open NoteTreeStaged (Request Reply Truthful)

/-- `checkRequest` and `checkReply` remain the staging boundary. Use the
bounded 520-bit representation directly, not the native wire or a supplied
root. In particular a mathematical exception is a successful singleton. -/
def exchange (request : Request) : Except NoteTreeStaged.Error (List Reply) :=
  let call := request.call
  let bits := packedBits call.level call.left call.right
  .ok [⟨request, (fold S merkleQ (chunks bits)).map Zcash.Pools.Orchard.Statement.Point.extract⟩]

theorem exchange_eq (request : Request) : exchange request = .ok [⟨request,
    tree domain (sourceMessage (layer request.call.level) request.call.left request.call.right)⟩] := by
  rw [tree_readback]
  rfl

theorem truthful : Truthful tree exchange := by
  intro request replies sent reply member _
  rw [exchange_eq] at sent
  cases sent
  obtain rfl := List.mem_singleton.mp member
  rfl

end Zcash.Validation.Historical.ConcreteSinsemilla
