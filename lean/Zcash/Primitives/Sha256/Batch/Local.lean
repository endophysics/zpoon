module

public import Zcash.Primitives.Sha256.Batch.Exec
public import Zcash.Primitives.Sha256.Exec

@[expose] public section

namespace Zcash.Primitives.Sha256.Batch

/-- The existing single/double schedules own preflight, stage transitions and
indices. This endpoint computes exactly one raw digest for each request. -/
def localExchange (requests : List Request) : List Reply :=
  requests.map fun request => ⟨request, (hash request.input).val⟩

/-- The transport may refuse a batch or record it, never choose the replies.
The token lets the recorder reuse the exact envelope checked before hashing. -/
def localExchangeM [Monad m] {α : Type} (preflight : List Request → m α)
    (record : α → List Reply → m Unit) (requests : List Request) : m (List Reply) := do
  let token ← preflight requests
  let replies := localExchange requests
  record token replies
  return replies

end Zcash.Primitives.Sha256.Batch
