module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Validation.Historical.ConcretePedersen

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolPedersen

open Zcash.Validation.Historical
open ShieldedState (SaplingExchange)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)

abbrev Observer (m : Type → Type) :=
  SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply) → m Unit

/-- The observer receives the immutable request and local answer. Only this
computation can supply the answer to the bound staged continuation. -/
def sapling [Monad m] (observe : Observer m) : SaplingExchange m := fun request => do
  let reply := ConcretePedersen.exchange request
  observe request reply
  pure reply

/-- Replace only the Sapling exchange, after any other backend is selected. -/
def withLocalTree [Monad m] (b : Backend m) (observe : Observer m := fun _ _ => pure ()) : Backend m :=
  {b with sapling := sapling observe}

@[simp] theorem preserved [Monad m] (b : Backend m) (observe : Observer m) :
    (withLocalTree b observe).send = b.send ∧
    (withLocalTree b observe).header = b.header ∧
    (withLocalTree b observe).build = b.build ∧
    (withLocalTree b observe).collect = b.collect ∧
    (withLocalTree b observe).action = b.action ∧
    (withLocalTree b observe).treeJob = b.treeJob ∧
    (withLocalTree b observe).milestone = b.milestone ∧
    (withLocalTree b observe).compare = b.compare := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem sapling_id (observe : Observer Id) :
    sapling (m := Id) observe = ConcretePedersen.exchange := rfl

-- The profile is configuration, not a purported root for the current parent.
-- Keep the existing unsupported-domain category for malformed/closed scopes.
def withProfile [Monad m] (q : Scope) (run : m (Except Failure α)) : m (Except Failure α) :=
  if ConcretePedersen.checkProfile q.before.profile then run
  else if Supported q then pure (.error (.provider "Sapling profile"))
  else pure (.error (domainFailure q))

/-- The pure endpoint computes the same protocol tree using normal private
issuance. It does not interpret any compression or whole-append receipt. -/
def validate (sha : Zcash.Primitives.Sha256.Interpretation) (sinsemilla : Sinsemilla)
    (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply) (r : Answers) :
    Except Failure (Ready q) :=
  withProfile (m := Id) q (Acceptance.validate sha tree sinsemilla build q header r)

def validateM [Monad m] (b : Backend m) (q : Scope)
    (observe : Observer m := fun _ _ => pure ()) : m (Except Failure (Ready q)) :=
  withProfile q (Acceptance.validateM (withLocalTree b observe) q)

theorem action_commutes [Monad m] (b : Backend m) (s : Observer m) (a : ProtocolSinsemilla.ActionObserver m) :
    withLocalTree (ProtocolSinsemilla.withLocalTree b a) s =
      ProtocolSinsemilla.withLocalTree (withLocalTree b s) a := rfl

theorem redpallas_commutes [Monad m] (b : Backend m) (s : Observer m)
    (log : List RedPallas.Observation → m Unit) :
    withLocalTree (RedPallas.withObserver log b) s = RedPallas.withObserver log (withLocalTree b s) := rfl

theorem redjubjub_commutes [Monad m] (b : Backend m) (s : Observer m)
    (log : List RedJubjub.Observation → m Unit) :
    withLocalTree (RedJubjub.withObserver log b) s = RedJubjub.withObserver log (withLocalTree b s) := rfl

end Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
