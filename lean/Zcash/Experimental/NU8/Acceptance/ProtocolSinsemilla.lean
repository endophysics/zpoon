module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Check
public import Zcash.Chain.Historical.BranchExec
public import Zcash.Validation.Historical.SinsemillaExchange

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

open Zcash.Primitives Zcash.Validation.Historical
open ShieldedState (ActionExchange)
open Zcash.Pools.Orchard.NoteTree

private structure Compression where
  level : Level
  left : Node
  right : Node
  output : Option Node
  derived : output = Sinsemilla.tree domain (sourceMessage (layer level) left right)

private def Compression.ofRequest (r : NoteTreeStaged.Request) : Compression where
  level := r.call.level
  left := r.call.left
  right := r.call.right
  output := (((ConcreteSinsemilla.exchange r).toOption.bind List.head?).bind (·.result))
  derived := by simp [ConcreteSinsemilla.exchange_eq,Except.toOption]

private def Compression.Matches (r : NoteTreeStaged.Request) (row : Compression) : Prop :=
  row.level = r.call.level ∧ row.left = r.call.left ∧ row.right = r.call.right

private def findCompression (r : NoteTreeStaged.Request) :
    List Compression → Option {row : Compression // row.Matches r}
  | [] => none
  | row :: rest =>
    if h : row.level = r.call.level ∧ row.left = r.call.left ∧ row.right = r.call.right then
      some ⟨row,h⟩
    else findCompression r rest

/-- Memoize only partial primitive values on the historical route. The
private rows are constructed by the local primitive, not by a provider or
successful append. Keep the recent levels/children of the two parents and
shared padding; neither block identity nor a previous reply is cached. -/
structure Memo where private mk ::
  private slots : Array (List Compression)

@[no_expose] def Memo.empty : Memo := ⟨Array.replicate depth []⟩

@[no_expose] def Memo.exchange (m : Memo) (r : NoteTreeStaged.Request) :
    Except NoteTreeStaged.Error (List NoteTreeStaged.Reply) × Memo :=
  let index := r.call.level.val
  match findCompression r (m.slots[index]?.getD []) with
  | some hit => (.ok [⟨r,hit.val.output⟩],m)
  | none =>
    let entry := Compression.ofRequest r
    (.ok [⟨r,entry.output⟩], ⟨m.slots.modify index (fun rows => entry :: rows.take 2)⟩)

theorem Memo.exchange_eq (m : Memo) (r : NoteTreeStaged.Request) :
    (m.exchange r).1 = ConcreteSinsemilla.exchange r := by
  unfold Memo.exchange
  dsimp only
  split
  · rename_i hit _
    obtain ⟨level,left,right⟩ := hit.property
    rw [ConcreteSinsemilla.exchange_eq,hit.val.derived,level,left,right]
  · simp [Compression.ofRequest,ConcreteSinsemilla.exchange_eq,Except.toOption]


abbrev ActionObserver (m : Type → Type) :=
  NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply) → m Unit

/-- The immutable staging request and computed reply flow to the observer;
there is no result channel from the observer into the tree. -/
def action [Monad m] (observe : ActionObserver m) : ActionExchange m := fun request => do
  let reply := ConcreteSinsemilla.exchange request
  observe request reply
  pure reply

/-- Replace only Action compression. In particular this preserves the
prepared job collection, including any local authorization gate. -/
def withLocalTree [Monad m] (b : Backend m) (observe : ActionObserver m := fun _ _ => pure ()) : Backend m :=
  {b with action := action observe}

@[simp] theorem preserved [Monad m] (b : Backend m) (observe : ActionObserver m) :
    (withLocalTree b observe).send = b.send ∧
    (withLocalTree b observe).header = b.header ∧
    (withLocalTree b observe).build = b.build ∧
    (withLocalTree b observe).collect = b.collect ∧
    (withLocalTree b observe).sapling = b.sapling ∧
    (withLocalTree b observe).treeJob = b.treeJob ∧
    (withLocalTree b observe).milestone = b.milestone ∧
    (withLocalTree b observe).compare = b.compare := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem action_id (observe : ActionObserver Id) :
    action (m := Id) observe = ConcreteSinsemilla.exchange := rfl

/-- No additional authorization calls or re-resolution. The pure and staged
endpoints enter the existing private issuance path with the same local gate. -/
def validate (sha : Sha256.Interpretation) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply) (r : Answers) :
    Except Failure (Ready q) :=
  validateGuarded (fun p => (RedPallas.inspect p r.shielded).result)
    sha pedersen Sinsemilla.tree build q header r

def backend [Monad m] (b : Backend m) (observeAction : ActionObserver m := fun _ _ => pure ())
    (observeRedPallas : List RedPallas.Observation → m Unit := fun _ => pure ()) : Backend m :=
  withLocalTree (RedPallas.withObserver observeRedPallas b) observeAction

/-- Local Action compression and mandatory per-site RedPallas inspection.
Sapling, aggregate proofs, header and the other exchanges are unchanged. -/
def validateM [Monad m] (b : Backend m) (q : Scope)
    (observeAction : ActionObserver m := fun _ _ => pure ())
    (observeRedPallas : List RedPallas.Observation → m Unit := fun _ => pure ()) :
    m (Except Failure (Ready q)) :=
  Acceptance.validateM (backend b observeAction observeRedPallas) q

theorem backend_commutes [Monad m] (b : Backend m) (observeAction : ActionObserver m)
    (observeRedPallas : List RedPallas.Observation → m Unit) :
    backend b observeAction observeRedPallas =
      RedPallas.withObserver observeRedPallas (withLocalTree b observeAction) := rfl

/-- Install the same exchange in the historical prefix, after authorizing the
original scope. The historical Script capture, compared appends, receipts
and bound job are all those of that same call to `authorize`. -/
def withHistoricalExchange [Monad m] (b : Zcash.Chain.Historical.Branch.Backend m)
    (send : ActionExchange m) : Zcash.Chain.Historical.Branch.Backend m :=
  {b with authorize := fun scope receipts => do
    let x ← b.authorize scope receipts
    return {x with note := send}}

def historicalBackend [Monad m] (b : Zcash.Chain.Historical.Branch.Backend m)
    (observe : ActionObserver m := fun _ _ => pure ()) : Zcash.Chain.Historical.Branch.Backend m :=
  withHistoricalExchange b (action observe)

end Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
