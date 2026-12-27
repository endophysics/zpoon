module

import Zcash.Runtime.NU8PedersenPublication
meta import Zcash.Runtime.NU8PedersenPublication

open Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Runtime

example {m p q out} (checked : NU8PedersenPublication.Checked p q out)
    (prior : Fidelity (ProtocolPedersen.meaning (NU8PedersenPublication.meaning m)) q.before)
    (other : ∀ a : NU8RedJubjub.Admitted q out, NU8RedJubjub.Modes p a → NU8PedersenPublication.Residual m a) :
    ProtocolPedersen.Installed (NU8PedersenPublication.meaning m) q out.after :=
  checked.installed prior other

example {old p traces memo book budget key out} (sapling : p.localPedersen = true)
    (action : p.localSinsemilla = true) (jubjub : p.localRedJubjub = true)
    (ran : Returned (publishM (NU8RedJubjub.productionValidators old p traces memo book budget) book key) out)
    (success : out.status = .published) :
    ∃ tip base next, winner book = some tip ∧ key = ticket book tip ∧ Matches out.book.current.active tip.path ∧
      Replayed (@install) (fun c x ok => NU8PedersenPublication.PublishedEdge p
        (NU8RedJubjub.productionValidators old p traces memo book budget) c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨tip,base,next,_,best,owner,_,fresh,_,matched,_⟩ :=
    NU8PedersenPublication.publication_checked sapling action jubjub executed success
  exact ⟨tip,base,next,best,owner,matched,fresh⟩
