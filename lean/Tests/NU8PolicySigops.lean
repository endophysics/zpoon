module

public import Zcash.Experimental.NU8.Policy.SigopsProofs

public section

namespace Tests.NU8PolicySigops

open Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8.Authorization.PQ

-- A checking opcode inside pushed data is not an opcode; a real opcode in
-- a conditional body is still a static occurrence.
example : count .legacy ⟨#[1, 172, 172]⟩ = 1 := by decide
example : VM.checks ⟨#[1, 186, 0, 99, 186, 104]⟩ = 1 := by decide
example : VM.budget 7811 = 0 := by decide
example : VM.budget 7812 = 1 := by decide
example : VM.budget 7813 = 1 := by decide
example : VM.budget (20 * 7812 - 1) = 19 := by decide
example : VM.budget (20 * 7812) = 20 := by decide
example : VM.budget (21 * 7812) = 20 := by decide

end Tests.NU8PolicySigops
