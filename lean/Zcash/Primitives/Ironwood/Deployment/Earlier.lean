import Zcash.Primitives.Ironwood.PostNu63
import Zcash.Primitives.Ironwood.Deployment.EarlierCapture

/-! The proof-independent capture compares all three native keys. The printed
constraint system and domain are byte-identical across the revisions, as are the
reader geometry, permutation delta and entire public parameter serialization.
The fixed and permutation commitments are revision-specific. No proof, count,
or public instance from a verification request participates in this selection. -/
namespace Zcash.Primitives.Ironwood.Deployment.Earlier

open Zcash.Snark CompElliptic.Curves.Pasta EarlierCapture

local instance : Inhabited VestaG := ⟨0⟩

private def header : String := (postNu63.description.take headerLength).toString

private def fieldDebug (x : Nat) : String :=
  let digits := Nat.toDigits 16 x
  "0x" ++ String.ofList (List.replicate (64 - digits.length) '0' ++ digits)

private def pointVector (xs : List VestaG) : String :=
  "[" ++ String.intercalate ", " (xs.map fun p =>
    "(" ++ fieldDebug p.x.val ++ ", " ++ fieldDebug p.y.val ++ ")") ++ "]"

private def parameters (fixed permutation : List VestaG) : Parameters :=
  { postNu63 with
    vk := { postNu63.vk with
      fixedCommitment := fun i => fixed.getD i 0
      permutationCommonCommitment := fun i => permutation.getD i.val 0 }
    description := header ++ ", fixed_commitments: " ++ pointVector fixed ++
      ", permutation: VerifyingKey { commitments: " ++ pointVector permutation ++ " } }" }

/-- Deterministic interoperability only; this key has no knowledge-soundness claim. -/
def insecurePreNu62 : Parameters :=
  parameters insecurePreNu6_2Fixed insecurePreNu6_2Permutation

/-- Deterministic verification leaves the NU6.2 extraction and setup premises separate. -/
def fixedPostNu62 : Parameters :=
  parameters fixedPostNu6_2Fixed fixedPostNu6_2Permutation

end Zcash.Primitives.Ironwood.Deployment.Earlier
