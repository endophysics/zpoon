-- Scratch-only material readback, not imported by the verifier.
import Zcash.Primitives.Ironwood.Selected

open Zcash Zcash.Snark Zcash.Primitives.Ironwood

private def appendPoint (buf : ByteArray) (p : VestaG) : ByteArray :=
  buf ++ ⟨(CompElliptic.toBytes p).toArray⟩

private def capture (root : System.FilePath) (revision : String) (p : Parameters) : IO Unit := do
  let dir := root / revision
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "description.txt") p.description
  unless decide (Describes p.description p.vk p.vk) do
    throw (IO.userError s!"{revision}: pinned description does not structurally describe the executed key")
  let mut monomial := ByteArray.empty
  for i in [:4] do
    monomial := monomial.push (UInt8.ofNat (p.urs.k / 256 ^ i))
  for i in List.finRange (2 ^ p.urs.k) do
    monomial := appendPoint monomial (p.urs.g i)
  IO.FS.writeBinFile (dir / "k-monomial.bin") monomial
  let blind := p.commit []
  unless blind = p.urs.w do
    throw (IO.userError "incorrect instance blind")
  let mut lagrange := ByteArray.empty
  for i in [:10] do
    lagrange := appendPoint lagrange (p.commit (List.replicate i 0 ++ [1]) - blind)
  IO.FS.writeBinFile (dir / "lagrange-prefix.bin") lagrange
  IO.FS.writeBinFile (dir / "wu.bin") (appendPoint (appendPoint ByteArray.empty p.urs.w) p.urs.u)
  let columns := p.vk.permutationChunks.flatten.map Prod.fst
  unless decide (p.vk.permutationChunks = columns.zipIdx.toChunks p.vk.chunkLen) do
    throw (IO.userError "the permutation partition or common-evaluation indices differ")
  let geometry := [p.vk.blindingFactors, p.vk.chunkLen, p.circuit.numQuotientPieces,
    p.circuit.numPermutationSets, p.circuit.numPermutationColumns, p.numPointSets]
  IO.FS.writeFile (dir / "geometry.txt") (String.intercalate " " (geometry.map toString))
  IO.FS.writeBinFile (dir / "delta.bin") ⟨(scalarRepr p.vk.delta).toArray⟩
  IO.FS.writeBinFile (dir / "transcript.bin") ⟨(scalarRepr (keyDigest p.description)).toArray⟩

def main : List String → IO Unit
  | [dir] => do
    capture dir "InsecurePreNu6_2" (Selected.parameters .insecurePreNu62)
    capture dir "FixedPostNu6_2" (Selected.parameters .fixedPostNu62)
    capture dir "PostNu6_3" (Selected.parameters .postNu63)
  | _ => throw (IO.userError "supply an existing output directory")
