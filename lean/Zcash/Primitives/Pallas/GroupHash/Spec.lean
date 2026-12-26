module

public import Zcash.Primitives.Blake2b512.Spec

@[expose] public section

/-! Protocol inputs only. The byte specification needs neither the curve port
    nor an executable hasher or a table of expected points. -/
namespace Zcash.Primitives.Pallas.GroupHash.Input

abbrev octets (s : String) := s.toUTF8.data.toList

def dst (d : List UInt8) := d ++ octets "-pallas_XMD:BLAKE2b_SSWU_RO_"

def tag (d : List UInt8) := dst d ++ [UInt8.ofNat (dst d).length]

def initial (d m : List UInt8) := List.replicate 128 0 ++ m ++ [0, 128] ++ [0] ++ tag d

/-- The actual suite tag and first message must fit their respective counters. -/
def Fits (d m : List UInt8) : Prop := (dst d).length ≤ 255 ∧ (initial d m).length < 2 ^ 128

/-- Message bytes, not digest outputs. Both preceding digests are arbitrary. -/
structure Frames (d m : List UInt8) (b₀ b₁ : Blake2b512.Digest) (first second third : List UInt8) : Prop where
  zero : first = initial d m
  one : second = b₀.val.data.toList ++ [1] ++ tag d
  two : third = List.zipWith (· ^^^ ·) b₀.val.data.toList b₁.val.data.toList ++ [2] ++ tag d

/-- Prescribed calls, independently of any coordinates or table lookups. -/
inductive Registered : List UInt8 → List UInt8 → Prop
  | value : Registered (octets "z.cash:Orchard-cv") (octets "v")
  | randomness : Registered (octets "z.cash:Orchard-cv") (octets "r")
  | spend : Registered (octets "z.cash:Orchard") (octets "G")
  | k : Registered (octets "z.cash:Orchard") (octets "K")
  | noteR : Registered (octets "z.cash:Orchard-NoteCommit-r") []
  | ivkR : Registered (octets "z.cash:Orchard-CommitIvk-r") []
  | merkle : Registered (octets "z.cash:SinsemillaQ") (octets "z.cash:Orchard-MerkleCRH")
  | note : Registered (octets "z.cash:SinsemillaQ") (octets "z.cash:Orchard-NoteCommit-M")
  | ivk : Registered (octets "z.cash:SinsemillaQ") (octets "z.cash:Orchard-CommitIvk-M")
  | chunk (j : Fin 1024) : Registered (octets "z.cash:SinsemillaS")
      ((List.range 4).map fun i => (j.val / 256^i).toUInt8)

end Zcash.Primitives.Pallas.GroupHash.Input
