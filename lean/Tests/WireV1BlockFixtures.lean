module

public import Zcash.Encoding.Fields.CompositionSpec

@[expose] public section

namespace Tests.WireV1BlockFixtures

open Zcash.Encoding.Fields (Span)

/-- (48, 5) solution representation, without PoW or a Merkle claim. Bytes are
specified independently of the production writer. -/
def header : ByteArray :=
  ⟨#[5, 0, 0, 0]⟩ ++
  ⟨#[0x11] ++ Array.replicate 30 0 ++ #[0x91]⟩ ++
  ⟨#[0x22] ++ Array.replicate 30 0 ++ #[0x92]⟩ ++
  ⟨#[0x33] ++ Array.replicate 30 0 ++ #[0x93]⟩ ++
  ⟨#[0x78, 0x56, 0x34, 0x12, 0xff, 0xff, 0x07, 0x20]⟩ ++
  ⟨#[0x44] ++ Array.replicate 30 0 ++ #[0x94, 36]⟩ ++
  ⟨#[0xaa] ++ Array.replicate 34 0x73 ++ #[0xbb]⟩

def first : ByteArray :=
  ⟨#[1, 0, 0, 0, 1, 0x11] ++ Array.replicate 31 0⟩ ++
  ⟨#[4, 3, 2, 1, 2, 0xa1, 0xa2, 0x21, 0x43, 0x65, 0x87, 1,
    5, 0, 0, 0, 0, 0, 0, 0, 2, 0x51, 0xac, 0x78, 0x56, 0x34, 0x12]⟩

def second : ByteArray :=
  ⟨#[1, 0, 0, 0, 1, 0x22] ++ Array.replicate 31 0⟩ ++
  ⟨#[9, 8, 7, 6, 1, 0xb1, 0x11, 0x22, 0x33, 0x44, 1,
    0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 4, 0x52, 0x53, 0x54, 0xae,
    0x10, 0x32, 0x54, 0x76]⟩

def payload : ByteArray := header ++ ⟨#[2]⟩ ++ first ++ second

def minimal : ByteArray := ⟨#[1, 0, 0, 0, 0, 0, 9, 0, 0, 0]⟩

def expectedTransactionSpans : List Span := [⟨178, 242⟩, ⟨242, 307⟩]
def expectedInputSpans : List (List Span) := [[⟨220, 222⟩], [⟨284, 285⟩]]
def expectedOutputSpans : List (List Span) := [[⟨236, 238⟩], [⟨299, 303⟩]]

end Tests.WireV1BlockFixtures
