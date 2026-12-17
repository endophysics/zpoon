module

public import Tests.WireV1BlockFixtures

@[expose] public section

namespace Tests.WireLegacyFixtures

open Tests.WireV1BlockFixtures

/-- Independently fixed, empty effective-V2 transaction: raw unflagged version
2, no transparent fields, zero lock time, and no JoinSplit authorization. -/
def effectiveV2Empty : ByteArray :=
  ⟨#[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- A raw-zero word has no legacy body interpretation. -/
def rawZero : ByteArray := ⟨#[0, 0, 0, 0]⟩

/-- A flagged legacy-looking word is never a pre-Overwinter body. -/
def flaggedRawOne : ByteArray := ⟨#[1, 0, 0, 0x80]⟩

/-- Original V1 fixture bytes, retained separately to make conservative all-V1
comparison explicit. -/
def allV1Payload : ByteArray := payload

/-- V1, effective V2, then V1: the framing boundary must use the selected
body's true consumed extent, not a normalized transaction version. -/
def mixedPayload : ByteArray := header ++ ⟨#[3]⟩ ++ first ++ effectiveV2Empty ++ second

def zeroCountPayload : ByteArray := header ++ ⟨#[0]⟩

def rawZeroAtLaterIndex : ByteArray := header ++ ⟨#[2]⟩ ++ first ++ rawZero

def flaggedAtLaterIndex : ByteArray := header ++ ⟨#[2]⟩ ++ first ++ flaggedRawOne

/-- A nonminimal-by-policy but grammar-valid multi-byte CompactSize count. -/
def twoHundredFiftyThreeV1 : ByteArray :=
  header ++ ⟨#[0xfd, 0xfd, 0]⟩ ++
    (List.replicate 253 minimal).foldl (· ++ ·) ByteArray.empty

end Tests.WireLegacyFixtures
