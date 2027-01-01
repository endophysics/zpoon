import CompElliptic.Curves.PastaOrder

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Curves.Pasta

namespace Tests.PastaOrder

-- Doubling (-1, 2) has slope 3/4 and gives (41/16, -299/64).
private def pallasDouble : SWPoint Pallas.curve := ⟨41 / 16, -299 / 64, .inl (by decide +kernel)⟩

private def vestaDouble : SWPoint Vesta.curve := ⟨41 / 16, -299 / 64, .inl (by decide +kernel)⟩

example : (2 : Nat) • Pallas.Gpt = pallasDouble := by decide +kernel

example : (2 : Nat) • Vesta.Gpt = vestaDouble := by decide +kernel

-- A wrong ordinate (even when it gives another valid point) is rejected by
-- the same decision procedure used for the order witnesses.
example : decide ((2 : Nat) • Pallas.Gpt = -pallasDouble) = false := by decide +kernel

example : decide ((2 : Nat) • Vesta.Gpt = -vestaDouble) = false := by decide +kernel

end Tests.PastaOrder
