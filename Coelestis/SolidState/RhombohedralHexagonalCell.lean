import Mathlib

/-!
# SS-11 · Rhombohedral primitive cell and hexagonal R centering

Use hexagonal coordinates multiplied by three. The three primitive
rhombohedral basis vectors have scaled coordinates (2,1,1), (−1,1,1)
and (−1,−2,1). Their integer span is exactly the hexagonal R-centered
grid given by two congruences modulo three. The hexagonal metric gives
equal squared lengths and equal off-diagonal inner products. This
establishes this cell equivalence without the full Bravais classification.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Threefold-scaled hexagonal coordinates of a primitive rhombohedral cell. -/
def rhombohedralHexReindex (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (2 * p.1 - p.2.1 - p.2.2, p.1 + p.2.1 - 2 * p.2.2, p.1 + p.2.1 + p.2.2)
/-- The primitive basis generates exactly the hexagonal R-centered grid. -/
theorem rhombohedral_hex_range (x y z : ℤ) :
    (x, y, z) ∈ Set.range rhombohedralHexReindex ↔ 3 ∣ x + z ∧ 3 ∣ z - y := by
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have hz := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    simp [rhombohedralHexReindex] at hx hy hz
    exact ⟨⟨a, by linarith⟩, ⟨c, by linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    refine ⟨(a, z - a - c, c), ?_⟩
    apply Prod.ext
    · dsimp [rhombohedralHexReindex]
      linarith
    · apply Prod.ext <;> dsimp [rhombohedralHexReindex] <;> linarith

/-- Substitution into the basal 120-degree metric gives a rhombohedral Gram form. -/
theorem rhombohedral_hex_gram (A C a b c : ℝ) :
    let x := 2 * a - b - c
    let y := a + b - 2 * c
    let z := a + b + c
    A * (x ^ 2 - x * y + y ^ 2) + C * z ^ 2 =
      (3 * A + C) * (a ^ 2 + b ^ 2 + c ^ 2) + (2 * C - 3 * A) * (a*b + a*c + b*c) := by
  dsimp
  ring

end Coelestis.SolidState
