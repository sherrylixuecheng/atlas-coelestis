import Coelestis.SolidState.RhombohedralHexagonalCell

/-!
# Checks of the rhombohedral cell in hexagonal R coordinates (SS-35)

Known answers: the three primitive rhombohedral vectors map to the scaled
hexagonal coordinates (2,1,1), (−1,1,1) and (−1,−2,1). The range theorem is
applied to a centred point and to a point off the R grid, and the Gram identity
is evaluated at the first basis vector with `A = C = 1` (squared length 4).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

example : rhombohedralHexReindex (1, 0, 0) = (2, 1, 1) ∧
    rhombohedralHexReindex (0, 1, 0) = (-1, 1, 1) ∧
    rhombohedralHexReindex (0, 0, 1) = (-1, -2, 1) := by
  decide

/-- The congruence criterion accepts (2,1,1): `3 ∣ 3` and `3 ∣ 0`. -/
example : (2, 1, 1) ∈ Set.range rhombohedralHexReindex :=
  (rhombohedral_hex_range 2 1 1).2 ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

example : (1, 0, 0) ∉ Set.range rhombohedralHexReindex := by
  rw [rhombohedral_hex_range]
  norm_num

/-- At `(a, b, c) = (1, 0, 0)`, `A = C = 1`: both sides equal 4. -/
example : (1 : ℝ) * ((2 * 1 - 0 - 0) ^ 2 - (2 * 1 - 0 - 0) * (1 + 0 - 2 * 0) +
      (1 + 0 - 2 * 0) ^ 2) + 1 * (1 + 0 + 0) ^ 2 = 4 := by
  have hgram := rhombohedral_hex_gram 1 1 1 0 0
  simp only at hgram
  exact hgram.trans (by norm_num)

end Coelestis.SolidState
