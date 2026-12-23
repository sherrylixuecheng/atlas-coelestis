import Coelestis.QuantumFieldTheory.AffineDysonOrdering
namespace Coelestis.QuantumFieldTheory
open scoped Interval Quaternion
example (A : ℝ) :
    (∫ s in (0 : ℝ)..1, (A + s • (0 : ℝ)) *
      (∫ u in (0 : ℝ)..s, A + u • (0 : ℝ))) =
      (1 / 2 : ℝ) • (A*A) := by
  rw [affine_dyson_second]
  simp

/-- Commuting non-zero slope: `A = 2`, `B = 3` in `ℝ` gives `2 + 1 + 2 + 9/8 = 49/8`. -/
example : (∫ s in (0 : ℝ)..1, ((2 : ℝ) + s • (3 : ℝ)) *
    (∫ u in (0 : ℝ)..s, (2 : ℝ) + u • (3 : ℝ))) = 49 / 8 := by
  rw [affine_dyson_second]
  norm_num

/-- Non-commuting generators in the quaternions: `A = i`, `B = j` (`ij = k = −ji`). Known answer:
`½(−1) + ⅙k − ⅓k + ⅛(−1) = −5/8 − k/6`; the ordering term `(1/12)(BA − AB) = −k/6` is visible. -/
example : (∫ s in (0 : ℝ)..1, ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + s • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) *
    (∫ u in (0 : ℝ)..s, (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + u • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]))) =
    (⟨-5 / 8, 0, 0, -1 / 6⟩ : ℍ[ℝ]) := by
  rw [affine_dyson_second]
  ext <;> simp <;> norm_num

end Coelestis.QuantumFieldTheory
