import Coelestis.CriticalPhenomena.BerlinKacHighTemperature

/-!
# Tests for CP-19 · Berlin–Kac thermodynamic limit in the high-temperature phase

* Known answers: the Fourier torus with side 3 in two dimensions has 9 modes; the continuum
  symbol at the zone corner `x = 1/2` in one dimension is `2`; for the flat symbol `g = 0`
  the limiting saddle functional is `β u - log u`; the CP-54 Gaussian action of a flat
  two-site spectrum at `β = 1`, `m = 1` is `1 + log (2π)`.
* Non-vacuity: in three dimensions at `β = 1/7 = 1/(1 + 2·3)` the limiting spherical
  equation has a positive root, so the hypotheses of `berlinKac_torus_freeEnergy_limit`
  hold together and its conclusion is available.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open MeasureTheory Filter Real
open scoped Topology

/-- Known answer: `(L + 1)^d` Fourier modes. -/
example : Fintype.card (Fin 2 → Fin (2 + 1)) = 9 := by
  rw [bk_card_torus]; norm_num

/-- Known answer: the continuum symbol at the zone corner is `1 - cos π = 2`. -/
example : bkCubeGap (fun _ : Fin 1 => (1 / 2 : ℝ)) = 2 := by
  simp only [bkCubeGap, Finset.univ_unique, Finset.sum_singleton]
  rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]
  norm_num

/-- Known answer: for the flat symbol the limiting functional is `β u - log u`. -/
example (d : ℕ) (β u : ℝ) :
    berlinKacLimitAction (volume.restrict (bkCube d)) (fun _ => (0 : ℝ)) β u =
      β * u - Real.log u := by
  simp only [berlinKacLimitAction, add_zero]
  rw [bk_cube_integral_const]

/-- Known answer: the Gaussian action for two flat modes at `β = 1`, `m = 1` is
`z N / 2 + N log (2π) / 2 = 1 + log (2π)`. -/
example : berlinKacGaussianAction (fun _ : Fin 2 => -((1 : ℝ) * 0)) (1 * 1) =
    1 + Real.log (2 * π) := by
  rw [berlinKac_gaussianAction_scaled (fun _ => (0 : ℝ)) 1 1 one_pos (fun _ => by norm_num)]
  simp [berlinKacSaddleAction]

/-- Non-vacuity: at `d = 3`, `β = 1/7` the uncondensed hypothesis is satisfiable. -/
example : ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = 1 / 7 := by
  obtain ⟨ms, h1, h2, -⟩ := berlinKac_torus_freeEnergy_highTemp 3 (by norm_num) (1 / 7)
    (by norm_num) (by norm_num)
  exact ⟨ms, one_pos.trans_le h1, h2⟩

/-- The conclusion is available in three dimensions at `β = 1/7`. -/
example : ∃ ms : ℝ, 0 < ms ∧
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin 3 → Fin (L + 1) => -((1 / 7 : ℝ) * berlinKacTorusGap 3 L k))) +
          (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin 3 → Fin (L + 1)))) /
          (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacLimitAction (volume.restrict (bkCube 3)) bkCubeGap (1 / 7) ms / 2 +
          Real.log (2 * π / (1 / 7)) / 2)) := by
  obtain ⟨ms, h1, -, h3⟩ := berlinKac_torus_freeEnergy_highTemp 3 (by norm_num) (1 / 7)
    (by norm_num) (by norm_num)
  exact ⟨ms, one_pos.trans_le h1, h3⟩

end Coelestis.CriticalPhenomena.Test
