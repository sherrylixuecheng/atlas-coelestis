import Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficient

/-!
# Tests for NP-16 · Coulomb coefficient

1. **Non-vacuity (witness)**: the volume-preserving scale `λ(α) = (1 + 3α²/5 + 2α³/35)^(-1/3)`
   is positive and keeps the volume `4πR₀³/3` for `|α| < 1/2`, so the hypothesis `hVol` holds.
2. **Known answer (undeformed drop)**: with `λ = 1`, `α = 0` the drop is the ball of radius `R₀`
   (`P₂` drops out and `0 < R₀` makes the origin an interior point).
3. **Known answer (coefficient value)**: for `R₀ = 1` the limit is `−(1/5)(16π²/15) = −16π²/75`.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficientTest

open MeasureTheory Set Real Filter
open scoped Topology

/-- Test 2: the undeformed drop is the ball. -/
example (R₀ : ℝ) : quadrupoleDrop R₀ 1 0 = Metric.ball 0 R₀ := by
  ext x
  simp [quadrupoleDrop, quadrupoleShape]

/-- The volume-preserving scale factor. -/
noncomputable def volumeScale (α : ℝ) : ℝ :=
  (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3) ^ (-(1 / 3 : ℝ))

theorem volumeFactor_pos (α : ℝ) (hα : |α| < 1 / 2) :
    0 < 1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3 := by
  have h3 : |α ^ 3| ≤ 1 / 8 := by
    rw [abs_pow]
    have : |α| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg α) hα.le 3
    linarith
  nlinarith [neg_abs_le (α ^ 3), sq_nonneg α]

/-- Test 1: the witness satisfies `hVol`. -/
theorem volumeScale_spec (R₀ α : ℝ) (hα : |α| < 1 / 2) : 0 < volumeScale α ∧
    axisymmetricVolume (quadrupoleShape R₀ (volumeScale α) α) = 4 * π / 3 * R₀ ^ 3 := by
  have hs := volumeFactor_pos α hα
  refine ⟨Real.rpow_pos_of_pos hs _, ?_⟩
  rw [axisymmetricVolume_quadrupoleShape]
  have hcube : volumeScale α ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3) = 1 := by
    have h1 : volumeScale α ^ 3 = (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3)⁻¹ := by
      rw [volumeScale, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h1, inv_mul_cancel₀ hs.ne']
  calc 4 * π / 3 * (R₀ * volumeScale α) ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3)
      = 4 * π / 3 * R₀ ^ 3 * (volumeScale α ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3)) := by
        ring
    _ = 4 * π / 3 * R₀ ^ 3 := by rw [hcube, mul_one]

/-- Test 3: the theorem applied to the incompressible family, `R₀ = 1`, with the reference
energy `16π²/15`. -/
example : Tendsto (fun α => (coulombSelfEnergy (quadrupoleDrop 1 (volumeScale α) α) -
      16 * π ^ 2 / 15) / α ^ 2) (𝓝[≠] 0) (𝓝 (-(16 * π ^ 2 / 75))) := by
  have h := bohrWheeler_quadrupole_coulomb_coefficient 1 one_pos volumeScale
    (fun α hα => volumeScale_spec 1 α hα)
  rw [coulombSelfEnergy_ball 1 one_pos] at h
  convert h using 2
  · simp
  · ring

end Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficientTest
