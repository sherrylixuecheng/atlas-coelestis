import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Annular elastic energy of a straight edge dislocation (EA-37)

Use the classical polar stress with Burgers vector along the x-axis in an
infinite isotropic solid under plane strain. With C = μ b/(2π(1−ν)), its in-plane
components are σrr = σθθ = −C sin θ/r and σrθ = C cos θ/r. The plane-strain
compliance yields the energy density and its angular integral. The remaining
radial integral equals the logarithmic line energy between a positive core
cutoff and an outer radius. The stress profile is input to the calculation.
-/

namespace Coelestis.Elasticity

open MeasureTheory intervalIntegral

/-- Plane-strain strain energy per unit volume evaluated on the classical polar
stress profile of a straight edge dislocation. -/
noncomputable def edgeDislocationEnergyDensity (μ b ν r θ : ℝ) : ℝ :=
  let C := μ * b / (2 * Real.pi * (1 - ν))
  let normal := -C * Real.sin θ / r
  let shear := C * Real.cos θ / r
  (normal ^ 2 + normal ^ 2 + 2 * shear ^ 2 - ν * (normal + normal) ^ 2) / (4 * μ)

/-- The elastic line energy obtained by integrating the polar density with the
area factor r on an annulus. -/
theorem edge_dislocation_annular_line_energy (μ b ν r₀ R : ℝ)
    (hμ : 0 < μ) (hν : ν < 1) (hr₀ : 0 < r₀) (hR : r₀ ≤ R) :
    (∫ r in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), r * edgeDislocationEnergyDensity μ b ν r θ) =
    μ * b ^ 2 / (4 * Real.pi * (1 - ν)) * Real.log (R / r₀) := by
  let C := μ * b / (2 * Real.pi * (1 - ν))
  let K := μ * b ^ 2 / (4 * Real.pi * (1 - ν))
  have h1ν : 1 - ν ≠ 0 := (sub_pos.mpr hν).ne'
  have hRpos := lt_of_lt_of_le hr₀ hR
  have hangular (r : ℝ) (hr : 0 < r) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), r * edgeDislocationEnergyDensity μ b ν r θ) =
        K * r⁻¹ := by
    calc
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (C ^ 2 / (2 * μ * r)) * (Real.cos θ ^ 2 + (1 - 2 * ν) * Real.sin θ ^ 2) := by
        apply integral_congr
        intro θ _
        dsimp [edgeDislocationEnergyDensity, C]
        field_simp [hr.ne', hμ.ne', h1ν, Real.pi_ne_zero]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        have hcos : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
          (Real.continuous_cos.pow 2).intervalIntegrable _ _
        have hsin : IntervalIntegrable (fun θ ↦ (1 - 2 * ν) * Real.sin θ ^ 2)
            volume 0 (2 * Real.pi) :=
          (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
        rw [integral_add hcos hsin]
        rw [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
        simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, zero_mul, sub_zero, zero_add]
        dsimp [C, K]
        field_simp [hr.ne', hμ.ne', h1ν, Real.pi_ne_zero]
        ring
  calc
    _ = ∫ r in r₀..R, K * r⁻¹ := by
      apply integral_congr
      intro r hr
      rw [Set.uIcc_of_le hR] at hr
      exact hangular r (lt_of_lt_of_le hr₀ hr.1)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr₀ hRpos]

end Coelestis.Elasticity
