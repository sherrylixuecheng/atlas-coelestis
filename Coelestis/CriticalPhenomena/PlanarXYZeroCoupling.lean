import Coelestis.CriticalPhenomena.PlanarXYModel
import Mathlib

/-!
# CP-22 · Exact free-box correlations at zero coupling

At inverse temperature zero the angular law is exactly the reference
product measure. Expanding each spin into its first Fourier mode makes
the two-point function a product of independent angular averages. For
distinct sites a factor vanishes. This verifies the disordered endpoint
in the finite model and its eventual value for any fixed distinct sites
in the box exhaustion. A nonzero high-temperature interval and the
transition require bounds at positive inverse temperature.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

private theorem uniform_spin_average :
    (∫ t in Icc (0 : ℝ) 1, Complex.exp (↑(2 * Real.pi * t) * Complex.I)) = 0 := by
  have hc : (2 * (Real.pi : ℂ)) * Complex.I ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have he (t : ℝ) : (↑(2 * Real.pi * t) : ℂ) * Complex.I =
      (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) := by push_cast; ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.exp_two_pi_mul_I, Complex.exp_zero, sub_self, zero_div]

/-- Off-diagonal finite-box correlations vanish exactly at zero coupling. -/
theorem planarXY_zero_off_diagonal (n : ℕ) (x y : ℤ × ℤ)
    (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) (hxy : x ≠ y) :
    planarXYCorrelation n 0 x y = 0 := by
  classical
  let X : ↥(planarXYBox n) := ⟨x, hx⟩
  let Y : ↥(planarXYBox n) := ⟨y, hy⟩
  have hXY : X ≠ Y := fun h => hxy (congrArg Subtype.val h)
  let μ := planarXYReference n
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, planarXYReference, Measure.pi_univ, Real.volume_Icc]⟩
  let g (θ : ↥(planarXYBox n) → ℝ) : ℂ :=
    Complex.exp (↑(2 * Real.pi * (θ X - θ Y)) * Complex.I)
  have hg : Integrable g μ := by
    have hcont : Continuous g := by dsimp [g]; fun_prop
    apply Integrable.of_bound hcont.aestronglyMeasurable 1
    exact ae_of_all _ fun θ => by simp only [g, Complex.norm_exp_ofReal_mul_I, le_rfl]
  let f (i : ↥(planarXYBox n)) (t : ℝ) : ℂ :=
    (if i = X then Complex.exp (↑(2 * Real.pi * t) * Complex.I) else 1) *
      (if i = Y then Complex.exp (↑(-(2 * Real.pi * t)) * Complex.I) else 1)
  have hprod (θ : ↥(planarXYBox n) → ℝ) : g θ = ∏ i, f i (θ i) := by
    simp only [f, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single X, Finset.prod_eq_single Y]
    · simp only [ite_true, g]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    · intro i _ hi
      simp [hi]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hzero : (∫ θ, g θ ∂μ) = 0 := by
    unfold μ planarXYReference
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ X)
    simpa [f, hXY] using uniform_spin_average
  have hre (θ : ↥(planarXYBox n) → ℝ) : planarXYDot n θ x y = (g θ).re := by
    simp [planarXYDot, planarXYAngle, hx, hy, X, Y, g, Complex.exp_re,
      Complex.mul_re, Complex.mul_im]
  unfold planarXYCorrelation
  simp only [planarXYWeight, zero_mul, Real.exp_zero, mul_one, hre]
  change (∫ θ, (g θ).re ∂μ) / _ = 0
  have hreal : (∫ θ, (g θ).re ∂μ) = (∫ θ, g θ ∂μ).re := by
    simpa only [RCLike.re_to_complex] using integral_re hg
  rw [hreal, hzero, Complex.zero_re, zero_div]

end Coelestis.CriticalPhenomena
