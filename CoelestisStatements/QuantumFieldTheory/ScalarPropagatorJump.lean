import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weak jump of a single scalar denominator (QF-139)

For the reciprocal scalar denominator, take the upper prescription minus the lower one,
with the (+i\varepsilon) denominator first. At a fixed real pole the imaginary part of
this jump converges weakly to (-2\pi) times a Dirac evaluation against every bounded
continuous real test function. The proof rescales the Cauchy kernel and applies dominated
convergence using its exact integral. The result concerns the real denominator variable.
Energy-shell selection and discontinuities of loop-integrated amplitudes require further
arguments.
-/

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The difference of the regulated reciprocal denominators, in upper-minus-lower order. -/
noncomputable def scalarPropagatorJump (x ε : ℝ) : ℂ :=
  ((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹ - ((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹

/-- The imaginary part of the regulated jump is minus twice the Cauchy kernel. -/
theorem scalarPropagatorJump_im (x : ℝ) (ε : ℝ) :
    (scalarPropagatorJump x ε).im = -2 * ε / (x ^ 2 + ε ^ 2) := by
  simp [scalarPropagatorJump, Complex.sub_im, Complex.inv_im, Complex.normSq_apply, pow_two]
  ring

open scoped BoundedContinuousFunction in
/-- The weak limit of the imaginary jump acts as (-2\pi) times evaluation at the pole. -/
private theorem scalarPropagatorJump_im_tendsto (g : ℝ →ᵇ ℝ) (pole : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, (scalarPropagatorJump (x - pole) ε).im * g x)
      (𝓝[>] 0) (𝓝 (-2 * Real.pi * g pole)) := by
  let K : ℝ → ℝ := fun y => (1 + y ^ 2)⁻¹
  have hK : Integrable K := integrable_inv_one_add_sq
  have hK0 (y : ℝ) : 0 ≤ K y := by
    dsimp [K]
    positivity
  have hKcont : Continuous K :=
    (by fun_prop : Continuous (fun y : ℝ => 1 + y ^ 2)).inv₀ (fun y => by positivity)
  have hlim : Tendsto (fun ε : ℝ => ∫ y : ℝ, K y * g (ε * y + pole)) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, K y * g pole)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => K y * ‖g‖)
    · exact Eventually.of_forall fun ε => by
        have hscale : Continuous (fun y : ℝ => ε * y + pole) := by fun_prop
        exact (hKcont.mul (g.continuous.comp hscale)).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (hK0 y)]
        exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm g _) (hK0 y)
    · exact hK.mul_const _
    · exact Eventually.of_forall fun y => by
        have hs : Tendsto (fun ε : ℝ => ε * y + pole) (𝓝[>] 0) (𝓝 pole) := by
          simpa using
            ((by fun_prop : Continuous (fun ε : ℝ => ε * y + pole)).continuousAt.tendsto
              (x := 0)).mono_left nhdsWithin_le_nhds
        exact ((g.continuous.continuousAt (x := pole)).tendsto.comp hs).const_mul (K y)
  rw [integral_mul_const, integral_univ_inv_one_add_sq] at hlim
  apply (by simpa [mul_assoc] using hlim.const_mul (-2 : ℝ) :
    Tendsto (fun ε : ℝ => -2 * ∫ y : ℝ, K y * g (ε * y + pole)) (𝓝[>] 0)
      (𝓝 (-2 * Real.pi * g pole))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let F : ℝ → ℝ := fun x => (scalarPropagatorJump x ε).im * g (x + pole)
  have htrans : (∫ x : ℝ, F x) =
      ∫ x : ℝ, (scalarPropagatorJump (x - pole) ε).im * g x := by
    simpa [F, sub_eq_add_neg] using (integral_add_right_eq_self F (-pole)).symm
  have hscale := Measure.integral_comp_mul_left F ε
  rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at hscale
  rw [← htrans, ← mul_inv_cancel_left₀ hε.ne' (∫ x : ℝ, F x), ← hscale,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp [F, K]
    rw [scalarPropagatorJump_im]
    have hy : 0 < 1 + y ^ 2 := by positivity
    have hd : 0 < (ε * y) ^ 2 + ε ^ 2 := by positivity
    field_simp
    ring

open scoped BoundedContinuousFunction in
/-- Upper-minus-lower reciprocal prescriptions converge weakly to (-2\pi i) times
evaluation at the pole against bounded continuous real test functions. -/
theorem scalarPropagatorJump_tendsto (g : ℝ →ᵇ ℝ) (pole : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, scalarPropagatorJump (x - pole) ε * (g x : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * g pole) : ℂ) * Complex.I)) := by
  have hcast := (Complex.continuous_ofReal.continuousAt (x := -2 * Real.pi * g pole)).tendsto
  apply ((hcast.comp (scalarPropagatorJump_im_tendsto g pole)).mul_const Complex.I).congr'
  exact Eventually.of_forall fun ε => by
    simp only [Function.comp_apply]
    have hcomplex : (∫ x : ℝ, (↑((scalarPropagatorJump (x - pole) ε).im * g x) : ℂ)) =
        Complex.ofReal (∫ x : ℝ, (scalarPropagatorJump (x - pole) ε).im * g x) :=
      integral_ofReal (𝕜 := ℂ) (μ := volume)
    rw [← hcomplex, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, Complex.sub_re, scalarPropagatorJump, Complex.inv_re,
          Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
          zero_mul, mul_zero, mul_one, add_zero, sub_zero, zero_add, zero_sub, neg_mul_neg,
          sub_self]
      · simp

end Coelestis.QuantumFieldTheory
