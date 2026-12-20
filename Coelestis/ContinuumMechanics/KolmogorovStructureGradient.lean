import Mathlib

/-!
# FL-15 · Uniform derivative bound for a longitudinal structure function

Differentiate the squared longitudinal increment under the probability
integral. Bounds on the increment and its longitudinal derivative
give a uniform derivative envelope for the second-order structure
function. The envelope applies to smooth bounded families with
uniform constants. Navier–Stokes reduction to the isotropic
radial balance is separate.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace Coelestis.ContinuumMechanics

theorem kolmogorov_structure_gradient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g dg : ℝ → Ω → ℝ)
    (M K r : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hg : ∀ s, AEStronglyMeasurable (g s) μ)
    (hdg : AEStronglyMeasurable (dg r) μ)
    (hd : ∀ᵐ ω ∂μ, ∀ s, HasDerivAt (fun t => g t ω) (dg s ω) s)
    (hval : ∀ᵐ ω ∂μ, ∀ s, |g s ω| ≤ M)
    (hder : ∀ᵐ ω ∂μ, ∀ s, |dg s ω| ≤ K) :
    HasDerivAt (fun s => ∫ ω, (g s ω) ^ 2 ∂μ)
      (∫ ω, 2 * g r ω * dg r ω ∂μ) r ∧
      |∫ ω, 2 * g r ω * dg r ω ∂μ| ≤ 2 * M * K := by
  let F (s : ℝ) (ω : Ω) := (g s ω) ^ 2
  let D (s : ℝ) (ω : Ω) := 2 * g s ω * dg s ω
  have hFmeas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall (fun s => (hg s).pow 2)
  have hDmeas : AEStronglyMeasurable (D r) μ :=
    ((hg r).const_mul 2).mul hdg
  have hFint : Integrable (F r) μ := by
    apply (integrable_const (M ^ 2 : ℝ)).mono' ((hg r).pow 2)
    filter_upwards [hval] with ω hω
    simpa [F, Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hω r) 2
  have hB : ∀ᵐ ω ∂μ, ∀ s, ‖D s ω‖ ≤ 2 * M * K := by
    filter_upwards [hval, hder] with ω hω hdω s
    simp only [D, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hω s) (by norm_num)) (hdω s)
      (abs_nonneg _) (by positivity)
  have hFd : ∀ᵐ ω ∂μ, ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (fun t => F t ω) (D s ω) s := by
    filter_upwards [hd] with ω hω
    intro s _
    change HasDerivAt ((fun t => g t ω) ^ 2) (2 * g s ω * dg s ω) s
    simpa [F, D, Pi.pow_apply] using (hω s).pow 2
  have hB' : ∀ᵐ ω ∂μ, ∀ s ∈ (Set.univ : Set ℝ), ‖D s ω‖ ≤ 2 * M * K := by
    filter_upwards [hB] with ω hω s _
    exact hω s
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    Filter.univ_mem hFmeas hFint hDmeas hB' (integrable_const _) hFd).2
  refine ⟨hdiff, (abs_integral_le_integral_abs).trans ?_⟩
  have hdint : Integrable (fun ω => |D r ω|) μ := by
    have habs : AEStronglyMeasurable (fun ω => |D r ω|) μ := by
      simpa only [Real.norm_eq_abs] using hDmeas.norm
    apply (integrable_const (2 * M * K)).mono' habs
    filter_upwards [hB] with ω hω
    simpa [Real.norm_eq_abs] using hω r
  have hle : (∫ ω, |D r ω| ∂μ) ≤ ∫ _ω : Ω, (2 * M * K : ℝ) ∂μ := by
    apply integral_mono_ae hdint (integrable_const _)
    filter_upwards [hB] with ω hω
    simpa [Real.norm_eq_abs] using hω r
  simpa [D] using hle

theorem kolmogorov_structure_gradient_abs_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g dg : ℝ → Ω → ℝ) (M K r : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hg : ∀ s, AEStronglyMeasurable (g s) μ)
    (hdg : AEStronglyMeasurable (dg r) μ)
    (hd : ∀ᵐ ω ∂μ, ∀ s, HasDerivAt (fun t => g t ω) (dg s ω) s)
    (hval : ∀ᵐ ω ∂μ, ∀ s, |g s ω| ≤ M)
    (hder : ∀ᵐ ω ∂μ, ∀ s, |dg s ω| ≤ K) :
    |∫ ω, 2 * g r ω * dg r ω ∂μ| ≤ 2 * M * K := by
  exact (kolmogorov_structure_gradient μ g dg M K r hM hK hg hdg hd hval hder).2

end Coelestis.ContinuumMechanics
