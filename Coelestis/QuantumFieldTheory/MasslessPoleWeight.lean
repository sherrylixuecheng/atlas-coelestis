import Mathlib

/-!
# QF-20 · Massless pole residue for a finite spectral measure

For a supplied finite positive measure on mass squares, the Euclidean
propagator at q=1/(n+1) multiplied by q converges to the atom at zero.
There is no discrete-spectrum or mass-gap assumption. This does not construct
the measure from Wightman functions or address subtracted propagators.
-/

open MeasureTheory Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- Inverse-momentum cutoff form of q/(q+s). -/
theorem massless_kernel_limit (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => ∫ s : ℝ≥0, 1 / (1 + ((n : ℝ) + 1) * (s : ℝ)) ∂μ)
      atTop (𝓝 (μ.real {0})) := by
  have hi : (∫ s, Set.indicator ({0} : Set ℝ≥0) (fun _ => (1 : ℝ)) s ∂μ) =
      μ.real {0} := by
    rw [integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one]
  rw [← hi]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (by fun_prop : Measurable (fun s : ℝ≥0 => 1 / (1 + ((n : ℝ) + 1) * (s : ℝ)))).aestronglyMeasurable
  · intro n
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))
  · filter_upwards with s
    by_cases hs : s = 0
    · subst s
      simp
    · have hp : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
      have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      rw [Set.indicator_of_notMem (show s ∉ ({0} : Set ℝ≥0) from hs)]
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (h.atTop_mul_const hp))

/-- The residue formula applies to the full, possibly continuous spectral integral. -/
theorem massless_pole_weight (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
      ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹ ∂μ) atTop (𝓝 (μ.real {0})) := by
  apply (massless_kernel_limit μ).congr'
  filter_upwards with n
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have h : 0 < (n : ℝ) + 1 := by positivity
  field_simp
  <;> ring

end Coelestis.QuantumFieldTheory
