import Mathlib

/-!
# QF-03 · On-shell Pauli parameter integral at zero photon mass

The zero-photon-mass limit of the reduced Pauli integrand at every
interior Feynman parameter equals 2x. Its continuous extension has
unit integral and yields the Schwinger coefficient when multiplied by
the supplied on-shell loop prefactor. The theorem does not derive the
parameterization or the prefactor from QED, or exchange limit and integral.
-/

section

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Remove the zero-mass denominator away from its removable endpoint. -/
theorem schwinger_pauli_parameter_zero_mass (x : ℝ) (hx : x ≠ 1) :
    (2 * x * (1 - x)^2) / ((1 - x)^2 + x * 0) = 2 * x := by
  have h : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  simp only [mul_zero, add_zero]
  field_simp [h]

/-- The continuous endpoint extension gives the one-loop coefficient with
the on-shell normalization supplied as input. -/
theorem schwinger_pauli_zero_mass_extended_integral (α : ℝ) :
    α / (2 * Real.pi) * (∫ x in (0 : ℝ)..1, 2 * x) = α / (2 * Real.pi) := by
  have h : (∫ x in (0 : ℝ)..1, 2 * x) = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [h, mul_one]

end Coelestis.QuantumFieldTheory

end

/-!
# QF-03 · Removing the photon-mass regulator from the Pauli parameter integral

In the static on-shell one-loop Pauli parameter formula, a photon mass λ
gives the denominator (1-z)²m² + zλ². Integrating the inner constant
parameter leaves the weight below. It is bounded by two and converges
to 2z on the open parameter interval. The dominated-convergence
limit is Schwinger's coefficient. The loop parameter formula and
its on-shell charge normalization are inputs.
-/

section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Static Pauli parameter integrand after the inner parameter integration. -/
noncomputable def regulatedPauliWeight (m «λ» z : ℝ) : ℝ :=
  (2 * z * ((1-z)^2*m^2)) / ((1-z)^2*m^2 + z*«λ»^2)

theorem schwinger_regulated_inner_parameter (m «λ» z : ℝ) :
    (∫ _ in (0 : ℝ)..(1-z),
      (2*m^2*(1-z)*z) / ((1-z)^2*m^2 + z*«λ»^2)) = regulatedPauliWeight m «λ» z := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, regulatedPauliWeight]
  simp only [div_eq_mul_inv]
  ring

theorem schwinger_photon_mass_removal (α m : ℝ) (hm : 0 < m) :
    Tendsto (fun «λ» : ℝ => α / (2 * Real.pi) *
      (∫ z in (0 : ℝ)..1, regulatedPauliWeight m «λ» z)) (𝓝 0)
      (𝓝 (α / (2 * Real.pi))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have hmem : ∀ᵐ z ∂μ, z ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hBound («λ» z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      ‖regulatedPauliWeight m «λ» z‖ ≤ 2 := by
    have hb : 0 < (1-z)^2*m^2 := mul_pos
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hz.2.ne')) (sq_pos_of_ne_zero hm.ne')
    have hl : 0 ≤ z*«λ»^2 := mul_nonneg hz.1.le (sq_nonneg _)
    have hn : 0 ≤ 2*z*((1-z)^2*m^2) :=
      mul_nonneg (mul_nonneg (by norm_num) hz.1.le) hb.le
    rw [regulatedPauliWeight, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hn (add_nonneg hb.le hl))]
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hb hl)).2
    calc
      2*z*((1-z)^2*m^2) ≤ 2*((1-z)^2*m^2) :=
        mul_le_mul_of_nonneg_right (by linarith [hz.2]) hb.le
      _ ≤ 2*((1-z)^2*m^2 + z*«λ»^2) := by linarith
  have hPoint (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun «λ» => regulatedPauliWeight m «λ» z) (𝓝 0) (𝓝 (2*z)) := by
    have hb : 0 < (1-z)^2*m^2 := mul_pos
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hz.2.ne')) (sq_pos_of_ne_zero hm.ne')
    have hDen : Continuous (fun «λ» : ℝ => (1-z)^2*m^2 + z*«λ»^2) := by fun_prop
    have h0 : (1-z)^2*m^2 + z*(0 : ℝ)^2 ≠ 0 := by simpa using hb.ne'
    have hc : ContinuousAt (fun _ : ℝ => 2*z*((1-z)^2*m^2)) 0 := continuousAt_const
    have ht : ContinuousAt (fun «λ» => regulatedPauliWeight m «λ» z) 0 :=
      hc.div hDen.continuousAt h0
    have he : regulatedPauliWeight m 0 z = 2*z := by
      unfold regulatedPauliWeight
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
      exact mul_div_cancel_right₀ (2*z) hb.ne'
    rw [← he]
    exact ht.tendsto
  have hDCT : Tendsto (fun «λ» => ∫ z, regulatedPauliWeight m «λ» z ∂μ) (𝓝 0)
      (𝓝 (∫ z, 2*z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (Eventually.of_forall fun «λ» =>
        (show Measurable (regulatedPauliWeight m «λ») by unfold regulatedPauliWeight; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun «λ» => hmem.mono (hBound «λ»))
      (integrable_const _) (hmem.mono hPoint)
  simp only [μ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hDCT
  simpa only [schwinger_pauli_zero_mass_extended_integral] using
    hDCT.const_mul (α / (2 * Real.pi))

/-- Use the double parameter integral with the same prefactor as the massless formalization. -/
theorem schwinger_double_parameter_mass_removal (α m : ℝ) (hm : 0 < m) :
    Tendsto (fun «λ» : ℝ => α / Real.pi *
      (∫ z in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1-z),
        (m^2*(1-z)*z) / ((1-z)^2*m^2 + z*«λ»^2))) (𝓝 0)
      (𝓝 (α / (2 * Real.pi))) := by
  refine (schwinger_photon_mass_removal α m hm).congr fun «λ» => ?_
  have hInner (z : ℝ) :
      regulatedPauliWeight m «λ» z = 2 * (∫ _ in (0 : ℝ)..(1-z),
        (m^2*(1-z)*z) / ((1-z)^2*m^2 + z*«λ»^2)) := by
    rw [← schwinger_regulated_inner_parameter]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [hInner, intervalIntegral.integral_const_mul]
  have hCoeff : α / (2 * Real.pi) * 2 = α / Real.pi := by
    field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hCoeff]

end Coelestis.QuantumFieldTheory

end
