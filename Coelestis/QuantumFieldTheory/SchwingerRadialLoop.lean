import Mathlib

/-!
# QF-03 · Convergent cubic Euclidean loop integral

The on-shell Pauli projection uses the cubic denominator
`(‖k‖² + D)³` with a strictly positive Feynman-parameter denominator
`D`. The four-dimensional radial reduction gives the squared-radius
integral below, with the angular normalization for `d⁴k/(2π)⁴`. An
explicit primitive yields both its cutoff error and its limit. The
Euclidean rotation and identification of this integral in the vertex
amplitude are separate.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Squared-radius cutoff integral of the cubic Euclidean denominator. -/
noncomputable def schwingerRadialLoop (D cutoff : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..cutoff, u / (u + D) ^ 3

theorem schwinger_radial_loop_cutoff {D cutoff : ℝ}
    (hD : 0 < D) (hCutoff : 0 ≤ cutoff) :
    schwingerRadialLoop D cutoff =
      1 / (2 * D) - (cutoff + D)⁻¹ + (D / 2) * ((cutoff + D)⁻¹) ^ 2 := by
  let F (u : ℝ) := -(u + D)⁻¹ + (D / 2) * ((u + D)⁻¹) ^ 2
  have hpos (u : ℝ) (hu : u ∈ Icc 0 cutoff) : 0 < u + D :=
    add_pos_of_nonneg_of_pos hu.1 hD
  have hderiv (u : ℝ) (hu : u ∈ Ioo 0 cutoff) :
      HasDerivAt F (u / (u + D) ^ 3) u := by
    have hn := (hpos u ⟨hu.1.le, hu.2.le⟩).ne'
    have h : HasDerivAt (fun x : ℝ => (x + D)⁻¹) (-1 / (u + D) ^ 2) u :=
      ((hasDerivAt_id' u).add_const D).inv hn
    apply (h.neg.add ((h.fun_pow 2).const_mul (D / 2))).congr_deriv
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
    field_simp [hn] <;> ring
  have hc : ContinuousOn (fun u : ℝ => u + D) (Icc 0 cutoff) :=
    (continuous_id.add continuous_const).continuousOn
  have hi := hc.inv₀ (fun u hu => (hpos u hu).ne')
  have hF : ContinuousOn F (Icc 0 cutoff) :=
    hi.neg.add (continuousOn_const.mul (hi.pow 2))
  have hInt : IntervalIntegrable (fun u : ℝ => u / (u + D) ^ 3)
      MeasureTheory.volume 0 cutoff := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hCutoff]
    have hDen : ContinuousOn (fun u : ℝ => (u + D) ^ 3) (Icc 0 cutoff) := hc.pow 3
    exact continuous_id.continuousOn.div hDen
      (fun u hu => pow_ne_zero 3 (hpos u hu).ne')
  rw [schwingerRadialLoop,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hCutoff hF hderiv hInt]
  simp only [F, zero_add]
  have hAtZero : -(D⁻¹) + (D / 2) * (D⁻¹) ^ 2 = -(1 / (2 * D)) := by
    field_simp [hD.ne'] <;> ring
  rw [hAtZero]
  ring

/-- The radial loop with the four-dimensional angular and Fourier factors. -/
theorem schwinger_radial_loop_limit {D : ℝ} (hD : 0 < D) :
    Tendsto (fun cutoff => schwingerRadialLoop D cutoff / (16 * Real.pi ^ 2))
      atTop (𝓝 (1 / (32 * Real.pi ^ 2 * D))) := by
  have hden : Tendsto (fun u : ℝ => u + D) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hinv : Tendsto (fun u : ℝ => (u + D)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_const_nhds.div_atTop hden :
        Tendsto (fun u : ℝ => (1 : ℝ) / (u + D)) atTop (𝓝 0))
  have hF : Tendsto
      (fun cutoff => 1 / (2 * D) - (cutoff + D)⁻¹ + (D / 2) * ((cutoff + D)⁻¹) ^ 2)
      atTop (𝓝 (1 / (2 * D))) := by
    simpa only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
      using (hinv.const_sub (1 / (2 * D))).add ((hinv.pow 2).const_mul (D / 2))
  have heq : (1 / (2 * D)) / (16 * Real.pi ^ 2) =
      1 / (32 * Real.pi ^ 2 * D) := by
    field_simp [hD.ne', Real.pi_ne_zero] <;> ring
  rw [← heq]
  refine (hF.div_const (16 * Real.pi ^ 2)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with cutoff hcutoff
  rw [schwinger_radial_loop_cutoff hD hcutoff]

end Coelestis.QuantumFieldTheory
