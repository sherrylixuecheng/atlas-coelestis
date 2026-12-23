import Mathlib

/-!
# QF-143 · Boundary values of the Rindler Mellin coefficient (part of QF-24)

For positive real damping, the Mellin integral equals the Gamma coefficient
times a complex power. The same analytic expression has boundary values
at the two imaginary damping directions. Their magnitudes differ by the
factor exp(−π ω), with ω the dimensionless Rindler frequency. These are
boundary values of the analytic expression selected on real damping.
Identification with field-mode amplitudes and the complex damping
integral requires additional mode analysis.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Mellin coefficient on the logarithm branch slit along the negative real axis. -/
noncomputable def unruhMellinCoefficient (σ ω : ℝ) (z : ℂ) : ℂ :=
  z ^ (-(σ : ℂ) - (ω : ℂ) * I) * Complex.Gamma ((σ : ℂ) + (ω : ℂ) * I)

/-- The same coefficient agrees with its positive-real damping integral. -/
theorem unruh_mellin_real_damping (σ ω r : ℝ) (hσ : 0 < σ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((σ : ℂ) + (ω : ℂ) * I - 1) *
      Complex.exp (-((r * t : ℝ) : ℂ))) = unruhMellinCoefficient σ ω r := by
  let s : ℂ := (σ : ℂ) + (ω : ℂ) * I
  have hs : 0 < s.re := by simpa [s] using hσ
  change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-((r * t : ℝ) : ℂ))) = _
  have hLap : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-((r * t : ℝ) : ℂ))) =
      (1 / (r : ℂ)) ^ s * Complex.Gamma s := by
    simpa only [Complex.ofReal_mul] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  rw [hLap]
  unfold unruhMellinCoefficient
  rw [show (-(σ : ℂ) - (ω : ℂ) * I) = -s by dsimp [s]; ring,
    Complex.cpow_neg, one_div, Complex.inv_cpow_ofReal_nonneg hr.le]

/-- Regulating along the positive real direction converges to each
imaginary-axis value of the principal Mellin expression. -/
theorem unruh_mellin_imaginary_boundary (σ ω : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto (fun ε : ℝ => unruhMellinCoefficient σ ω ((ε : ℂ) + z)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient σ ω z)) := by
  have hArg : Tendsto (fun ε : ℝ => (ε : ℂ) + z) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun ε : ℝ => (ε : ℂ) + z) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hZ : z ∈ Complex.slitPlane := Or.inr hz
  have hCont : ContinuousAt (unruhMellinCoefficient σ ω) z :=
    (continuousAt_cpow_const hZ).mul continuousAt_const
  exact hCont.tendsto.comp hArg

/-- The vacuum thermal ratio is the relative magnitude of the lower and
upper imaginary-axis continuations. The common Gamma factor cancels. -/
theorem unruh_mellin_boundary_amplitude_ratio (σ ω : ℝ) :
    ‖unruhMellinCoefficient σ ω (-I)‖ =
      Real.exp (-Real.pi * ω) * ‖unruhMellinCoefficient σ ω I‖ := by
  simp only [unruhMellinCoefficient, norm_mul,
    Complex.norm_cpow_of_ne_zero I_ne_zero,
    Complex.norm_cpow_of_ne_zero (neg_ne_zero.mpr I_ne_zero), norm_neg, norm_I,
    Real.one_rpow, arg_I, arg_neg_I, sub_im, neg_im, ofReal_im, mul_im, I_re, I_im,
    ofReal_re, mul_one, mul_zero, add_zero, zero_sub]
  rw [one_div, one_div, ← Real.exp_neg, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem unruh_mellin_coefficient_nonzero_of_pos_real (σ ω r : ℝ)
    (hσ : 0 < σ) (hr : 0 < r) : unruhMellinCoefficient σ ω r ≠ 0 := by
  unfold unruhMellinCoefficient
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by positivity)))
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using hσ))

end Coelestis.QuantumFieldTheory
