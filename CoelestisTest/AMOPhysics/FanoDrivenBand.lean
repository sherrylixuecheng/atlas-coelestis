import Coelestis.AMOPhysics.FanoDrivenBand

/-!
# AM-28 · Tests for the driven band solution and its absorption limit

* Non-vacuity: the existence theorem applies on the band `[-1, 1]` with unit coupling at
  `z = i`; the profile theorem applies with unit coupling, unit drive ratio and Lipschitz
  constant `0` (a flat spectral density).
* Known answers: the flat unit band has zero principal-value shift at its centre; with the
  continuum decoupled (`c = 0`) and no proportional drive the solution is the bare
  resonance `A = d / (z - E) = -i` with vanishing continuum amplitude.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Complex

example : ∃ (A : ℂ) (ψ : ℝ → ℂ), Continuous ψ ∧
    I * A - (∫ u in (-1 : ℝ)..1, ψ u) = 1 ∧
    ∀ u : ℝ, (I - (u : ℂ)) * ψ u = A + 1 := by
  simpa using fano_driven_band_exists (-1) 1 0 1 1 (fun _ => 1)
    (by norm_num) continuous_const I (by simp)

/-- Non-vacuity of the absorption-limit theorem: all hypotheses hold together. -/
example :=
  fano_driven_band_profile (-1) 1 0 0 1 0 0 (fun _ : ℝ => (1 : ℝ)) (by norm_num) (by norm_num)
    continuous_const one_ne_zero one_ne_zero le_rfl (fun u _ => by simp)

example : fanoBandShift (-1) 1 0 (fun _ => 1) = 0 := by
  simp [fanoBandShift, fanoFlatShift]

/-- Known answer: a decoupled continuum leaves the bare resonance amplitude `1 / i = -i`. -/
example : ∃ (A : ℂ) (ψ : ℝ → ℂ), A = -I ∧ ∀ u : ℝ, ψ u = 0 := by
  obtain ⟨A, ψ, -, hA, hψ⟩ := fano_driven_band_exists (-1) 1 0 1 0 (fun _ => 0)
    (by norm_num) continuous_const I (by simp)
  simp only [Complex.ofReal_zero, Complex.ofReal_one, sub_zero, zero_mul,
    intervalIntegral.integral_zero, add_zero] at hA hψ
  refine ⟨A, ψ, ?_, fun u => ?_⟩
  · linear_combination (-I) * hA + A * Complex.I_sq
  · have hne : I - (u : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
    exact (mul_eq_zero.mp (hψ u)).resolve_left hne

end Coelestis.AMOPhysics
