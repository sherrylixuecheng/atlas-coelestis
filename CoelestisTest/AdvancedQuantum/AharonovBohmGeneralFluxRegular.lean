import Coelestis.AdvancedQuantum.AharonovBohmGeneralFluxRegular

/-! Non-vacuity witness and known answers for the general-flux regular-solution results. -/

set_option autoImplicit false

open Set

namespace Coelestis.AdvancedQuantum

/-- The half-order profile `r^{−1/2} sin r` (QA-58) meets every hypothesis of the flux-channel
theorem at flux `1/2`, channel `0`, `k = 1`. -/
theorem abTest_half_profile :
    (∀ r, 0 < r → DifferentiableAt ℝ (fun x : ℝ => x ^ (-(1 / 2) : ℝ) * Real.sin (1 * x)) r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ
      (deriv (fun x : ℝ => x ^ (-(1 / 2) : ℝ) * Real.sin (1 * x))) r) ∧
    (∀ r, 0 < r → abRadialKinetic |((0 : ℤ) : ℝ) - 1 / 2|
      (fun x : ℝ => x ^ (-(1 / 2) : ℝ) * Real.sin (1 * x)) r =
        1 ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * Real.sin (1 * r))) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |r ^ (-(1 / 2) : ℝ) * Real.sin (1 * r)| ≤ C) ∧
    (∃ r, 0 < r ∧ r ^ (-(1 / 2) : ℝ) * Real.sin (1 * r) ≠ 0) := by
  set φ : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * Real.sin (1 * x) with hφ
  have hC : ContDiffOn ℝ 2 φ (Ioi 0) := fun x hx =>
    ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).mul
      (Real.contDiff_sin.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hC.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hν : |((0 : ℤ) : ℝ) - 1 / 2| = 1 / 2 := by norm_num [abs_of_neg]
  refine ⟨fun r hr => (hC.differentiableOn (by norm_num) r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr),
    fun r hr => (hD.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr),
    fun r hr => by rw [hν, ab_radial_half_order 1 hr], ⟨1, fun r hr hr1 => ?_⟩,
    ⟨Real.pi / 2, by positivity, ?_⟩⟩
  · refine (ab_radial_half_order_origin_bound 1 hr).trans ?_
    rw [abs_one, one_mul]
    exact Real.rpow_le_one hr.le hr1 (by norm_num)
  · rw [one_mul, Real.sin_pi_div_two, mul_one]
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Known answer: at flux `1/2`, channel `0`, every regular radial solution is a multiple of
`r^{−1/2} sin r`, recovering the half-flux result (`ab_half_flux_regular_unique`) from the general-flux theorem. -/
example (f : ℝ → ℝ) (h1 : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (h2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (h3 : ∀ r, 0 < r → abRadialKinetic |((0 : ℤ) : ℝ) - 1 / 2| f r = 1 ^ 2 * r ^ 2 * f r)
    (h4 : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    ∃ c : ℝ, ∀ r, 0 < r → f r = c * (r ^ (-(1 / 2) : ℝ) * Real.sin (1 * r)) := by
  have hα : ∀ n : ℤ, (n : ℝ) ≠ 1 / 2 := fun n h => by
    have h2 : (2 : ℝ) * n = 1 := by rw [h]; norm_num
    have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  obtain ⟨d1, d2, d3, d4, d5⟩ := abTest_half_profile
  exact (ab_flux_channel_regular_phase (1 / 2) hα 0 1 one_pos _ d1 d2 d3 d4 d5).2 f h1 h2 h3 h4

/-- Known answer: for the profile `r^{−1/2} sin r` the asymptotic amplitudes are exact,
`√r f(r) = 0 · cos r + 1 · sin r`, so the bound of QA-11.1 holds with `C = 0`, and the theorem
produces some nonzero amplitude pair. -/
example : ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ r, 1 ≤ r →
    |Real.sqrt r * (r ^ (-(1 / 2) : ℝ) * Real.sin (1 * r)) -
      (A * Real.cos (1 * r) + B * Real.sin (1 * r))| ≤ C / r := by
  refine ⟨0, 1, 0, Or.inr one_ne_zero, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have : Real.sqrt r * r ^ (-(1 / 2) : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr0]; norm_num
  rw [← mul_assoc, this]
  simp

end Coelestis.AdvancedQuantum
