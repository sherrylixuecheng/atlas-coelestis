import CoelestisStatements.QuantumFieldTheory.CutkoskyTwoBodyShell
import CoelestisStatements.QuantumFieldTheory.ScalarBubbleCut

/-!
# QF-32 · Equality of the equal-mass bubble jump and the two-body phase space

In the center-of-mass frame the two positive-energy factors give 1/(4e₁e₂).
The radial volume contributes k² and on-shell reduction divides by the
absolute energy-sum derivative. Angular integration uses the solid-angle
coordinates dφ dz with z = cos θ. With the conventional factor (2π)⁻²,
the integrated two-body phase space is β/(8π), where β = √(1−4m²/E²).
The supplied Feynman-parameter bubble jump is i(4π)² times this phase space.
The reduction of the original Lorentzian loop integral to that representation
is a separate step.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Center-of-mass cut mass after the positive-energy constraints and the
one-dimensional on-shell delta reduction. `g` is the radial derivative. -/
noncomputable def twoBodyCutAngularIntegral (k e₁ e₂ g : ℝ) : ℝ :=
  ∫ z in Icc (-1 : ℝ) 1, ∫ φ in Icc (0 : ℝ) (2 * Real.pi),
    k ^ 2 / ((2 * Real.pi) ^ 2 * (4 * e₁ * e₂) * |g|)

/-- For a positive radial shell the Jacobian integrates to k/(4πE). -/
theorem two_body_cut_angular_integral (m₁ m₂ E k e₁ e₂ : ℝ)
    (h : cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) (hk : 0 < k) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m₁ ^ 2) +
      Real.sqrt (r ^ 2 + m₂ ^ 2) - E) k
    twoBodyCutAngularIntegral k e₁ e₂ g = k / (4 * Real.pi * E) := by
  have hg := (cutkosky_two_body_radial_derivative m₁ m₂ E k e₁ e₂ h).deriv
  obtain ⟨_, he₁, he₂, hE, _, _⟩ := h
  have hEp : 0 < E := by linarith
  dsimp only
  rw [hg]
  unfold twoBodyCutAngularIntegral
  simp only [setIntegral_const, Real.volume_real_Icc_of_le
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity), Real.volume_real_Icc_of_le
    (show (-1 : ℝ) ≤ 1 by norm_num), smul_eq_mul, sub_zero, abs_of_pos
    (show 0 < k * E / (e₁ * e₂) by positivity)]
  field_simp [hk.ne', he₁.ne', he₂.ne', hEp.ne', Real.pi_ne_zero]
  <;> ring

/-- At an equal-mass physical shell above threshold, the jump of the supplied
scalar bubble representation equals the angularly integrated shell cut. -/
theorem scalar_bubble_jump_eq_two_body_cut (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto (fun n : ℕ => ∫ x in Icc (0 : ℝ) 1,
      scalarBubbleLogJump (scalarBubbleDenominator m (E ^ 2) x) n) atTop
      (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) *
        Complex.I)) := by
  have hEp : 0 < E := by linarith
  have hs : 4 * m ^ 2 < E ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hE) (show 0 < E + 2 * m by linarith)]
  have hk₀ := h.1
  have hK := (cutkosky_two_body_kallen m m E k e₁ e₂ h).2.2
  have hkSq : 4 * k ^ 2 = E ^ 2 - 4 * m ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hEp.ne')
    linear_combination hK
  have hk : 0 < k := by
    rcases hk₀.eq_or_lt with hz | hp
    · rw [← hz] at hkSq
      nlinarith
    · exact hp
  have hb : Real.sqrt (1 - 4 * m ^ 2 / E ^ 2) = 2 * k / E := by
    have hsquare : 1 - 4 * m ^ 2 / E ^ 2 = (2 * k / E) ^ 2 := by
      field_simp [hEp.ne']
      <;> nlinarith only [hkSq]
    rw [hsquare, Real.sqrt_sq (by positivity)]
  dsimp only
  rw [two_body_cut_angular_integral m m E k e₁ e₂ h hk]
  have he : (4 * Real.pi) ^ 2 * (k / (4 * Real.pi * E)) =
      2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / E ^ 2) := by
    rw [hb]
    field_simp [Real.pi_ne_zero, hEp.ne']
    <;> ring
  rw [he]
  exact scalar_bubble_normal_cut m (E ^ 2) hm hs

end Coelestis.QuantumFieldTheory
