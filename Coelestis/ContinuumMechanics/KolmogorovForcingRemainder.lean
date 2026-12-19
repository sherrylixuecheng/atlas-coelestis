import Mathlib

/-!
# FL-15 · Radial forcing correction to the four-fifths balance

Supply a stationary radial equation for the viscosity-corrected third
moment W with (r⁴ W)' = −4 ε r⁴ + r⁴ q(r). A finite W at the origin fixes
the integration constant. A quadratic envelope for q bounds the
normalized deviation from the four-fifths value by C r²/7. Deriving the
balance and the envelope from the Navier–Stokes equations is separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- A quadratic forcing envelope produces a quadratic normalized error. -/
theorem kolmogorov_quadratic_forcing_bound (W q : ℝ → ℝ) (ε C r : ℝ)
    (hr : 0 < r) (hq : Continuous q)
    (hb : ∀ s ∈ Set.uIcc 0 r,
      HasDerivAt (fun t => t ^ 4 * W t) (-4 * ε * s ^ 4 + s ^ 4 * q s) s)
    (henv : ∀ s ∈ Set.Icc 0 r, |q s| ≤ C * s ^ 2) :
    |W r / r + (4 / 5 : ℝ) * ε| ≤ C * r ^ 2 / 7 := by
  let G : ℝ → ℝ := fun s => s ^ 4 * W s + (4 / 5 : ℝ) * ε * s ^ 5
  let F : ℝ → ℝ := fun s => s ^ 4 * q s
  let B : ℝ → ℝ := fun s => C * s ^ 6
  have hG : ∀ s ∈ Set.uIcc 0 r, HasDerivAt G (F s) s := by
    intro s hs
    have hd := (hb s hs).add (((hasDerivAt_id' s).pow 5).const_mul ((4 / 5 : ℝ) * ε))
    change HasDerivAt G _ s at hd
    convert hd using 1 <;> simp [F] <;> ring
  have hF : Continuous F := by unfold F; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hFlux : (∫ s in (0 : ℝ)..r, F s) = G r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hF.intervalIntegrable _ _)]
    simp [G]
  have hEnvelope (s : ℝ) (hs : s ∈ Set.Icc 0 r) : |F s| ≤ B s := by
    have h := mul_le_mul_of_nonneg_left (henv s hs) (pow_nonneg hs.1 4)
    rw [show s ^ 4 * (C * s ^ 2) = B s by simp [B]; ring] at h
    simpa [F, abs_mul, abs_of_nonneg (pow_nonneg hs.1 4)] using h
  have hUpper : (∫ s in (0 : ℝ)..r, F s) ≤ ∫ s in (0 : ℝ)..r, B s :=
    intervalIntegral.integral_mono_on hr.le (hF.intervalIntegrable _ _)
      (hB.intervalIntegrable _ _) fun s hs => (le_abs_self _).trans (hEnvelope s hs)
  have hLower : (∫ s in (0 : ℝ)..r, -B s) ≤ ∫ s in (0 : ℝ)..r, F s :=
    intervalIntegral.integral_mono_on hr.le (hB.neg.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) fun s hs =>
        (neg_le_neg (hEnvelope s hs)).trans (neg_abs_le _)
  have hIntegral : (∫ s in (0 : ℝ)..r, B s) = C * r ^ 7 / 7 := by
    simp [B, intervalIntegral.integral_const_mul, integral_pow] <;> ring
  rw [hFlux, hIntegral] at hUpper
  rw [intervalIntegral.integral_neg, hFlux, hIntegral] at hLower
  have habs := abs_le.mpr ⟨hLower, hUpper⟩
  have hscale : G r = r ^ 5 * (W r / r + (4 / 5 : ℝ) * ε) := by
    unfold G
    field_simp [hr.ne'] <;> ring
  rw [hscale, abs_mul, abs_of_pos (pow_pos hr 5)] at habs
  apply le_of_mul_le_mul_left _ (pow_pos hr 5)
  calc
    r ^ 5 * |W r / r + (4 / 5 : ℝ) * ε| ≤ C * r ^ 7 / 7 := habs
    _ = r ^ 5 * (C * r ^ 2 / 7) := by ring
end Coelestis.ContinuumMechanics
