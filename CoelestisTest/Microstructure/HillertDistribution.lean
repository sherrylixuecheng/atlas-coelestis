import Coelestis.Microstructure.HillertDistribution

/-!
# Tests for the MK-07 extension · Hillert's three-dimensional grain-size distribution

1. **The hypotheses can hold together** (the statements are not vacuous): `u = 1` lies in
   `(0, 2)`, so positivity and the stationary continuity equation apply there; with `α = M = γ = 1`,
   `R_cr,0 = 1` and `t = 0` the constant grain `R ≡ 1` has `R = R_cr(0)` and obeys the growth law
   `dR/dt = 1 · (1 / R_cr − 1 / R) = 0`, so the reduced-drift theorem applies to it; `k = 4` satisfies
   the positivity hypothesis of the selection theorem.
2. **Known answers**: `v(1) = 4 (1 − 1) − 1 = −1`, `v(1/2) = 4 (1 − 2) − 1/2 = −9/2`
   (`= −(3/2)² / (1/2)`), and `P(1) = 24 e³ · 1 · 1 · e⁻⁶ = 24 e⁻³`; the first and second moments
   agree (`8/9`), as volume conservation requires.
-/

namespace Coelestis.Microstructure.Test.Hillert

open Real Set Coelestis.Microstructure

/-- Witness for positivity: `u = 1` is inside the support. -/
example : 0 < hillertDensity 1 := hillertDensity_pos one_pos (by norm_num)

/-- Witness for the stationary continuity equation at `u = 1`. -/
example : HasDerivAt (fun x => hillertVelocity x * hillertDensity x) (3 * hillertDensity 1) 1 :=
  hillert_continuity one_pos (by norm_num)

/-- Witness for the selection theorem: `k = 4` is positive and selected. -/
example : ((∀ u : ℝ, 0 < u → 4 * (1 - 1 / u) - u ≤ 0) ∧
    ∃ u : ℝ, 0 < u ∧ 4 * (1 - 1 / u) - u = 0) :=
  (hillert_selection (by norm_num : (0 : ℝ) < 4)).mpr rfl

/-- Witness for the reduced drift: the grain `R ≡ 1` at `R_cr(0) = 1` satisfies every hypothesis. -/
example : HasDerivAt (fun s => (fun _ : ℝ => (1 : ℝ)) s / parabolicRadius (1 / 4) 1 1 1 s)
    (1 * 1 * 1 / (4 * parabolicRadius (1 / 4) 1 1 1 0 ^ 2) *
      hillertVelocity ((fun _ : ℝ => (1 : ℝ)) 0 / parabolicRadius (1 / 4) 1 1 1 0)) 0 := by
  have hgrowth : HasDerivAt (fun _ : ℝ => (1 : ℝ))
      (1 * 1 * 1 * (1 / parabolicRadius (1 / 4) 1 1 1 0 - 1 / (fun _ : ℝ => (1 : ℝ)) 0)) 0 := by
    rw [parabolicRadius_zero _ _ _ one_pos]
    simpa using hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))
  exact hillert_reduced_drift (fun _ => 1) one_pos one_pos one_pos one_pos le_rfl one_pos hgrowth

/-- Known answer: `v(1) = −1`. -/
example : hillertVelocity 1 = -1 := by
  unfold hillertVelocity; norm_num

/-- Known answer: `v(1/2) = −9/2`, from the definition. -/
example : hillertVelocity (1 / 2) = -9 / 2 := by
  unfold hillertVelocity; norm_num

/-- Known answer: `P(1) = 24 e⁻³`. -/
example : hillertDensity 1 = 24 * exp (-3) := by
  unfold hillertDensity
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  simp only [inv_one, one_pow, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  norm_num

/-- Known answer: volume conservation, the first two moments agree (`⟨u²⟩ = ⟨u⟩ = 8/9`). -/
example : ∫ u in (0 : ℝ)..2, u ^ 2 * hillertDensity u = ∫ u in (0 : ℝ)..2, u * hillertDensity u := by
  rw [hillertDensity_second_moment, hillertDensity_mean]

end Coelestis.Microstructure.Test.Hillert
