import Coelestis.ContinuumMechanics.RayleighCentrifugalCriterion

set_option autoImplicit false

/-!
# Tests for Rayleigh's circulation criterion

Known answer: for solid-body rotation `Ω ≡ ω`, `(r²Ω)² = ω² r⁴`, so the discriminant is
`Φ = r⁻³ · 4ω² r³ = 4ω²` (the square of the epicyclic frequency `κ² = 4ω²`), and Rayleigh's
condition holds.

Non-vacuity: on the annulus `[1, 2]` with `k = 1`, `σ² = 1` and solid-body rotation, the zero
amplitude `v ≡ 0` satisfies every hypothesis of `rayleigh_growing_mode_trivial`, and the theorem
returns `∫ r v² = 0`. This witness is a consistency check only: it does not exhibit a nontrivial
eigenmode, so it does not realize the hypothesis `hNontrivial` of `rayleigh_centrifugal_stable`
(a nontrivial eigenmode involves Bessel functions).
-/

namespace Coelestis.ContinuumMechanics.Test.RayleighCentrifugalCriterion

open Set Coelestis.ContinuumMechanics

private lemma deriv_solidBody (ω r : ℝ) :
    deriv (fun s : ℝ => (s ^ 2 * ω) ^ 2) r = 4 * ω ^ 2 * r ^ 3 := by
  have hf : (fun s : ℝ => (s ^ 2 * ω) ^ 2) = fun s => ω ^ 2 * s ^ 4 := by
    funext s
    ring
  rw [hf, ((hasDerivAt_pow 4 r).const_mul (ω ^ 2)).deriv]
  norm_num <;> ring

/-- Known answer: solid-body rotation has `Φ = 4ω²`. -/
example (ω r : ℝ) (hr : r ≠ 0) : rayleighDiscriminant (fun _ => ω) r = 4 * ω ^ 2 := by
  unfold rayleighDiscriminant
  rw [deriv_solidBody, mul_div_assoc, div_self (pow_ne_zero 3 hr), mul_one]

/-- Non-vacuity (consistency) of `rayleigh_growing_mode_trivial` with the zero mode. -/
example : ∫ r in (1 : ℝ)..2, r * (fun _ : ℝ => (0 : ℝ)) r ^ 2 = 0 :=
  rayleigh_growing_mode_trivial 1 2 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    one_pos one_le_two
    (fun r _ => hasDerivAt_const r (0 : ℝ)) (fun r _ => hasDerivAt_const r (0 : ℝ))
    continuousOn_const rfl rfl one_ne_zero
    (fun r _ => by simp)
    (fun r hr => by
      show 0 ≤ deriv (fun s : ℝ => (s ^ 2 * 1) ^ 2) r
      rw [deriv_solidBody]
      have : 0 ≤ r := le_trans zero_le_one hr.1
      exact mul_nonneg (by norm_num) (pow_nonneg this 3))
    one_pos

end Coelestis.ContinuumMechanics.Test.RayleighCentrifugalCriterion
