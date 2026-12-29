import Coelestis.ClassicalMechanics.BertrandNewtonReduction

/-!
# Tests for CM-11 · Bertrand from closure of the bounded Newtonian orbits

1. **Non-vacuity of `binet_of_newton`.** The circular orbit `r ≡ 1`, `θ(t) = t`, `L = 1` under
   `F ≡ 1` satisfies every hypothesis.
2. **Non-vacuity of `bertrand_of_newton_orbit_closure` (inverse-square law `F = r⁻²`).** Every
   bounded Kepler orbit is closed: by `binet_of_newton` its reciprocal radius satisfies
   `u'' + u = 1/L²`, so `L² u` is `2π`-periodic (`kepler_binet_orbits_closed`) and
   `newton_closed_of_binet_periodic` gives a periodic motion. All hypotheses are proved and the
   theorem returns the known classification.
-/

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics Filter Topology Set Real

/-- Non-vacuity of `binet_of_newton`: the circular orbit `r ≡ 1`, `θ(t) = t` under `F ≡ 1`
(`L = 1`, `r θ'² - F(r) = 0`); the reciprocal radius is `u(θ(t)) = 1`. -/
example : Function.Surjective (fun t : ℝ => t) ∧ ∃ u u' : ℝ → ℝ,
    (∀ t, u t = ((fun _ : ℝ => (1 : ℝ)) t)⁻¹) ∧ (∀ φ, HasDerivAt u (u' φ) φ) ∧
    ∀ φ, HasDerivAt u' ((fun _ : ℝ => (1 : ℝ)) (u φ)⁻¹ / ((1 : ℝ) ^ 2 * u φ ^ 2) - u φ) φ :=
  binet_of_newton (F := fun _ => 1) (r := fun _ => 1) (r' := fun _ => 0) (θ := fun t => t)
    (ω := fun _ => 1) (L := 1) (R := 1) one_ne_zero (fun t => hasDerivAt_const t (1 : ℝ))
    (fun t => hasDerivAt_id t) (fun t => by norm_num)
    (fun t => by simpa using hasDerivAt_const t (0 : ℝ)) (fun t => one_pos) (fun t => le_rfl)

/-- Known answer: the inverse-square law `F = r⁻²` satisfies the Newton-form closure hypothesis
(every bounded Kepler orbit closes: `L² u` solves `w'' + w = 1`), so
`bertrand_of_newton_orbit_closure` applies with every hypothesis proved and returns the
classification. -/
example : ∃ k : ℝ, 0 < k ∧ ((∀ r : ℝ, 0 < r → (r ^ 2)⁻¹ = k / r ^ (2 : ℕ)) ∨
    (∀ r : ℝ, 0 < r → (r ^ 2)⁻¹ = k * r)) := by
  have hderiv : ∀ r : ℝ, 0 < r → deriv (fun r : ℝ => (r ^ 2)⁻¹) r = -(2 * r) / (r ^ 2) ^ 2 := by
    intro r hr
    have h : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
      convert (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne') using 1; norm_num
    exact h.deriv
  refine bertrand_of_newton_orbit_closure (F := fun r => (r ^ 2)⁻¹) (fun r hr => by positivity)
    ((contDiffOn_id.pow 2).inv fun r hr => pow_ne_zero 2 (ne_of_gt hr)) (fun r hr => ?_)
    fun r r' θ ω L hL hr hθ hang hr' hbd => ?_
  · rw [hderiv r hr]
    have : 3 + r * (-(2 * r) / (r ^ 2) ^ 2) / (r ^ 2)⁻¹ = 1 := by
      field_simp; ring
    rw [this]; norm_num
  · obtain ⟨a, b, ha, hab⟩ := hbd
    have hpos : ∀ t, 0 < r t := fun t => ha.trans_le (hab t).1
    obtain ⟨hsurj, u, u', hur, hu, hu'⟩ :=
      binet_of_newton (F := fun r => (r ^ 2)⁻¹) hL hr hθ hang hr' hpos fun t => (hab t).2
    have hupos : ∀ φ, 0 < u φ := fun φ => by
      obtain ⟨t, rfl⟩ := hsurj φ
      rw [hur]; exact inv_pos.2 (hpos t)
    have hw : ∀ φ, HasDerivAt (fun φ => L ^ 2 * u φ) (L ^ 2 * u' φ) φ := fun φ =>
      (hu φ).const_mul _
    have hw' : ∀ φ, HasDerivAt (fun φ => L ^ 2 * u' φ) (1 - L ^ 2 * u φ) φ := fun φ => by
      refine ((hu' φ).const_mul (L ^ 2)).congr_deriv ?_
      have := (hupos φ).ne'
      field_simp
    have hper := kepler_binet_orbits_closed _ _ hw hw'
    have hperu : Function.Periodic u (2 * π) := fun φ => by
      have := hper φ
      simp only at this
      exact mul_left_cancel₀ (pow_ne_zero 2 hL) this
    exact newton_closed_of_binet_periodic hL hθ hang hpos (fun t => (hab t).2) hur hperu

end Coelestis.ClassicalMechanics.Test
