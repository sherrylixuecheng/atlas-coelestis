import Coelestis.ClassicalMechanics.BertrandCartesian

/-!
# Tests for CM-11 · Bertrand from Newton's Cartesian equation

1. **Known answer for `polar_of_cartesian`.** The uniform circular motion `(cos t, sin t)` under
   `F ≡ 1` (`x'' = -x`) satisfies every hypothesis; its conserved angular momentum is `L = 1`.
2. **Non-vacuity of `bertrand_of_cartesian_orbit_closure` (inverse-square law `F = r⁻²`).** Every
   bounded Cartesian Kepler orbit with `L ≠ 0` is periodic: `polar_of_cartesian` gives its polar
   form, the bounded polar Kepler orbit is closed (`binet_of_newton`, `kepler_binet_orbits_closed`,
   `newton_closed_of_binet_periodic`, as in the round-5 test), and
   `cartesian_closed_iff_polar_closed` turns that back into Cartesian periodicity. All hypotheses are
   proved and the theorem returns the known classification.
-/

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics Set Real

/-- Known answer: uniform circular motion `(cos t, sin t)` solves `x'' = -F(|x|) x/|x|` with
`F ≡ 1`, and `polar_of_cartesian` returns the angular momentum `L = 1`. -/
example : ∃ L : ℝ, L = 1 ∧ ∀ t, cos t * cos t - sin t * -sin t = L := by
  have hs : ∀ t : ℝ, √(cos t ^ 2 + sin t ^ 2) = 1 := fun t => by
    rw [cos_sq_add_sin_sq, sqrt_one]
  obtain ⟨L, _, _, _, _, hL, -⟩ := polar_of_cartesian (F := fun _ => 1) (x := cos) (y := sin)
    (vx := fun t => -sin t) (vy := cos) (fun t => hasDerivAt_cos t) (fun t => hasDerivAt_sin t)
    (fun t => by rw [hs]; convert (hasDerivAt_sin t).neg using 1; simp)
    (fun t => by rw [hs]; convert hasDerivAt_cos t using 1; simp)
    (fun t => by rw [cos_sq_add_sin_sq]; exact one_ne_zero)
  refine ⟨L, ?_, hL⟩
  have := hL 0
  simp at this
  exact this.symm

/-- Every bounded polar Kepler orbit (`F = r⁻²`, `L ≠ 0`) is closed (the round-5 argument). -/
theorem kepler_polar_closed (r r' θ ω : ℝ → ℝ) (L : ℝ) (hL : L ≠ 0)
    (hr : ∀ t, HasDerivAt r (r' t) t) (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hang : ∀ t, r t ^ 2 * ω t = L)
    (hr' : ∀ t, HasDerivAt r' (r t * ω t ^ 2 - (r t ^ 2)⁻¹) t)
    (hbd : ∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ r t ∧ r t ≤ b) :
    ∃ T > 0, ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m := by
  obtain ⟨a, b, ha, hab⟩ := hbd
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

/-- Known answer: the inverse-square law `F = r⁻²` satisfies the Cartesian closure hypothesis
(every bounded Kepler orbit with `L ≠ 0` is periodic), so `bertrand_of_cartesian_orbit_closure`
applies with every hypothesis proved and returns the classification. -/
example : ∃ k : ℝ, 0 < k ∧ ((∀ r : ℝ, 0 < r → (r ^ 2)⁻¹ = k / r ^ (2 : ℕ)) ∨
    (∀ r : ℝ, 0 < r → (r ^ 2)⁻¹ = k * r)) := by
  have hderiv : ∀ r : ℝ, 0 < r → deriv (fun r : ℝ => (r ^ 2)⁻¹) r = -(2 * r) / (r ^ 2) ^ 2 := by
    intro r hr
    have h : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
      convert (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne') using 1; norm_num
    exact h.deriv
  refine bertrand_of_cartesian_orbit_closure (F := fun r => (r ^ 2)⁻¹) (fun r hr => by positivity)
    ((contDiffOn_id.pow 2).inv fun r hr => pow_ne_zero 2 (ne_of_gt hr)) (fun r hr => ?_)
    fun x y vx vy hx hy hvx hvy hL0 hbd => ?_
  · rw [hderiv r hr]
    have : 3 + r * (-(2 * r) / (r ^ 2) ^ 2) / (r ^ 2)⁻¹ = 1 := by
      field_simp; ring
    rw [this]; norm_num
  · obtain ⟨a, b, ha, hab⟩ := hbd
    have hne : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0 := fun t h => by
      have := (hab t).1
      rw [h, sqrt_zero] at this
      linarith
    obtain ⟨L, r, r', θ, ω, hLc, hrdef, hxy, hr, hθ, hang, hr''⟩ :=
      polar_of_cartesian (F := fun r => (r ^ 2)⁻¹) hx hy hvx hvy hne
    have hL : L ≠ 0 := by rw [← hLc 0]; exact hL0
    have hrb : ∀ t, a ≤ r t ∧ r t ≤ b := fun t => by rw [hrdef]; exact hab t
    have hpos : ∀ t, 0 < r t := fun t => ha.trans_le (hrb t).1
    obtain ⟨T, hT, m, hm⟩ := kepler_polar_closed r r' θ ω L hL hr hθ hang hr'' ⟨a, b, ha, hrb⟩
    exact ⟨T, hT, (cartesian_closed_iff_polar_closed hθ hang hpos hxy T).2 ⟨m, hm⟩⟩

end Coelestis.ClassicalMechanics.Test
