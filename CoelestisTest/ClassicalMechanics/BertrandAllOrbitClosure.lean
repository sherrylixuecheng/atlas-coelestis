import Coelestis.ClassicalMechanics.BertrandAllOrbitClosure

/-!
# Tests for CM-11 · Bertrand from closure of the true orbits at every radius

1. **Non-vacuity of the closure hypothesis (Kepler, `J ≡ 1`, `β = 1`).** By
   `kepler_binet_orbits_closed` every solution of `u'' + u = 1` is `2π`-periodic, so all hypotheses
   of `bertrand_condition_of_orbit_closure` hold together; the conclusion is the known answer
   `10 α₂² + 9 β² α₃ = 0` with `α₂ = α₃ = 0`.
2. **Non-vacuity of `bertrand_of_all_orbit_closure` (inverse-square law `F = r⁻²`).** `F` is
   positive and `C⁴` on `(0, ∞)`, `3 + r F'/F = 1 > 0`, and about every circular orbit the
   normalized Binet equation is `v'' + v = 1` for `v > 0`, whose solutions all close.
-/

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics Filter Topology Asymptotics Set Real

example : 10 * ((0 : ℝ) / 2) ^ 2 + 9 * (1 : ℝ) ^ 2 * ((0 : ℝ) / 6) = 0 :=
  bertrand_condition_of_orbit_closure (J := fun _ => (1 : ℝ)) (J₁ := 0) (J₂ := 0) (J₃ := 0)
    (β := 1) (r := 1) one_pos (by norm_num) contDiffAt_const rfl
    ((isLittleO_zero (fun x : ℝ => x ^ 3) (𝓝 0)).congr (fun x => by ring) (fun _ => rfl))
    one_pos fun u u' hu hu' _ => ⟨1, one_pos, by
      simpa using kepler_binet_orbits_closed u u' hu hu'⟩

example : ∃ k : ℝ, 0 < k ∧ ((∀ r : ℝ, 0 < r → (r ^ 2)⁻¹ = k / r ^ (2 : ℕ)) ∨
    (∀ r : ℝ, 0 < r → (r ^ 2)⁻¹ = k * r)) := by
  have hderiv : ∀ r : ℝ, 0 < r → deriv (fun r : ℝ => (r ^ 2)⁻¹) r = -(2 * r) / (r ^ 2) ^ 2 := by
    intro r hr
    have h : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
      convert (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne') using 1; norm_num
    exact h.deriv
  refine bertrand_of_all_orbit_closure (F := fun r => (r ^ 2)⁻¹) (fun r hr => by positivity)
    ((contDiffOn_id.pow 2).inv fun r hr => pow_ne_zero 2 (ne_of_gt hr)) (fun r hr => ?_)
    fun r₀ hr₀ => ⟨1 / 2, by norm_num, fun u u' hu hu' hnear => ⟨1, one_pos, ?_⟩⟩
  · rw [hderiv r hr]
    have : 3 + r * (-(2 * r) / (r ^ 2) ^ 2) / (r ^ 2)⁻¹ = 1 := by
      field_simp; ring
    rw [this]; norm_num
  · have hpos : ∀ θ, 0 < u θ := fun θ => by
      have := (abs_lt.1 (hnear θ)).1; linarith
    have hu'' : ∀ θ, HasDerivAt u' (1 - u θ) θ := by
      intro θ
      convert hu' θ using 2
      have := (hpos θ).ne'
      field_simp
    simpa using kepler_binet_orbits_closed u u' hu hu''

end Coelestis.ClassicalMechanics.Test
