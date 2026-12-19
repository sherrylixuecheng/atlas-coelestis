import ClassicalMechanics.Routh
import Mathlib.Tactic

/-!
# CM-24 · Reconstruction for a constant cyclic inertia

For a cyclic coordinate with momentum p = m y', m ≠ 0, the momentum
equation has a unique velocity. The cyclic coordinate is affine in time,
with its additive constant fixed by the initial position. This is the
constant-inertia case of reconstruction. It does not establish general
Hessian inversion or reconstruction for state-dependent cyclic inertia.
-/
namespace Coelestis.ClassicalMechanics

/-- For nonzero constant inertia the momentum equation determines a unique velocity. -/
theorem cyclic_quadratic_velocity (m p v : ℝ) (hm : m ≠ 0) :
    m * v = p ↔ v = p / m := by
  rw [eq_div_iff hm]
  ring_nf

/-- Integrating the constant cyclic velocity gives the unique differentiable
coordinate with prescribed initial value on the real line. -/
theorem cyclic_quadratic_reconstruction (m p y₀ : ℝ) (hm : m ≠ 0)
    (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (p / m) t) (h₀ : y 0 = y₀) :
    ∀ t, y t = y₀ + (p / m) * t := by
  have hd : Differentiable ℝ y := fun t => (hy t).differentiableAt
  have hf : Differentiable ℝ (fun s => y s - (p / m) * s) :=
    hd.sub (differentiable_id.const_mul _)
  have hz : ∀ t, deriv (fun s => y s - (p / m) * s) t = 0 := by
    intro t
    rw [deriv_fun_sub (hd t) (by fun_prop), (hy t).deriv]
    simp
  have hc := is_const_of_deriv_eq_zero hf hz
  intro t
  have h := hc t 0
  simp only [mul_zero, sub_zero, h₀] at h
  linarith

end Coelestis.ClassicalMechanics
