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
  constructor
  · rintro rfl
    field_simp
  · rintro rfl
    field_simp

/-- Integrating the constant cyclic velocity gives the unique differentiable
coordinate with prescribed initial value on the real line. -/
theorem cyclic_quadratic_reconstruction (m p y₀ : ℝ) (hm : m ≠ 0)
    (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (p / m) t) (h₀ : y 0 = y₀) :
    ∀ t, y t = y₀ + (p / m) * t := by
  intro t
  -- The deviation from the affine motion has zero derivative everywhere.
  set g : ℝ → ℝ := fun s => y s - p / m * s with hg
  have hgd : ∀ s, HasDerivAt g 0 s := fun s => by
    have hlin : HasDerivAt (fun r : ℝ => p / m * r) (p / m) s := by
      simpa using (hasDerivAt_id s).const_mul (p / m)
    have hdiff : HasDerivAt g (p / m - p / m) s := (hy s).sub hlin
    rwa [sub_self] at hdiff
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) t 0
  simp only [hg, mul_zero, sub_zero, h₀] at hconst
  linarith

end Coelestis.ClassicalMechanics
