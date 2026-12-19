import Mathlib

/-!
# NE-19 · Radial collision invariants characterize Maxwell weights

A radial logarithm of a positive distribution depends only on kinetic
energy in the drift frame. The collision from ((√a, √b), 0) to
((√a, 0), (0, √b)) conserves momentum and energy. It forces additivity
of the radial logarithm after subtracting its value at zero.
Differentiability then makes the logarithm affine on nonnegative
energies. Integrable Maxwell distributions need a negative slope.
The unrestricted nonradial classification requires another argument.
-/

set_option autoImplicit false
open Set intervalIntegral

namespace Coelestis.Nonequilibrium

def radialCollisionEnergy (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem radial_collision_invariant_affine (F F' : ℝ → ℝ)
    (hd : ∀ e, HasDerivAt F (F' e) e)
    (hcoll : ∀ u v a b : ℝ × ℝ, u + v = a + b →
      radialCollisionEnergy u + radialCollisionEnergy v =
        radialCollisionEnergy a + radialCollisionEnergy b →
      F (radialCollisionEnergy u) + F (radialCollisionEnergy v) =
        F (radialCollisionEnergy a) + F (radialCollisionEnergy b))
    (x : ℝ) (hx : 0 ≤ x) :
    F x = F 0 + F' 0 * x := by
  have hadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      F (a + b) + F 0 = F a + F b := by
    have h := hcoll (Real.sqrt a, Real.sqrt b) (0, 0)
      (Real.sqrt a, 0) (0, Real.sqrt b) (by ext <;> simp)
      (by simp [radialCollisionEnergy, Real.sq_sqrt ha, Real.sq_sqrt hb])
    simpa [radialCollisionEnergy, Real.sq_sqrt ha, Real.sq_sqrt hb] using h
  have hslope (a : ℝ) (ha : 0 ≤ a) : F' a = F' 0 := by
    have H₁ : HasDerivWithinAt (fun s : ℝ => F (a + s) + F 0) (F' a) (Ici 0) 0 := by
      have hh := (hd (a + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add a)
      simpa [Function.comp_def] using (hh.add_const (F 0)).hasDerivWithinAt
    have H₂ : HasDerivWithinAt (fun s : ℝ => F (a + s) + F 0) (F' 0) (Ici 0) 0 := by
      apply ((hd 0).const_add (F a)).hasDerivWithinAt.congr
      · intro s hs
        exact hadd a s ha hs
      · simp [add_comm]
    rw [← H₁.derivWithin (uniqueDiffWithinAt_Ici 0),
      ← H₂.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hFTC : (∫ _e in (0 : ℝ)..x, F' 0) = F x - F 0 := by
    apply integral_eq_sub_of_hasDerivAt _ (continuous_const.intervalIntegrable _ _)
    intro e he
    have hnonneg : 0 ≤ e := by
      rw [uIcc_of_le hx] at he
      exact he.1
    rw [← hslope e hnonneg]
    exact hd e
  rw [integral_const, smul_eq_mul, sub_zero] at hFTC
  linarith

end Coelestis.Nonequilibrium
