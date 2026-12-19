import Coelestis.ClassicalMechanics.TwoBodyReduction
import Mathlib.Tactic.NormNum

/-!
# CM-49 · Tests for the two-body reduction

**Non-vacuity.** With masses `m₁ = 1`, `m₂ = 3` and no interaction (`F = 0`, which is central
with `f = 0`), the bodies at `r₁(t) = t e₁`, `r₂ = 0` with velocities `v₁ = e₁`, `v₂ = 0` form an
`IsTwoBodyMotion`, so all hypotheses of the dynamical theorems hold together, including the
positive masses and centrality. The same motion is produced by the converse theorem
`isTwoBodyMotion_of_reduced` from the centre of mass at rest at the origin and the relative motion
`r(t) = t e₁`; those hypotheses hold together as well.

**Known answers.** For `m₁ = 1`, `m₂ = 3`: `μ = 3/4`; the centre of mass of `(4, 0, 0)` and
`0` is `(1, 0, 0)`; with `v₁ = (4, 0, 0)`, `v₂ = 0` the kinetic energies are
`8 = 2 + 6` (`M|V|²/2 = 4 · 1 / 2`, `μ|v|²/2 = (3/4) · 16 / 2`).
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix

private def e₁ : Fin 3 → ℝ := ![1, 0, 0]

/-- A free relative motion: body 1 moves uniformly along `e₁`, body 2 rests at the origin. -/
private theorem free_isTwoBodyMotion :
    IsTwoBodyMotion 1 3 (fun _ => 0) (fun t => t • e₁) (fun _ => 0) (fun _ => e₁) (fun _ => 0) where
  hasDerivAt_pos₁ t := ((hasDerivAt_id t).smul_const e₁).congr_deriv (one_smul ℝ e₁)
  hasDerivAt_pos₂ t := hasDerivAt_const t (0 : Fin 3 → ℝ)
  hasDerivAt_mom₁ t := hasDerivAt_const t ((1 : ℝ) • e₁)
  hasDerivAt_mom₂ t := (hasDerivAt_const t ((3 : ℝ) • (0 : Fin 3 → ℝ))).congr_deriv (by simp)

/-- The hypotheses of the dynamical theorems hold together (positive masses, a central force and
a two-body motion): the relative angular momentum theorem applies. -/
example (t : ℝ) :
    twoBodyAngularMomentum (twoBodyReducedMass 1 3) (t • e₁ - 0) (e₁ - 0) =
      twoBodyAngularMomentum (twoBodyReducedMass 1 3) ((0 : ℝ) • e₁ - 0) (e₁ - 0) :=
  twoBody_relativeAngularMomentum_const (by norm_num) (by norm_num) (f := fun _ => 0)
    (fun x => by simp) free_isTwoBodyMotion t

/-- The hypotheses of the converse theorem hold together: centre of mass at rest at the origin,
relative motion `r(t) = t e₁` with no force. -/
example : IsTwoBodyMotion 1 3 (fun _ => 0)
    (fun t => (0 : Fin 3 → ℝ) + (3 / (1 + 3) : ℝ) • (t • e₁))
    (fun t => (0 : Fin 3 → ℝ) - (1 / (1 + 3) : ℝ) • (t • e₁))
    (fun _ => (0 : Fin 3 → ℝ) + (3 / (1 + 3) : ℝ) • e₁)
    (fun _ => (0 : Fin 3 → ℝ) - (1 / (1 + 3) : ℝ) • e₁) :=
  isTwoBodyMotion_of_reduced (m₁ := 1) (m₂ := 3) (by norm_num) (by norm_num)
    (R := fun _ => 0) (V := fun _ => 0) (r := fun t => t • e₁) (v := fun _ => e₁)
    (fun t => hasDerivAt_const t (0 : Fin 3 → ℝ)) (fun t => hasDerivAt_const t (0 : Fin 3 → ℝ))
    (fun t => ((hasDerivAt_id t).smul_const e₁).congr_deriv (one_smul ℝ e₁))
    (fun t => hasDerivAt_const t (twoBodyReducedMass 1 3 • e₁))

/-- Known answer: the reduced mass of `1` and `3` is `3/4`. -/
example : twoBodyReducedMass 1 3 = 3 / 4 := by norm_num [twoBodyReducedMass]

/-- Known answer: the centre of mass of `(4, 0, 0)` (mass 1) and `0` (mass 3) is `(1, 0, 0)`. -/
example : twoBodyCentreOfMass 1 3 ![4, 0, 0] 0 = ![1, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [twoBodyCentreOfMass]

/-- Known answers for the kinetic-energy split `8 = 2 + 6`. -/
example : twoBodyKineticEnergy 1 ![4, 0, 0] + twoBodyKineticEnergy 3 0 = 8 := by
  norm_num [twoBodyKineticEnergy, dotProduct, Fin.sum_univ_three]

example : twoBodyKineticEnergy (1 + 3) ![1, 0, 0] = 2 := by
  norm_num [twoBodyKineticEnergy, dotProduct, Fin.sum_univ_three]

example : twoBodyKineticEnergy (3 / 4) ![4, 0, 0] = 6 := by
  norm_num [twoBodyKineticEnergy, dotProduct, Fin.sum_univ_three]

end Coelestis.ClassicalMechanics.Test
