import Coelestis.Electromagnetism.AbrahamLorentz

/-!
# Tests for EL-27 · Abraham–Lorentz radiation reaction force

1. **The hypotheses can hold together** (the statements are not vacuous): `ε₀ = c = r = 1` are
   positive; uniform circular motion `x(t) = cos t e₀ + sin t e₁` is `C³` and has `2π`-periodic
   velocity; the charge at rest satisfies the boundedness hypothesis with `M = 0`; `q = 1`,
   `ε₀ = c = 1` give a nonzero coefficient `K`.
2. **Known answers**:
   - `K = q²/(6π ε₀ c³)` is `1/(6π)` for `q = ε₀ = c = 1`;
   - the radiation-reaction force on a charge with constant jerk `x(t) = (t³/6) e₀` is `K e₀`;
   - with `m = K` (so `τ = 1`) the runaway trajectory has acceleration `e · a₀` at `t = 1`;
   - for uniform circular motion the work of the force over one period equals minus the radiated
     energy (EL-27.4 applied).
-/

namespace Coelestis.Electromagnetism.AbrahamLorentzTest

open Real Coelestis.Electromagnetism
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

/-- Uniform circular motion of unit radius and unit angular frequency. -/
private noncomputable def circular (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos t • e 0 + Real.sin t • e 1

example : ContDiff ℝ 3 circular := by
  unfold circular; fun_prop

example : Function.Periodic (deriv circular) (2 * π) := by
  intro t
  have h : (fun s => circular (s + 2 * π)) = circular :=
    funext fun s => by simp only [circular, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [← deriv_comp_add_const circular (2 * π) t, h]

/-- The constant-jerk trajectory `x(t) = (t³/6) e₀`. -/
private noncomputable def constantJerk (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (t ^ 3 / 6) • e 0

-- Arithmetic check only (uses no project definition or theorem): the positive constants used
-- for the hypotheses below. The witnesses of the theorems are the circular-orbit, constant-jerk
-- and runaway tests in this file.
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos, one_pos⟩

-- A charge at rest satisfies the boundedness hypothesis with `M = 0`.
example : ∀ t, |⟪deriv (deriv (fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin 3)))) t,
    deriv (fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin 3))) t⟫_ℝ| ≤ 0 := by
  intro t; simp

example : radiationReactionCoeff 1 1 1 = 1 / (6 * π) := by
  simp [radiationReactionCoeff]

example : radiationReactionCoeff 1 1 1 ≠ 0 := by
  simp [radiationReactionCoeff, Real.pi_ne_zero]

example (t : ℝ) :
    radiationReactionForce 1 1 1 constantJerk t =
      radiationReactionCoeff 1 1 1 • e 0 := by
  have h1 : deriv constantJerk = fun s => (s ^ 2 / 2) • e 0 := by
    funext s
    have := (((hasDerivAt_pow 3 s).div_const 6).smul_const (e 0))
    show deriv (fun y => (y ^ 3 / 6) • e 0) s = _
    rw [this.deriv]; congr 1; push_cast; ring
  have h2 : deriv (deriv constantJerk) = fun s => s • e 0 := by
    rw [h1]; funext s
    have := (((hasDerivAt_pow 2 s).div_const 2).smul_const (e 0))
    rw [this.deriv]; congr 1; push_cast; ring
  have h3 : deriv (deriv (deriv constantJerk)) = fun _ => e 0 := by
    rw [h2]; funext s
    have := (hasDerivAt_id' s).smul_const (e 0)
    rw [this.deriv, one_smul]
  rw [radiationReactionForce, h3]

-- Runaway with `m = K` (`τ = 1`): the acceleration at `t = 1` is `e a₀`.
example (a₀ : EuclideanSpace ℝ (Fin 3)) :
    deriv (deriv (runawayTrajectory
      (radiationReactionCoeff 1 1 1 / radiationReactionCoeff 1 1 1) a₀)) 1 = exp 1 • a₀ := by
  have hK : radiationReactionCoeff 1 1 1 ≠ 0 := by
    simp [radiationReactionCoeff, Real.pi_ne_zero]
  rw [(runawayTrajectory_solves hK hK a₀ 1).1, div_self hK, div_one]

-- Uniform circular motion: work over one period is minus the radiated energy.
example : ∫ t in (0 : ℝ)..0 + 2 * π,
      ⟪radiationReactionForce 1 1 1 circular t, deriv circular t⟫_ℝ =
    -∫ t in (0 : ℝ)..0 + 2 * π, larmorPower 1 1 1 1 (deriv (deriv circular) t) := by
  refine integral_radiationReaction_work_periodic one_pos one_pos one_pos
    (by unfold circular; fun_prop) (by positivity) ?_ 0
  intro t
  have h : (fun s => circular (s + 2 * π)) = circular :=
    funext fun s => by simp only [circular, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [← deriv_comp_add_const circular (2 * π) t, h]

end Coelestis.Electromagnetism.AbrahamLorentzTest
