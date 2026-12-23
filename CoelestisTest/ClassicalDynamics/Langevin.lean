import Coelestis.ClassicalDynamics.Langevin

/-!
# Tests for MD-06 · Langevin dynamics has the Gibbs invariant measure

1. **The hypotheses can hold together** (the statements are not vacuous): the harmonic potential
   `U(q) = q²/2` with `m = β = γ = 1` is differentiable, so `L* exp(−βH) = 0` applies; likewise on
   `ℝ³` with `U(r) = ‖r‖²`, and the equipartition theorem applies for `m = 2`, `β = 1`.
2. **Known answer**: at the minimum of the harmonic well, `(q, p) = (0, 0)`, the Gibbs density is
   `exp(0) = 1`; equipartition gives `⟨p²⟩ = m/β = 2` for `m = 2`, `β = 1`.
3. **The operator is not trivially zero**: the Liouville part sends `ρ(q, p) = q` (not a function
   of `H`) to `−p/m`, and the friction-plus-noise part sends `ρ = 1` (not of Maxwell form) to `γ`.
   So stationarity of `exp(−βH)` is a genuine cancellation.
-/

namespace Coelestis.ClassicalDynamics.LangevinTest

open Coelestis.ClassicalDynamics

/-- The harmonic potential `U(q) = q²/2`. -/
private noncomputable def harmonic (q : ℝ) : ℝ := q ^ 2 / 2

private lemma harmonic_differentiable : Differentiable ℝ harmonic := by
  unfold harmonic; fun_prop

/-- Test 1a: one degree of freedom, harmonic well, `m = β = γ = 1`. -/
example (q p : ℝ) : kramersOp 1 1 1 harmonic (langevinGibbs 1 1 harmonic) q p = 0 :=
  kramersOp_langevinGibbs_eq_zero one_ne_zero one_ne_zero 1 harmonic_differentiable q p

/-- Test 1b: three degrees of freedom, `U(r) = ‖r‖²`, `m = 2`, `β = 3`, `γ = 5`. -/
example (q p : EuclideanSpace ℝ (Fin 3)) :
    kramersOpEuclid 2 5 3 (fun s : EuclideanSpace ℝ (Fin 3) => ‖s‖ ^ 2)
      (langevinGibbsEuclid 2 3 (fun s => ‖s‖ ^ 2)) q p = 0 := by
  have hU : Differentiable ℝ (fun s : EuclideanSpace ℝ (Fin 3) => ‖s‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num)
  exact kramersOpEuclid_langevinGibbs_eq_zero two_ne_zero three_ne_zero 5 hU q p

/-- Test 2a: the Gibbs density at the bottom of the harmonic well is `1`. -/
example : langevinGibbs 1 1 harmonic 0 0 = 1 := by
  simp [langevinGibbs, langevinHamiltonian, harmonic]

/-- Test 2b: equipartition, `⟨p²⟩ = m/β = 2` for `m = 2`, `β = 1`. -/
example : ∫ p, p ^ 2 * (Real.exp (-1 * (p ^ 2 / (2 * 2))) / Real.sqrt (2 * Real.pi * 2 / 1)) =
    2 := by
  rw [maxwell_second_moment (by norm_num : (0 : ℝ) < 2) one_pos]
  norm_num

/-- Test 3a: the Liouville part does not annihilate `ρ(q, p) = q`: it gives `−p/m`. -/
example (m : ℝ) (q p : ℝ) : liouvilleOp m harmonic (fun q' _ => q') q p = -(p / m) := by
  simp [liouvilleOp]

/-- Test 3b: the friction-plus-noise part does not annihilate `ρ = 1`: it gives `γ`. -/
example (m γ β q p : ℝ) : frictionNoiseOp m γ β (fun _ _ => 1) q p = γ := by
  simp [frictionNoiseOp]

end Coelestis.ClassicalDynamics.LangevinTest
