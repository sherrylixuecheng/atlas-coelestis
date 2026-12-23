import Coelestis.ClassicalMechanics.LegendreHamilton
import Mathlib.Algebra.Order.Star.Real

/-!
# CM-07 · Tests for the Legendre transform of a natural Lagrangian

1. **The hypotheses can hold together** (the statements are not vacuous): the diagonal mass
   matrix `M = diag(2, 3)` is positive definite, and the free particle `q(t) = t c`, `v(t) = c`
   with `V = 0` satisfies both sides of `eulerLagrange_iff_hamilton`.
2. **Known answers**: for `M = diag(2, 3)` the Legendre map sends `v = (1, 1)` to `p = (2, 3)`;
   the Hamiltonian at that momentum (with `V = 0`) is `½ (2² / 2 + 3² / 3) = 5/2`, computed both
   from the definition with `M⁻¹ = diag(½, ⅓)` and from `p · v − L(q, v) = 5 − 5/2`.
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix

private noncomputable def M23 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]

private theorem M23_posDef : M23.PosDef :=
  PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

private theorem M23_inv : M23⁻¹ = diagonal ![1 / 2, 1 / 3] := by
  apply inv_eq_right_inv
  rw [M23, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal]

/-- Test 1: a free particle with `V = 0` satisfies the Euler–Lagrange side ... -/
private theorem free_particle_eulerLagrange (c : Fin 2 → ℝ) :
    ∀ t, HasDerivAt (fun s : ℝ => s • c) c t ∧
      HasDerivAt (fun s => partialSnd (naturalLagrangian M23 (fun _ => 0)) (s • c) c)
        (partialFst (naturalLagrangian M23 (fun _ => 0)) (t • c) c) t := by
  intro t
  refine ⟨by simpa using (hasDerivAt_id t).smul_const c, ?_⟩
  have hgrad : coordGradient (fun _ : Fin 2 → ℝ => (0 : ℝ)) (t • c) = 0 := by
    funext i; simp [coordGradient]
  simp only [naturalLagrangian_partialSnd M23_posDef, naturalLagrangian_partialFst, hgrad,
    neg_zero]
  exact hasDerivAt_const t (M23 *ᵥ c)

/-- ... and hence its Legendre image satisfies Hamilton's equations. -/
example (c : Fin 2 → ℝ) :
    ∀ t, HasDerivAt (fun s : ℝ => s • c)
        (partialSnd (naturalHamiltonian M23 (fun _ => 0)) (t • c) (M23 *ᵥ c)) t ∧
      HasDerivAt (fun _ : ℝ => M23 *ᵥ c)
        (-partialFst (naturalHamiltonian M23 (fun _ => 0)) (t • c) (M23 *ᵥ c)) t :=
  (eulerLagrange_iff_hamilton M23_posDef (fun _ => 0) (fun s => s • c) (fun _ => c)).mp
    (free_particle_eulerLagrange c)

/-- Test 2a: the Legendre map of `diag(2, 3)` sends `(1, 1)` to `(2, 3)`. -/
example (q : Fin 2 → ℝ) :
    partialSnd (naturalLagrangian M23 (fun _ => 0)) q ![1, 1] = ![2, 3] := by
  rw [naturalLagrangian_partialSnd M23_posDef]
  ext i; fin_cases i <;> simp [M23, mulVec, dotProduct, diagonal]

/-- Test 2b: from the definition, `H(q, (2, 3)) = ½ (4/2 + 9/3) = 5/2`. -/
example (q : Fin 2 → ℝ) : naturalHamiltonian M23 (fun _ => 0) q ![2, 3] = 5 / 2 := by
  rw [naturalHamiltonian, M23_inv]
  simp [mulVec, dotProduct, Fin.sum_univ_two, diagonal]
  norm_num

/-- Test 2c: the same value from the Legendre transform `p · v − L(q, v)` at `v = (1, 1)`. -/
example (q : Fin 2 → ℝ) :
    (M23 *ᵥ ![1, 1]) ⬝ᵥ ![1, 1] - naturalLagrangian M23 (fun _ => 0) q ![1, 1] = 5 / 2 := by
  simp [naturalLagrangian, M23, mulVec, dotProduct, Fin.sum_univ_two, diagonal]
  norm_num

/-- Test 2d: the sup characterization at `p = (2, 3)`: every `p · v − L(q, v)` is at most `5/2`. -/
example (q v : Fin 2 → ℝ) :
    ![2, 3] ⬝ᵥ v - naturalLagrangian M23 (fun _ => 0) q v ≤ 5 / 2 := by
  have h := (naturalHamiltonian_isGreatest M23_posDef (fun _ => 0) q ![2, 3]).2 ⟨v, rfl⟩
  have hH : naturalHamiltonian M23 (fun _ => 0) q ![2, 3] = 5 / 2 := by
    rw [naturalHamiltonian, M23_inv]
    simp [mulVec, dotProduct, Fin.sum_univ_two, diagonal]
    norm_num
  simpa [hH] using h

end Coelestis.ClassicalMechanics.Test
