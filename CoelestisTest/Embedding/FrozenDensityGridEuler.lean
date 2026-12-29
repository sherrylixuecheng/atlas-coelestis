import Coelestis.Embedding.FrozenDensityGridEuler
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the finite-grid frozen-density Euler equation

On a two-site grid with quadrature weights `(1, 2)`, the quadratic kinetic energy
of the total density is minimized at active density `(1, 2)` with frozen density
`(2, 4)` and active number `5`. The nonadditive term is nonzero.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

private def gridWeights : Fin 2 → ℝ := ![1, 2]

private def quadratic (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

private noncomputable def quadraticSlope (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (2 * x 0) • LinearMap.proj 0 + (2 * x 1) • LinearMap.proj 1

private theorem quadratic_hasDerivAt (x η : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => quadratic (x + t • η)) (quadraticSlope x η) 0 := by
  have hSite (i : Fin 2) :
      HasDerivAt (fun t : ℝ => x i + t * η i) (η i) 0 :=
    (hasDerivAt_mul_const (x := (0 : ℝ)) (η i)).const_add (x i)
  simpa [quadratic, quadraticSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using
    (((hSite 0).pow 2).fun_add ((hSite 1).pow 2))

/-- Known value of the nonadditive energy, from 45 - 5 - 20. -/
example : nonadditive quadratic ![1, 2] ![2, 4] = 20 := by
  norm_num [nonadditive, quadratic, Pi.add_apply]

/-- Both coordinate derivatives give the same chemical potential after quadrature normalization.
The local minimum and directional derivatives are supplied by this explicit quadratic example. -/
example :
    ∀ i : Fin 2,
      (quadraticSlope ![1, 2] (Pi.single i 1) +
        deriv (fun t : ℝ => nonadditive quadratic (![1, 2] + t • Pi.single i 1) ![2, 4]) 0) /
        gridWeights i = 6 := by
  have hWeight : ∀ i, 0 < gridWeights i := by
    intro i
    fin_cases i <;> norm_num [gridWeights]
  have hPositive : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := hWeight
  have hNumber : frozenGridNumber gridWeights ![1, 2] = 5 := by
    norm_num [frozenGridNumber, LinearMap.sum_apply, Fin.sum_univ_two, gridWeights]
  have hMin : IsMinOn (frozenEmbeddingEnergy quadratic (fun _ => 0) ![2, 4])
      (frozenGridAdmissible gridWeights 5) ![1, 2] := by
    intro x hx
    have hSum := hx.2
    norm_num [frozenGridNumber, LinearMap.sum_apply, Fin.sum_univ_two, gridWeights] at hSum
    change frozenEmbeddingEnergy quadratic (fun _ => 0) ![2, 4] ![1, 2] ≤
      frozenEmbeddingEnergy quadratic (fun _ => 0) ![2, 4] x
    norm_num [frozenEmbeddingEnergy, nonadditive, quadratic, Pi.add_apply]
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2)]
  obtain ⟨μ, hμ⟩ := frozen_density_grid_euler quadratic (fun _ => 0) gridWeights
    ![1, 2] ![2, 4] 5 (quadraticSlope ![1, 2]) (quadraticSlope (![1, 2] + ![2, 4])) 0
    hWeight hPositive hNumber (quadratic_hasDerivAt _) (quadratic_hasDerivAt _)
    (fun _ => hasDerivAt_const 0 0) hMin.isLocalMinOn
  simp only [LinearMap.zero_apply, add_zero] at hμ
  have hNad := nonadditive_hasDerivAt quadratic ![1, 2] ![2, 4] (Pi.single 0 1)
    (quadratic_hasDerivAt _ _) (quadratic_hasDerivAt _ _)
  have hValue := hμ 0
  rw [hNad.deriv] at hValue
  norm_num [quadraticSlope, gridWeights, Pi.add_apply, Pi.single_apply] at hValue
  intro i
  rw [hμ, ← hValue]

end Coelestis.Embedding
