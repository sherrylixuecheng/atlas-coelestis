import Coelestis.ClassicalMechanics.CentralConfigurations

/-!
# Tests for CM-03 · Lagrange's equilateral central configuration

1. **The hypotheses can hold together**: the unit vectors `e₀, e₁, e₂` of `ℝ³` with masses
   `(1, 2, 3)` are pairwise `√2` apart, so they form an equilateral triangle of side `√2 > 0`
   with positive masses, and the theorem gives a central configuration with `λ = 6 G / √2³`.
2. **Known answer**: the total mass of `(1, 2, 3)` is `6`, and the centre of mass of
   `(1, 2, 3)` at `(e₀, e₁, e₂)` is `(1/6, 1/3, 1/2)`.
3. **Known answer**: on a line, unit masses at `0`, `1` and `2` with `G = 1` give the first body
   the acceleration `1/1² + 1/2² = 5/4` towards the others.
-/

namespace Coelestis.ClassicalMechanics.Test

open EuclideanSpace

/-- Masses `(1, 2, 3)`. -/
private noncomputable def masses : Fin 3 → ℝ := ![1, 2, 3]

/-- The three unit vectors of `ℝ³`, an equilateral triangle of side `√2`. -/
private noncomputable def unitTriangle : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![single 0 1, single 1 1, single 2 1]

private theorem masses_pos : ∀ i, 0 < masses i := by
  intro i; fin_cases i <;> norm_num [masses]

private theorem norm_single_sub_single (i j : Fin 3) (hij : i ≠ j) :
    ‖(single i 1 : EuclideanSpace ℝ (Fin 3)) - single j 1‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Witness: the hypotheses hold together, so the unit triangle is a central configuration. -/
private theorem unitTriangle_central (G : ℝ) : IsCentralConfiguration G masses unitTriangle :=
  isCentralConfiguration_of_equilateral G (Real.sqrt 2) masses unitTriangle masses_pos
    (by positivity)
    (norm_single_sub_single 0 1 (by decide))
    (norm_single_sub_single 1 2 (by decide))
    (norm_single_sub_single 2 0 (by decide))

/-- Known answer: the total mass of `(1, 2, 3)`. -/
example : totalMass masses = 6 := by
  norm_num [totalMass, masses, Fin.sum_univ_three]

/-- Known answer: the centre of mass of `(1, 2, 3)` at the unit vectors. -/
example : centreOfMass masses unitTriangle = (1 / 6 : ℝ) • single 0 1 + (1 / 3 : ℝ) • single 1 1
    + (1 / 2 : ℝ) • single 2 1 := by
  ext k
  fin_cases k <;>
    norm_num [centreOfMass, totalMass, masses, unitTriangle, Fin.sum_univ_three, PiLp.single_apply]

/-- Known answer: unit masses at `0`, `1`, `2` on a line, `G = 1`. -/
example : newtonAcceleration 1 ![1, 1, 1]
    ![(0 : EuclideanSpace ℝ (Fin 1)), single 0 1, (2 : ℝ) • single 0 1] 0
      = (5 / 4 : ℝ) • single 0 1 := by
  have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [newtonAcceleration, he, Finset.sum_pair (by decide)]
  simp [norm_smul]
  rw [smul_smul]
  nth_rewrite 1 [← one_smul ℝ (single 0 1 : EuclideanSpace ℝ (Fin 1))]
  rw [← add_smul]
  norm_num

end Coelestis.ClassicalMechanics.Test
