import Coelestis.AMOPhysics.DiscreteGrossPitaevskiiPhase
import Mathlib.Tactic.FinCases

/-!
# Finite-lattice Gross–Pitaevskii phase and trap tests (AM-27)

Known answers: the chain hopping joins only neighbouring sites; the finite-difference harmonic
potential at the left wall of a three-point grid with `a = 1`, `ω = 2` is `3`. On the two-site
trap of `DiscreteGrossPitaevskiiGroundState` the complex amplitude `(3/5, 4i/5)` has energy
`263/625`, while `i` times the real ground state `(3/5, 4/5)` keeps the ground energy `-337/625`.
Non-vacuity: the hypotheses of the connected and harmonic-chain theorems hold together, and the
phase-rotated ground state is recognised as a minimizer.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.Test

open scoped BigOperators ComplexConjugate

example : chainHopping 2 (1 / 2) 0 1 = 1 / 2 := by
  simp [chainHopping]

example : chainHopping 2 (1 / 2) 0 2 = 0 := by
  simp [chainHopping]

example : fdHarmonicPotential 2 1 2 0 = 3 := by
  norm_num [fdHarmonicPotential]

private def hopping (i j : Fin 2) : ℝ := if i = j then 0 else 1

private noncomputable def trap : Fin 2 → ℝ := ![46 / 75, -53 / 100]

private noncomputable def ground : Fin 2 → ℝ := ![3 / 5, 4 / 5]

example : discreteGPEnergyComplex trap hopping 2
    ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ) * Complex.I] = 263 / 625 := by
  have h1 : ‖((3 / 5 : ℝ) : ℂ)‖ = 3 / 5 := Complex.norm_of_nonneg (by norm_num)
  have h2 : ‖((4 / 5 : ℝ) : ℂ) * Complex.I‖ = 4 / 5 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by norm_num)]
  have hre : ∀ x y : ℝ, (conj (x : ℂ) * ((y : ℂ) * Complex.I)).re = 0 := fun x y => by
    simp [Complex.mul_re]
  have hre' : ∀ x y : ℝ, (conj ((y : ℂ) * Complex.I) * (x : ℂ)).re = 0 := fun x y => by
    simp [Complex.mul_re]
  simp only [discreteGPEnergyComplex, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2, hre, hre', trap, hopping]
  norm_num

private theorem hopping_symm (i j : Fin 2) : hopping i j = hopping j i := by
  fin_cases i <;> fin_cases j <;> simp [hopping]

private theorem hopping_nonneg (i j : Fin 2) : 0 ≤ hopping i j := by
  by_cases hij : i = j <;> simp [hopping, hij]

private theorem hopping_connected (i j : Fin 2) :
    Relation.ReflTransGen (fun a b => 0 < hopping a b) i j := by
  by_cases hij : i = j
  · subst hij
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [hopping, hij])

example : discreteGPEnergyComplex trap hopping 2 (fun i => Complex.I * (ground i : ℂ)) =
    -(337 / 625 : ℝ) := by
  rw [discreteGPEnergyComplex_phase trap hopping 2 _ Complex.I Complex.norm_I,
    discreteGPEnergyComplex_ofReal]
  norm_num [discreteGPEnergy, Fin.sum_univ_two, trap, hopping, ground]

/-- The connected-lattice theorem applies to the two-site trap, and `i` times its ground state is a
complex minimizer. -/
example : ∃ u : Fin 2 → ℝ, (∀ i, 0 < u i) ∧
    discreteGPEnergyComplex trap hopping 2 (fun i => Complex.I * (u i : ℂ)) =
      discreteGPEnergyComplex trap hopping 2 (fun i => (u i : ℂ)) := by
  obtain ⟨u, hpos, hu, -, hmin⟩ :=
    discrete_gp_complex_ground_state trap hopping 2 hopping_symm hopping_nonneg
      hopping_connected (by norm_num)
  have hψ : ∑ i, ‖Complex.I * (u i : ℂ)‖ ^ 2 = 1 := by
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  exact ⟨u, hpos, (hmin _ hψ).2.mpr ⟨Complex.I, Complex.norm_I, rfl⟩⟩

/-- The three-point harmonic chain (nearest-neighbour hopping only) is connected, so its theorem
yields a positive normalized ground state. -/
example : ∃ u : Fin 3 → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 := by
  obtain ⟨u, hpos, hu, -⟩ := discrete_gp_harmonic_chain_ground_state 2 1 1 1 one_ne_zero one_pos
  exact ⟨u, hpos, hu⟩

example : Relation.ReflTransGen (fun a b => 0 < chainHopping 2 (1 / 2) a b) 0 2 :=
  chainHopping_connected 2 (1 / 2) (by norm_num) 0 2

/-- Sites `0` and `2` of the three-point chain are not joined directly, so the older
all-pairs hypothesis fails here while the connected theorem still applies. -/
example : ¬ ∀ i j : Fin 3, i ≠ j → 0 < chainHopping 2 (1 / 2) i j := by
  intro h
  have := h 0 2 (by decide)
  simp [chainHopping] at this

end Coelestis.AMOPhysics.Test
