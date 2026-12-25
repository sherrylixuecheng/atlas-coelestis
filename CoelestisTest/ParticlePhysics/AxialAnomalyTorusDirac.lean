import Coelestis.ParticlePhysics.AxialAnomalyTorusDirac

/-!
# Tests for the planar Dirac operator on the magnetic torus (PP-10)

A witness that the hypotheses hold together (`K = 2π`, unit torus, one flux quantum), for which
`dim ker D̸₊ = 1`, `dim ker D̸₋ = 0`, and the smooth zero modes are one-dimensional with chirality
`+`. Known answers: `σ₁² = σ₂² = 1`; the commutator on the constant function `1` is `2K`; `a†`
annihilates the zero function.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics Complex

lemma unit_flux_dirac : 2 * Real.pi * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  push_cast; ring

/-- One flux quantum: index `1 − 0`. -/
example : Module.finrank ℂ (LinearMap.ker (torusDiracPlus (2 * Real.pi) 1 1)) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (torusDiracMinus (2 * Real.pi) 1 1)) = 0 :=
  ⟨(torus_dirac_index (by positivity) one_pos 1 one_pos unit_flux_dirac).1,
    (torus_dirac_index (by positivity) one_pos 1 one_pos unit_flux_dirac).2.1⟩

/-- One flux quantum: one smooth zero mode, of chirality `+`. -/
example : Module.finrank ℂ (LinearMap.ker (smoothDirac (2 * Real.pi) 1 1)) = 1 :=
  (smoothDirac_ker_finrank (by positivity) one_pos 1 one_pos unit_flux_dirac).2.1

/-- Known answer: `σ₁² = 1`. -/
example : pauliOne * pauliOne = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliOne, Matrix.mul_apply, Fin.sum_univ_two]

/-- Known answer: `σ₂² = 1`. -/
example : pauliTwo * pauliTwo = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Known answer: on the constant function `1`, `[a, a†]1 = 2K`. -/
example (K x y : ℝ) :
    landauLower K (landauRaise K fun _ _ => 1) x y - landauRaise K (landauLower K fun _ _ => 1) x y =
      2 * K := by
  have h := landau_commutator (K := K) (f := fun _ _ => (1 : ℂ)) contDiff_const x y
  simpa using h

/-- Known answer: `a†` annihilates the zero function. -/
example (K x y : ℝ) : landauRaise K (fun _ _ => 0) x y = 0 := by
  have hZero : Function.uncurry (fun (_ _ : ℝ) => (0 : ℂ)) = fun _ => 0 := rfl
  simp [landauRaise, partialX, partialY, hZero]

end CoelestisTest.ParticlePhysics
