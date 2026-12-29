import Coelestis.DFT.GorlingLevyDensity

/-! # Fixed-density first-order condition: witnesses and known answers (DF-19.7, DF-19.8)

DF-19.7: two levels, reference `g = 0`, one density observable `N = σₓ` with weight `u = 5`,
and the branch `ψ(λ) = (1, iλ)`. Its expectation `⟨ψ|σₓ|ψ⟩ = iλ − iλ = 0` is constant, so the
density is fixed although the first-order state `a = (0, i)` is nonzero. Known answer:
`(σₓ a)_0 = i`, whose real part is `0`.

DF-19.8: `e = (0, 1)`, `W = diag(2, 3)`, `U = diag(1, 0)` (one density observable with weight
`1`), `C = 0`; the constant state `(1, 0)` with `E(λ) = λ` is an exact intermediate-normalized
eigenpair branch with constant density, so all hypotheses hold together. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT FQChem.StatePrep.PerturbationTheory

/-- Witness for DF-19.7 with a nonzero first-order state. -/
example : ((∑ _r : Fin 1, ((5 : ℝ) : ℂ) • !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec
    ![0, Complex.I] 0).re = 0 :=
  gorlingLevy_density_response_of_branch (κ := Fin 1) 0 (fun _ => !![0, 1; 1, 0]) (fun _ => 5)
    _ rfl (fun _ => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (fun μ => ![1, Complex.I * μ]) ![0, Complex.I]
    (Filter.Eventually.of_forall fun μ => by simp)
    (fun i => by fin_cases i <;> simp)
    (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul Complex.I)
    (fun _ => Filter.Eventually.of_forall fun μ => by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_mul])

/-- Known answer for DF-19.7: `(σₓ a)_0 = i` for `a = (0, i)`. -/
example : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![0, Complex.I] 0 = Complex.I := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Witness for DF-19.8: every hypothesis holds together. -/
example : quadraticShift ![0, 1]
    ((!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℂ) - !![1, 0; 0, 0]) 0 =
    ((!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ((fun _ : ℝ => (0 : Fin 2 → ℂ)) 0) 0).re :=
  gorlingLevy_gl2_eq_interaction_response_of_branch (κ := Fin 1) ![0, 1] !![2, 0; 0, 3]
    !![1, 0; 0, 0] 0 0
    (fun i hi => by fin_cases i <;> simp_all)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (fun _ => !![1, 0; 0, 0]) (fun _ => 1) (by simp)
    (fun _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (fun _ => ![1, 0]) (fun _ => 0) 0 (fun μ => (μ : ℂ)) (fun _ => 1) 0
    (Filter.Eventually.of_forall fun μ i => by
      fin_cases i <;> simp [Fin.sum_univ_two] <;> ring)
    (Filter.Eventually.of_forall fun μ => by simp)
    (fun i => by fin_cases i <;> simp)
    (by simp)
    (Filter.Eventually.of_forall fun μ i => hasDerivAt_const μ _)
    (Filter.Eventually.of_forall fun μ => by simpa using (hasDerivAt_id' μ).ofReal_comp)
    (fun i => hasDerivAt_const 0 _)
    (hasDerivAt_const 0 (1 : ℂ))
    (fun _ => Filter.Eventually.of_forall fun μ => rfl)

end CoelestisTest.DFT
