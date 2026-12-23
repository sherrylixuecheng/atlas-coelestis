import Coelestis.SolidElectronic.WannierTwoColumnOrthogonalization

/-!
# BS-15 · Tests for the two-column Gram–Schmidt gauge

Non-vacuity: the constant columns `v = (1, 0)` and `w = (1, 1)` over one complex momentum
are entire, `v` never vanishes and `w` is never a multiple of `v`, so
`wannier_gram_two_column_real`, `wannier_gram_two_column_holomorphic` and
`wannier_gram_pair_differentiable` all apply. Known answers: the Gram pair of the two columns
is `1`, the residual of `(1, 1)` against `(1, 0)` is `(0, 1)`, and it is orthogonal to `v`.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.SolidElectronic

/-- Known answer: `⟨(1, 0), (1, 1)⟩ = 1`. -/
example (z : Fin 1 → ℂ) :
    wannierGramPair (fun _ => ![(1 : ℂ), 0]) (fun _ => ![1, 1]) z = 1 := by
  simp [wannierGramPair, Fin.sum_univ_two]

/-- Known answer: the shear of the orthonormal pair is removed. -/
example (z : Fin 2 → ℂ) :
    wannierGramResidual (fun _ => ![1, 0]) (fun _ => ![1, 1]) z = ![0, 1] := by
  funext i
  fin_cases i <;> simp [wannierGramResidual, wannierGramPair, Fin.sum_univ_two]

/-- Through `wannier_gram_residual_orthogonal` on the same columns. -/
example (z : Fin 1 → ℂ) :
    wannierGramPair (fun _ => ![(1 : ℂ), 0])
      (wannierGramResidual (fun _ => ![1, 0]) (fun _ => ![1, 1])) z = 0 :=
  wannier_gram_residual_orthogonal _ _ z

private theorem v_ne_zero : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private theorem w_not_multiple (c : ℂ) : (![(1 : ℂ), 1] : Fin 2 → ℂ) ≠ c • ![1, 0] :=
  fun h => by simpa using congrFun h 1

/-- Non-vacuity of the real-axis orthonormalization. -/
example := wannier_gram_two_column_real (d := Fin 1) (fun _ => ![(1 : ℂ), 0])
  (fun _ => ![1, 1]) (fun _ => 0) v_ne_zero w_not_multiple

/-- Non-vacuity of the holomorphy statement on the whole real locus. -/
example := wannier_gram_two_column_holomorphic (d := Fin 1) (fun _ => ![(1 : ℂ), 0])
  (fun _ => ![1, 1]) (fun _ => differentiable_const _) (fun _ => differentiable_const _)
  (fun _ => ⟨v_ne_zero, w_not_multiple⟩)

/-- Through `wannier_gram_pair_differentiable` for entire columns. -/
example : Differentiable ℂ
    (wannierGramPair (d := Fin 1) (fun _ => ![(1 : ℂ), 0]) (fun _ => ![1, 1])) :=
  wannier_gram_pair_differentiable _ _ (fun _ => differentiable_const _)
    (fun _ => differentiable_const _)

/-- A momentum-dependent first column `v(z) = (1, e^{i z₀})` and `w = (0, 1)`. -/
private noncomputable def vPhase (z : Fin 1 → ℂ) : Fin 2 → ℂ := ![1, Complex.exp (Complex.I * z 0)]

private theorem vPhase_ne_zero (z : Fin 1 → ℂ) : vPhase z ≠ 0 := fun h => by
  simpa [vPhase] using congrFun h 0

private theorem w01_not_multiple (z : Fin 1 → ℂ) (c : ℂ) :
    (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ c • vPhase z := fun h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [vPhase] at h0 h1
  rw [← h0, zero_mul] at h1
  exact one_ne_zero h1

/-- Real-axis orthonormalization with a dispersing column `v(x) = (1, e^{ix})`. -/
example := wannier_gram_two_column_real (d := Fin 1) vPhase (fun _ => ![0, 1]) (fun _ => 1)
  (vPhase_ne_zero _) (w01_not_multiple _)

end Coelestis.SolidElectronic
