import Coelestis.QuantumInformation.HolevoBornTrace

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

example (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    holevoOutcome (fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℂ)) A () = 0 := by
  rw [holevo_outcome_trace _ (fun _ => Matrix.PosSemidef.zero)]
  simp

/-! Non-degenerate instance: the computational-basis POVM `{|0⟩⟨0|, |1⟩⟨1|}` on `ℂ²`
and the mixed state `ρ = diag(1/3, 2/3)`. Known answers: the outcome probabilities are
`1/3` and `2/3`, and `holevo_outcome_law` confirms they form a probability law. -/

private def hbM (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (Pi.single k 1)

private noncomputable def hbρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1 / 3, 2 / 3]

private noncomputable def hbA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap hbρ.toEuclideanLin

private lemma hbM_psd (k : Fin 2) : (hbM k).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [h])

private lemma hbM_sum : ∑ k, hbM k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hbM]

private lemma trace_toEuclideanLin (X : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ _ X.toEuclideanLin = X.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
    LinearMap.toMatrix_toLin]

private lemma hb_outcome (k : Fin 2) :
    holevoOutcome hbM hbA k = (Matrix.trace (hbρ * hbM k)).re := by
  rw [holevo_outcome_trace hbM hbM_psd, hbA, LinearMap.coe_toContinuousLinearMap,
    ← Matrix.toLpLin_mul_same, trace_toEuclideanLin]

example : holevoOutcome hbM hbA 0 = 1 / 3 := by
  rw [hb_outcome]
  simp [hbρ, hbM, Matrix.trace, Fin.sum_univ_two]

example : holevoOutcome hbM hbA 1 = 2 / 3 := by
  rw [hb_outcome]
  simp [hbρ, hbM, Matrix.trace, Fin.sum_univ_two]

example : (∀ k, 0 ≤ holevoOutcome hbM hbA k) ∧ ∑ k, holevoOutcome hbM hbA k = 1 :=
  holevo_outcome_law hbM hbM_psd hbM_sum hbA
    (by
      rw [hbA, LinearMap.isPositive_toContinuousLinearMap_iff,
        Matrix.isPositive_toEuclideanLin_iff]
      refine Matrix.PosSemidef.diagonal (fun i => ?_)
      fin_cases i
      · show (0 : ℂ) ≤ 1 / 3
        rw [Complex.nonneg_iff]
        norm_num
      · show (0 : ℂ) ≤ 2 / 3
        rw [Complex.nonneg_iff]
        norm_num)
    (by
      rw [hbA, LinearMap.coe_toContinuousLinearMap, trace_toEuclideanLin]
      simp [hbρ, Matrix.trace, Fin.sum_univ_two]
      norm_num)

end Coelestis.QuantumInformation
