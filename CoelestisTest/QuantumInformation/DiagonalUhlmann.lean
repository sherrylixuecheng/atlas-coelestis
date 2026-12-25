import Coelestis.QuantumInformation.DiagonalUhlmann

/-!
# Tests for QI-10 · diagonal Uhlmann overlap

Two outcomes, `p = (1/2, 1/2)` (maximally mixed qubit) and `q = (1, 0)` (pure `|0⟩⟨0|`), with
root fidelity `√(1/2)·√1 + √(1/2)·√0 = √(1/2)`.

**Known answer.** The aligned square-root purifications attain the overlap `√(1/2)`.

**Witness.** Explicit rows `P = (s e₀, s e₁)` with `s = √(1/2)` and `Q = (e₁, 0)` have the
diagonal marginals `p` and `q` (checked entry by entry), and their overlap `0` obeys the bound
`0 ≤ √(1/2)`; the bound is strict for this misaligned pair.
-/

open scoped BigOperators InnerProductSpace

namespace Coelestis.QuantumInformation.DiagonalUhlmannTest

open Coelestis.QuantumInformation

private noncomputable def pHalf : Fin 2 → ℝ := fun _ => 1 / 2
private noncomputable def qPure : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- **Known answer.** The attained diagonal fidelity is `√(1/2)`. -/
example : ∃ P Q : Fin 2 → EuclideanSpace ℂ (Fin 2), HasDiagonalMarginal pHalf P ∧
    HasDiagonalMarginal qPure Q ∧ ‖∑ i, ⟪P i, Q i⟫_ℂ‖ = Real.sqrt (1 / 2) := by
  obtain ⟨P, Q, hP, hQ, h⟩ := diagonal_purification_overlap_attained pHalf qPure
    (fun _ => by norm_num [pHalf]) (fun i => by fin_cases i <;> norm_num [qPure])
  refine ⟨P, Q, hP, hQ, ?_⟩
  rw [h, Fin.sum_univ_two]
  simp [pHalf, qPure]

private noncomputable def s : ℂ := (Real.sqrt (1 / 2) : ℝ)

private noncomputable def Prow (i : Fin 2) : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i s

private noncomputable def Qrow (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  if i = 0 then EuclideanSpace.single 1 1 else 0

private lemma s_norm_sq : ((‖s‖ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
  have h : ‖s‖ = Real.sqrt (1 / 2) := by
    rw [s, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma hP : HasDiagonalMarginal pHalf Prow := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Prow, pHalf, EuclideanSpace.inner_single_left, s_norm_sq]

private lemma hQ : HasDiagonalMarginal qPure Qrow := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Qrow, qPure]

/-- **Witness.** Misaligned purifications satisfy both marginal hypotheses; their overlap `0`
is strictly below the fidelity bound. -/
example : ‖∑ i, ⟪Prow i, Qrow i⟫_ℂ‖ = 0 ∧
    ‖∑ i, ⟪Prow i, Qrow i⟫_ℂ‖ ≤ Real.sqrt (1 / 2) ∧ 0 < Real.sqrt (1 / 2) := by
  have hb := diagonal_purification_overlap_le pHalf qPure Prow Qrow hP hQ
  have hzero : ‖∑ i, ⟪Prow i, Qrow i⟫_ℂ‖ = 0 := by
    simp [Fin.sum_univ_two, Prow, Qrow, EuclideanSpace.inner_single_left]
  refine ⟨hzero, ?_, by positivity⟩
  simpa [Fin.sum_univ_two, pHalf, qPure] using hb

end Coelestis.QuantumInformation.DiagonalUhlmannTest
