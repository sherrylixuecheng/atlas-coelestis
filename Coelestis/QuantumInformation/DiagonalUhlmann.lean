import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Diagonal Uhlmann overlap (QI-10)

For two density matrices diagonal in the same basis, express purifications as
finite families of ancillary row vectors with diagonal Gram matrices. By
Cauchy–Schwarz the overlap cannot exceed the sum of products of square roots
of corresponding diagonal entries. The aligned square-root purifications
attain the bound, including zero entries.
-/

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Coelestis.QuantumInformation

/-- The row vectors have the prescribed diagonal reduced density matrix. -/
def HasDiagonalMarginal {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (weight : ι → ℝ) (rows : ι → EuclideanSpace ℂ κ) : Prop :=
  ∀ i j, ⟪rows i, rows j⟫_ℂ = if i = j then (weight i : ℂ) else 0

/-- Any purifications of two diagonal states in a common ancillary space obey the fidelity bound. -/
theorem diagonal_purification_overlap_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] (p q : ι → ℝ)
    (P Q : ι → EuclideanSpace ℂ κ)
    (hP : HasDiagonalMarginal p P) (hQ : HasDiagonalMarginal q Q) :
    ‖∑ i, ⟪P i, Q i⟫_ℂ‖ ≤ ∑ i, Real.sqrt (p i) * Real.sqrt (q i) := by
  have hNorm {w : ι → ℝ} {A : ι → EuclideanSpace ℂ κ}
      (hA : HasDiagonalMarginal w A) (i : ι) : ‖A i‖ = Real.sqrt (w i) := by
    have hInner := hA i i
    rw [ite_eq_left rfl] at hInner
    have h : ‖A i‖ ^ 2 = w i := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
      exact RCLike.ofReal_re (K := ℂ) (w i)
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [← hNorm hP i, ← hNorm hQ i]
    exact norm_inner_le_norm _ _)

/-- Aligned ancillary basis rows attain the diagonal root fidelity. -/
theorem diagonal_purification_overlap_attained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∃ P Q : ι → EuclideanSpace ℂ ι, HasDiagonalMarginal p P ∧
      HasDiagonalMarginal q Q ∧
      ‖∑ i, ⟪P i, Q i⟫_ℂ‖ = ∑ i, Real.sqrt (p i) * Real.sqrt (q i) := by
  let rows (w : ι → ℝ) (i : ι) :=
    EuclideanSpace.single i (Real.sqrt (w i) : ℂ)
  have hInner (w v : ι → ℝ) (i j : ι) :
      ⟪rows w i, rows v j⟫_ℂ =
        if i = j then ((Real.sqrt (w i) * Real.sqrt (v j) : ℝ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      simp [rows, EuclideanSpace.inner_single_left]
    · simp [rows, EuclideanSpace.inner_single_left, hij, Ne.symm hij]
  have hMarginal (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : HasDiagonalMarginal w (rows w) := by
    intro i j
    rw [hInner]
    split_ifs with hij
    · subst j
      rw [← pow_two, Real.sq_sqrt (hw i)]
    · rfl
  refine ⟨rows p, rows q, hMarginal p hp, hMarginal q hq, ?_⟩
  have hOverlap : (∑ i, ⟪rows p i, rows q i⟫_ℂ) =
      ((∑ i, Real.sqrt (p i) * Real.sqrt (q i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hInner, ite_eq_left rfl]
  have hSum : 0 ≤ ∑ i, Real.sqrt (p i) * Real.sqrt (q i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hOverlap, Complex.norm_real, Real.norm_of_nonneg hSum]

end Coelestis.QuantumInformation
