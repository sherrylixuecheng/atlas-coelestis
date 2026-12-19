import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Pulay DIIS for a finite residual history (MF-19)

A finite nonempty history of residuals lives in a real inner-product space. DIIS minimizes
the squared norm of their affine combination. The Gram matrix is positive on nonzero
zero-sum coefficient directions under affine independence. The bordered linear system
then has trivial kernel, and orthogonality gives the exact increase away from its solution.
The statements concern a single history and make no assertion about SCF convergence.
-/

open scoped BigOperators Matrix InnerProductSpace

namespace Coelestis.MeanField

set_option autoImplicit false

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual for a given set of mixing coefficients. -/
noncomputable def diisMix (residual : ι → E) (coeff : ι → ℝ) : E :=
  ∑ i, coeff i • residual i

/-- Gram matrix of the residual history. -/
noncomputable def diisGram (residual : ι → E) : Matrix ι ι ℝ :=
  fun i j => ⟪residual i, residual j⟫_ℝ

/-- The bordered system in the convention `Bc = λ 1`, `∑ c = 1`. -/
def IsDIISSolution (residual : ι → E) (solution : (ι → ℝ) × ℝ) : Prop :=
  (diisGram residual).mulVec solution.1 = (fun _ => solution.2) ∧ ∑ i, solution.1 i = 1


private theorem diis_mix_eq_zero_imp_zero (residual : ι → E)
    (hIndependent : AffineIndependent ℝ residual) (direction : ι → ℝ)
    (hSum : ∑ i, direction i = 0) (hMix : diisMix residual direction = 0) :
    direction = 0 := by
  funext i
  apply (affineIndependent_iff_of_fintype ℝ residual).mp hIndependent direction hSum _ i
  rwa [Finset.weightedVSub_eq_linear_combination _ hSum]

private theorem diis_gram_row (residual : ι → E) (coeff : ι → ℝ) (i : ι) :
    (diisGram residual).mulVec coeff i = ⟪residual i, diisMix residual coeff⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, diisGram, diisMix, inner_sum, real_inner_smul_right, mul_comm]

private theorem diis_inner_mix (residual : ι → E) (left right : ι → ℝ) :
    ⟪diisMix residual left, diisMix residual right⟫_ℝ =
      ∑ i, left i * (diisGram residual).mulVec right i := by
  simp only [diis_gram_row]
  conv_lhs => rw [diisMix, sum_inner]
  simp only [real_inner_smul_left]

private theorem diis_mix_add (residual : ι → E) (left right : ι → ℝ) :
    diisMix residual (left + right) = diisMix residual left + diisMix residual right := by
  simp only [diisMix, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem diis_mix_smul (residual : ι → E) (a : ℝ) (coeff : ι → ℝ) :
    diisMix residual (a • coeff) = a • diisMix residual coeff := by
  simp only [diisMix, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private noncomputable def diisBordered (residual : ι → E) :
    ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) where
  toFun pair := ((fun i => (diisGram residual).mulVec pair.1 i - pair.2), ∑ i, pair.1 i)
  map_add' left right := by
    apply Prod.ext
    · funext i
      change (diisGram residual).mulVec (left.1 + right.1) i - (left.2 + right.2) =
        ((diisGram residual).mulVec left.1 i - left.2) +
          ((diisGram residual).mulVec right.1 i - right.2)
      simp only [diis_gram_row, diis_mix_add, inner_add_right]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a pair := by
    apply Prod.ext
    · funext i
      change (diisGram residual).mulVec (a • pair.1) i - a * pair.2 =
        a * ((diisGram residual).mulVec pair.1 i - pair.2)
      simp only [diis_gram_row, diis_mix_smul, real_inner_smul_right, mul_sub]
    · change (∑ i, a * pair.1 i) = a * ∑ i, pair.1 i
      rw [Finset.mul_sum]

private theorem diis_bordered_target (residual : ι → E) (pair : (ι → ℝ) × ℝ) :
    diisBordered residual pair = (0, 1) ↔ IsDIISSolution residual pair := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, congrArg Prod.snd h⟩
    exact sub_eq_zero.mp (congrFun (congrArg Prod.fst h) i)
  · intro h
    apply Prod.ext
    · funext i
      exact sub_eq_zero.mpr (congrFun h.1 i)
    · exact h.2

/-- The Gram quadratic form is strictly positive on nonzero feasible directions. -/
theorem diis_gram_pos (residual : ι → E) (hIndependent : AffineIndependent ℝ residual)
    (direction : ι → ℝ) (hSum : ∑ i, direction i = 0) (hDirection : direction ≠ 0) :
    0 < ∑ i, direction i * (diisGram residual).mulVec direction i := by
  rw [← diis_inner_mix]
  apply real_inner_self_pos.mpr
  exact fun h => hDirection (diis_mix_eq_zero_imp_zero residual hIndependent direction hSum h)

/-- Affine independence gives a unique pair of mixing coefficients and multiplier. -/
theorem diis_existsUnique_solution [Nonempty ι] (residual : ι → E)
    (hIndependent : AffineIndependent ℝ residual) :
    ∃! solution, IsDIISSolution residual solution := by
  have hInjective : Function.Injective (diisBordered residual) := by
    apply (injective_iff_map_eq_zero (diisBordered residual)).mpr
    intro pair hZero
    have hSum : ∑ i, pair.1 i = 0 := congrArg Prod.snd hZero
    have hRow : ∀ i, (diisGram residual).mulVec pair.1 i = pair.2 :=
      fun i => sub_eq_zero.mp (congrFun (congrArg Prod.fst hZero) i)
    have hCoeffs : pair.1 = 0 := by
      by_contra hNonzero
      have hPos := diis_gram_pos residual hIndependent pair.1 hSum hNonzero
      simp only [hRow, ← Finset.sum_mul, hSum, zero_mul, lt_irrefl] at hPos
    have hMultiplier : pair.2 = 0 := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      simpa [hCoeffs, diis_gram_row, diisMix] using (hRow i).symm
    exact Prod.ext hCoeffs hMultiplier
  obtain ⟨solution, hSolution⟩ :=
    (LinearMap.injective_iff_surjective.mp hInjective) (0, 1)
  exact ⟨solution, (diis_bordered_target residual solution).mp hSolution,
    fun pair hPair => hInjective ((diis_bordered_target residual pair).mpr hPair |>.trans
      hSolution.symm)⟩

/-- Orthogonality gives the exact excess squared residual norm for any affine trial. -/
theorem diis_objective_difference (residual : ι → E) (solution : (ι → ℝ) × ℝ)
    (hSolution : IsDIISSolution residual solution) (trial : ι → ℝ)
    (hTrial : ∑ i, trial i = 1) :
    ‖diisMix residual trial‖ ^ 2 =
      ‖diisMix residual solution.1‖ ^ 2 + ‖diisMix residual (trial - solution.1)‖ ^ 2 := by
  have hSum : ∑ i, (trial - solution.1) i = 0 := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, hTrial, hSolution.2]
  have hOrthogonal :
      ⟪diisMix residual (trial - solution.1), diisMix residual solution.1⟫_ℝ = 0 := by
    simp only [diis_inner_mix, hSolution.1, ← Finset.sum_mul, hSum, zero_mul]
  have hMix : diisMix residual (trial - solution.1) + diisMix residual solution.1 =
      diisMix residual trial := by
    rw [← diis_mix_add, sub_add_cancel]
  rw [← hMix, ← real_inner_self_eq_norm_sq, real_inner_add_add_self, hOrthogonal,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_comm]

/-- Every other affine coefficient vector has a strictly larger squared residual norm. -/
theorem diis_strict_minimum (residual : ι → E) (hIndependent : AffineIndependent ℝ residual)
    (solution : (ι → ℝ) × ℝ) (hSolution : IsDIISSolution residual solution)
    (trial : ι → ℝ) (hTrial : ∑ i, trial i = 1) (hDifferent : trial ≠ solution.1) :
    ‖diisMix residual solution.1‖ ^ 2 < ‖diisMix residual trial‖ ^ 2 := by
  have hSum : ∑ i, (trial - solution.1) i = 0 := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, hTrial, hSolution.2]
  have hNonzero : diisMix residual (trial - solution.1) ≠ 0 := by
    intro hMix
    exact hDifferent (sub_eq_zero.mp
      (diis_mix_eq_zero_imp_zero residual hIndependent _ hSum hMix))
  rw [diis_objective_difference residual solution hSolution trial hTrial]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hNonzero))

end Coelestis.MeanField
