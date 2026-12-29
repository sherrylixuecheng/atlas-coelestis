import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import QuantumInfo.Entropy.Relative
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

/-!
# QI-111 · Joint convexity on a common support in the diagonal sector

Represent commuting diagonal states by nonnegative coordinate lists. Use the
closed perspective y (x/y) log(x/y), with the common zero-support value zero.
On shared support the two denominators are positive. Dividing by the
mixed denominator reduces joint convexity to the scalar convexity of x log x,
and summation gives the diagonal entropy inequality for rank-deficient states.
-/

namespace Coelestis.QuantumInformation

/-- Real-valued relative-entropy coordinate on (x ≥ 0, y > 0) or (x = y = 0).
Outside this domain the real-valued expression does not represent relative entropy. -/
noncomputable def diagonalRelativeTerm (x y : ℝ) : ℝ :=
  y * ((x / y) * Real.log (x / y))

/-- Convexity of one coordinate of the diagonal relative entropy. -/
theorem diagonal_relative_term_joint_convex {x y x' y' t : ℝ}
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : (0 < y ∧ 0 < y') ∨ (y = 0 ∧ y' = 0 ∧ x = 0 ∧ x' = 0)) :
    diagonalRelativeTerm ((1 - t) * x + t * x') ((1 - t) * y + t * y') ≤
      (1 - t) * diagonalRelativeTerm x y + t * diagonalRelativeTerm x' y' := by
  sorry

/-- Summing the scalar perspectives gives diagonal joint convexity on a common support. -/
theorem diagonal_relative_entropy_joint_convex {ι : Type*} [Fintype ι]
    (x y x' y' : ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : ∀ i, (0 < y i ∧ 0 < y' i) ∨
      (y i = 0 ∧ y' i = 0 ∧ x i = 0 ∧ x' i = 0)) :
    (∑ i, diagonalRelativeTerm ((1 - t) * x i + t * x' i) ((1 - t) * y i + t * y' i)) ≤
      (1 - t) * (∑ i, diagonalRelativeTerm (x i) (y i)) +
        t * (∑ i, diagonalRelativeTerm (x' i) (y' i)) := by
  sorry

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Restoring QI-19: joint convexity of `D(ρ‖σ) ∈ [0, ∞]` on all density matrices

Theory: for finitely many pairs of density matrices `(ρᵢ, σᵢ)` and weights `pᵢ ≥ 0` with
`Σ pᵢ = 1`, `D(Σ pᵢ ρᵢ ‖ Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ)` in `[0, ∞]`.

Setting: states are Physlib `MState d` on a finite type `d`; `D` is Physlib's `qRelativeEnt`
(`𝐃(ρ‖σ)`, valued in `ℝ≥0∞`), equal to `Tr ρ (log ρ - log σ)` when `ker σ ≤ ker ρ` and to `⊤`
otherwise. Weights enter as `ENNReal.ofReal pᵢ`, so a zero weight annihilates an infinite term.
No rank assumption is made on any state.

Proof sketch: if some `pᵢ > 0` has `ker σᵢ ⊄ ker ρᵢ`, the right side is `⊤`. Otherwise every
weighted pair satisfies the support condition, so does the mixture pair (`HermitianMat.ker_sum`),
and all values are finite. Transport the matrices to operators with `Matrix.toEuclideanCLM`, a
continuous star-algebra equivalence, so it commutes with `cfc Real.log` and preserves traces; then
Physlib's `⟪X, log X - log Y⟫` equals AxQMLib's `quantumRelativeEntropy`. AxQMLib's
`quantumRelativeEntropy_jointly_convex_sum_of_hasSupportLE` (joint convexity on the support
condition, obtained upstream from Lindblad's full-rank theorem by the `ε • 1` shift and a limit)
gives the real inequality over the positive weights, and `ENNReal.ofReal` carries it to `[0, ∞]`
using Physlib's nonnegativity `inner_log_sub_log_nonneg`.

Catalogue parent: QI-19.
-/

open Matrix

open scoped ComplexOrder InnerProductSpace RealInnerProductSpace

section RankDeficientJointConvexity

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Bridge: Physlib's `⟪X, log X - log Y⟫` is AxQMLib's real-valued relative entropy of the
operators `toEuclideanCLM X` and `toEuclideanCLM Y`. -/
theorem inner_log_sub_log_eq_quantumRelativeEntropy (X Y : HermitianMat d ℂ) :
    ⟪X, X.log - Y.log⟫ = ContinuousLinearMap.quantumRelativeEntropy
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) X.mat)
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) Y.mat) := by
  sorry

/-- Joint convexity of the quantum relative entropy `D(ρ‖σ) ∈ [0, ∞]` on all density matrices
(Lindblad 1974), with Physlib's `𝐃`, which is `+∞` exactly when `ker σ ⊄ ker ρ`. -/
theorem qRelativeEnt_jointly_convex {ι : Type*} [Fintype ι] (ρ σ : ι → MState d) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hSum : ∑ i, p i = 1) (ρMix σMix : MState d)
    (hρMix : ρMix.M = ∑ i, p i • (ρ i).M) (hσMix : σMix.M = ∑ i, p i • (σ i).M) :
    𝐃(ρMix‖σMix) ≤ ∑ i, ENNReal.ofReal (p i) * 𝐃(ρ i‖σ i) := by
  sorry

end RankDeficientJointConvexity

end Coelestis.QuantumInformation
