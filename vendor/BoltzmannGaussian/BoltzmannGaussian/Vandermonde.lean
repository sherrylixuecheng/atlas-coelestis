import BoltzmannGaussian.Subquadratic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Vandermonde extraction core

This file verifies both the finite-dimensional algebra and the complete filter/subsequence
argument behind Paper A's Vandermonde tail-extraction lemma.
-/

namespace BoltzmannGaussian

open Filter Matrix Topology

/-- Distinct preparation parameters give a Vandermonde matrix with trivial kernel. -/
theorem vandermondeKernelTrivial {n : ℕ} {δ : Fin n → ℝ}
    (hδ : Function.Injective δ) {a : Fin n → ℝ}
    (ha : Matrix.vandermonde δ *ᵥ a = 0) :
    a = 0 := by
  exact Matrix.eq_zero_of_mulVec_eq_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hδ) ha

/-- If the zeroth coefficient is one, not all evaluations at distinct parameters vanish. -/
theorem existsNonzeroVandermondeEvaluation {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : Function.Injective δ) {a : Fin (n + 1) → ℝ} (ha₀ : a 0 = 1) :
    ∃ k : Fin (n + 1), ∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a j ≠ 0 := by
  by_contra h
  push Not at h
  have hmul : Matrix.vandermonde δ *ᵥ a = 0 := by
    funext k
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using h k
  have hazero : a = 0 := vandermondeKernelTrivial hδ hmul
  have hzero : a 0 = 0 := congrFun hazero 0
  linarith

/-- If the zeroth coefficient is identically one, the distinct Vandermonde evaluations
cannot all converge to zero. -/
theorem vandermondeEvaluationsNotAllTendsto {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : Function.Injective δ) {a : ℝ → Fin (n + 1) → ℝ}
    (ha₀ : ∀ s, a s 0 = 1) :
    ¬ ∀ k, Tendsto
      (fun s : ℝ => ∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a s j)
      atTop (𝓝 0) := by
  intro hAll
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.vandermonde δ
  have hdet : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hδ
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let invM : Invertible M := Matrix.invertibleOfIsUnitDet M hunit
  let e := Matrix.toLinearEquiv' M invM
  let P : ℝ → Fin (n + 1) → ℝ := fun s k =>
    ∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a s j
  have hP : Tendsto P atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    exact hAll
  have hcont : Continuous e.symm :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  have hback : Tendsto (fun s => e.symm (P s)) atTop (𝓝 (e.symm 0)) :=
    hcont.continuousAt.tendsto.comp hP
  have heq : (fun s => e.symm (P s)) = a := by
    funext s
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply]
    change P s = M *ᵥ a s
    funext k
    simp [P, M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  have haT : Tendsto a atTop (𝓝 0) := by
    simpa [heq] using hback
  have hcoord : Tendsto (fun s => a s 0) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_pi_nhds.mp haT 0
  have hconst : Tendsto (fun _s : ℝ => (1 : ℝ)) atTop (𝓝 0) := by
    convert hcoord using 1
    funext s
    exact (ha₀ s).symm
  have hone : Tendsto (fun _s : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hconst hone)

/-- An asymptotically nonnegative quantity that does not converge to zero has a fixed
positive lower bound frequently. -/
theorem existsPositiveFrequentOfEventuallyNonnegative {ι : Type*} {l : Filter ι}
    [NeBot l] {P r : ι → ℝ}
    (hpos : ∀ᶠ x in l, 0 ≤ P x + r x)
    (hr : Tendsto r l (𝓝 0))
    (hP : ¬ Tendsto P l (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c ≤ P x + r x := by
  by_contra h
  push Not at h
  have hq : Tendsto (fun x => P x + r x) l (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro lower hlower
      filter_upwards [hpos] with x hx
      linarith
    · intro upper hupper
      exact h upper hupper
  have hPt : Tendsto P l (𝓝 0) := by
    simpa only [add_sub_cancel_right, sub_zero] using hq.sub hr
  exact hP hPt

/-- Complete frequent form of Paper A's Vandermonde tail-extraction lemma. -/
theorem vandermondeTailExtractionFrequently {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : Function.Injective δ) {a : ℝ → Fin (n + 1) → ℝ}
    (ha₀ : ∀ s, a s 0 = 1) {r : Fin (n + 1) → ℝ → ℝ}
    (hr : ∀ k, Tendsto (r k) atTop (𝓝 0))
    (hpos : ∀ k, ∀ᶠ s : ℝ in atTop,
      0 ≤ (∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a s j) + r k s) :
    ∃ k : Fin (n + 1), ∃ c : ℝ, 0 < c ∧
      ∃ᶠ s : ℝ in atTop,
        c ≤ (∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a s j) + r k s := by
  have hnotall := vandermondeEvaluationsNotAllTendsto hδ ha₀
  push Not at hnotall
  obtain ⟨k, hk⟩ := hnotall
  obtain ⟨c, hc, hfreq⟩ :=
    existsPositiveFrequentOfEventuallyNonnegative (hpos k) (hr k) hk
  exact ⟨k, c, hc, hfreq⟩

/-- Complete sequence form of Paper A's Vandermonde tail-extraction lemma. -/
theorem vandermondeTailExtractionSequence {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : Function.Injective δ) {a : ℝ → Fin (n + 1) → ℝ}
    (ha₀ : ∀ s, a s 0 = 1) {r : Fin (n + 1) → ℝ → ℝ}
    (hr : ∀ k, Tendsto (r k) atTop (𝓝 0))
    (hpos : ∀ k, ∀ᶠ s : ℝ in atTop,
      0 ≤ (∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a s j) + r k s) :
    ∃ k : Fin (n + 1), ∃ c : ℝ, ∃ s : ℕ → ℝ,
      0 < c ∧ Tendsto s atTop atTop ∧
      ∀ m, c ≤ (∑ j : Fin (n + 1), δ k ^ (j : ℕ) * a (s m) j) + r k (s m) := by
  obtain ⟨k, c, hc, hfreq⟩ := vandermondeTailExtractionFrequently hδ ha₀ hr hpos
  obtain ⟨s, hs, hbound⟩ := exists_seq_forall_of_frequently hfreq
  exact ⟨k, c, s, hc, hs, hbound⟩

end BoltzmannGaussian
