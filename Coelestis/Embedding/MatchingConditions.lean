import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-!
# EM-05 · Matching conditions for finite density-matrix embedding

The orbital-to-fragment map partitions a finite set of spin orbitals. Each impurity problem
supplies an energy and a one-particle density matrix on its fragment. The fragment block is
indexed in the original orbital basis; entries outside that block are unused. A common chemical
potential lowers each impurity energy by `μ` times its fragment population. At fixed bath,
correlation potential and admissible states, the two minimum-energy inequalities imply that
increasing `μ` cannot decrease the sum of fragment populations. Degenerate minimizers are allowed
at either of the two distinct values.

In the correlation-potential fit, the target fragment blocks are fixed and the low-level density
depends on the one-body matrix `h + u`. The squared fragment-block residual vanishes exactly at
an exact fit, and if one admissible exact fit exists, all global minimizers match exactly. Matching
even the diagonal suffices for total electron-number matching if the low-level trace has the
target value. These results neither require nor establish the existence of a matched chemical
potential or a joint self-consistent solution. They do not model rebuilding the bath during an
outer iteration. See Knizia and Chan (2013) and Wouters et al. (2016, §§4–5).
-/

open scoped BigOperators

namespace Coelestis.Embedding

variable {ι A : Type*} [Fintype ι]

/-- Population of a fragment: sum the real diagonal entries on its orbitals. -/
noncomputable def dmetFragmentPopulation [DecidableEq A]
    (fragment : ι → A) (a : A) (D : Matrix ι ι ℂ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => fragment p = a), (D p p).re

/-- Squared Frobenius discrepancy on the fragment blocks, each counted once. -/
noncomputable def dmetFragmentFitCost [DecidableEq A]
    (fragment : ι → A) (D : A → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) : ℝ :=
  ∑ p, ∑ q ∈ Finset.univ.filter (fun q => fragment p = fragment q),
    Complex.normSq (D (fragment p) p q - P p q)

/-- EM-05.1. At fixed impurity problems, the total fragment population is ordered between any
two selections of energy minimizers at strictly ordered chemical potentials. -/
theorem dmet_total_population_le_of_chemicalPotential_lt [Fintype A] [DecidableEq A]
    (fragment : ι → A) {X : A → Type*}
    (E : (a : A) → X a → ℝ) (D : (a : A) → X a → Matrix ι ι ℂ)
    (x y : (a : A) → X a) {μ ν : ℝ} (hμν : μ < ν)
    (hx : ∀ a z, E a (x a) - μ * dmetFragmentPopulation fragment a (D a (x a)) ≤
      E a z - μ * dmetFragmentPopulation fragment a (D a z))
    (hy : ∀ a z, E a (y a) - ν * dmetFragmentPopulation fragment a (D a (y a)) ≤
      E a z - ν * dmetFragmentPopulation fragment a (D a z)) :
    (∑ a, dmetFragmentPopulation fragment a (D a (x a))) ≤
      ∑ a, dmetFragmentPopulation fragment a (D a (y a)) := by
  apply Finset.sum_le_sum
  intro a _
  by_contra! hReverse
  have hProduct := mul_pos (sub_pos.mpr hμν) (sub_pos.mpr hReverse)
  linarith only [hx a (y a), hy a (x a), hProduct]

/-- EM-05.2. The squared fragment-block residual detects exact block matching. -/
theorem dmet_fitCost_eq_zero_iff [DecidableEq A]
    (fragment : ι → A) (D : A → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) :
    dmetFragmentFitCost fragment D P = 0 ↔
      ∀ p q, fragment p = fragment q → D (fragment p) p q = P p q := by
  unfold dmetFragmentFitCost
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))]
  simp only [Finset.mem_univ, true_implies, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _), Finset.mem_filter, true_and,
    Complex.normSq_eq_zero, sub_eq_zero]

/-- EM-05.3. If the admissible correlation potentials include an exact fit, global
least-squares minimization with fixed targets is equivalent to exact block matching.
The type `U` indexes admissible potentials, and `low` returns the low-level density. -/
theorem dmet_correlation_fit_iff_of_attainable [DecidableEq A] {U : Type*}
    (fragment : ι → A) (D : A → Matrix ι ι ℂ)
    (h : Matrix ι ι ℂ) (u : U → Matrix ι ι ℂ) (low : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (candidate : U)
    (hAttainable : ∃ v, ∀ p q, fragment p = fragment q →
      D (fragment p) p q = low (h + u v) p q) :
    (∀ v, dmetFragmentFitCost fragment D (low (h + u candidate)) ≤
      dmetFragmentFitCost fragment D (low (h + u v))) ↔
      ∀ p q, fragment p = fragment q →
        D (fragment p) p q = low (h + u candidate) p q := by
  have nonneg (v : U) : 0 ≤ dmetFragmentFitCost fragment D (low (h + u v)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  rw [← dmet_fitCost_eq_zero_iff]
  constructor
  · intro hMin
    obtain ⟨v, hv⟩ := hAttainable
    have hvZero := (dmet_fitCost_eq_zero_iff fragment D (low (h + u v))).mpr hv
    exact le_antisymm (hvZero ▸ hMin v) (nonneg candidate)
  · intro hZero v
    rw [hZero]
    exact nonneg v

/-- EM-05.4. Exact matching of the fragment diagonals gives the reference total electron count. -/
theorem dmet_total_population_of_diagonal_match [Fintype A] [DecidableEq A]
    (fragment : ι → A) (D : A → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) (N : ℝ)
    (hDiag : ∀ p, (D (fragment p) p p).re = (P p p).re)
    (hTrace : P.trace.re = N) :
    (∑ a, dmetFragmentPopulation fragment a (D a)) = N := by
  unfold dmetFragmentPopulation
  calc
    _ = ∑ a, ∑ p ∈ Finset.univ.filter (fun p => fragment p = a), (P p p).re := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (Finset.mem_filter.mp hp).2, hDiag]
    _ = P.trace.re := by
      rw [Finset.sum_fiberwise, Matrix.trace, Complex.re_sum]
      rfl
    _ = N := hTrace

end Coelestis.Embedding
