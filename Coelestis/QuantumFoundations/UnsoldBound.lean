import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger

/-!
# QM-20 · Unsöld closure bound

Use a finite orthonormal eigenbasis of the unperturbed Hamiltonian with real energies
`e` and ground index `g`. The Hermitian perturbation is `V`. A positive lower bound
`Δ` on every excitation energy ensures that the ground level is nondegenerate.

Closure identifies the sum of squared transition amplitudes out of the ground state with
the ground-state variance of `V`. Bounding each inverse excitation energy by `1 / Δ`
then bounds the magnitude of the second-order Rayleigh–Schrödinger coefficient.
This statement uses the formal coefficient from QM-06. The average-excitation-energy
approximation, eigenvalue-branch convergence and infinite-dimensional systems are outside its scope.
-/

namespace Coelestis.QuantumFoundations

open FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **QM-20.1.** The ground-state quadratic energy shift is nonpositive and its magnitude
is at most the ground-state variance of the perturbation divided by the gap lower bound. -/
theorem unsold_second_order_bound (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) (Δ : ℝ)
    (hHerm : V.IsHermitian) (hΔ : 0 < Δ) (hGap : ∀ i, i ≠ g → Δ ≤ e i - e g) :
    quadraticShift e V g ≤ 0 ∧
      |quadraticShift e V g| ≤ (((V * V) g g).re - (V g g).re ^ 2) / Δ := by
  have hDiag : (V g g).im = 0 :=
    Complex.conj_eq_iff_im.mp (hHerm.apply g g)
  have hVariance :
      ((V * V) g g).re - (V g g).re ^ 2 =
        ∑ i ∈ Finset.univ.erase g, Complex.normSq (V i g) := by
    have hMoment : ((V * V) g g).re = ∑ i, Complex.normSq (V i g) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hHerm.apply g i, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re]
    rw [hMoment, ← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
    simp [Complex.normSq_apply, hDiag, pow_two]
  have hNonpos : quadraticShift e V g ≤ 0 := by
    unfold quadraticShift
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hExc := hΔ.le.trans (hGap i (Finset.ne_of_mem_erase hi))
    exact div_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (by linarith)
  refine ⟨hNonpos, ?_⟩
  rw [abs_of_nonpos hNonpos, hVariance, quadraticShift, ← Finset.sum_neg_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hExc := hGap i (Finset.ne_of_mem_erase hi)
  rw [← div_neg, neg_sub, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) hΔ hExc

end Coelestis.QuantumFoundations
