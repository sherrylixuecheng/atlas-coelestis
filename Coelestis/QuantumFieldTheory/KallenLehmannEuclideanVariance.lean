import Coelestis.QuantumFieldTheory.KallenLehmannEuclideanEffectiveEnergy

/-!
# QF-20 · Euclidean effective-energy slope for a finite positive spectrum

For a finite collection of real energies, take nonnegative spectral weights
with at least one positive weight. The Euclidean effective energy is the
weighted mean under exponential time tilting. Differentiating the mean
gives minus the variance under the same normalized weights. At every finite
time the slope is strictly negative exactly when the occupied spectrum
contains distinct energies. Degenerate occupied levels count as one energy.

The finite spectrum is supplied. The result leaves construction of a
continuum spectral measure and its Lorentz decomposition open.
Catalogue id: QF-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The central second moment under the time-tilted finite spectral law. -/
noncomputable def finiteEuclideanEnergyVariance {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (t : ℝ) : ℝ :=
  (∑ i, (E i - finiteEuclideanEffectiveEnergy E w t) ^ 2 * (w i * Real.exp (-(E i) * t))) /
    finiteEuclideanCorrelator E w t

private theorem correlator_pos {ι : Type*} [Fintype ι]
    (E w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) (t : ℝ) :
    0 < finiteEuclideanCorrelator E w t := by
  classical
  unfold finiteEuclideanCorrelator
  exact (mul_pos hj (Real.exp_pos _)).trans_le (Finset.single_le_sum
    (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ j))

/-- The effective-energy derivative is minus the variance at the same time. -/
theorem finite_euclidean_effective_energy_derivative {ι : Type*} [Fintype ι]
    (E w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) (t : ℝ) :
    HasDerivAt (finiteEuclideanEffectiveEnergy E w) (-finiteEuclideanEnergyVariance E w t) t := by
  classical
  let p (i : ι) : ℝ := w i * Real.exp (-(E i) * t)
  let C := finiteEuclideanCorrelator E w t
  let M := finiteEuclideanEffectiveEnergy E w t
  let S := ∑ i, E i * p i
  let T := ∑ i, E i ^ 2 * p i
  have hPos : 0 < C := correlator_pos E w hw j hj t
  have hMean : M = S / C := rfl
  have hTerm (i : ι) : HasDerivAt (fun s : ℝ => w i * Real.exp (-(E i) * s))
      (-(E i * p i)) t := by
    apply ((((hasDerivAt_id' t).const_mul (-(E i))).exp).const_mul (w i)).congr_deriv
    dsimp only [p]
    ring
  have hC : HasDerivAt (finiteEuclideanCorrelator E w) (-S) t := by
    change HasDerivAt (fun s : ℝ => ∑ i, w i * Real.exp (-(E i) * s)) (-S) t
    simpa only [S, Finset.sum_neg_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)
  have hTermWeighted (i : ι) : HasDerivAt
      (fun s : ℝ => E i * (w i * Real.exp (-(E i) * s))) (-(E i ^ 2 * p i)) t := by
    apply ((hTerm i).const_mul (E i)).congr_deriv
    ring
  have hS : HasDerivAt (fun s : ℝ => ∑ i, E i * (w i * Real.exp (-(E i) * s))) (-T) t := by
    simpa only [T, Finset.sum_neg_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTermWeighted i)
  have hCentral : (∑ i, (E i - M) ^ 2 * p i) = T - (2 * M) * S + M ^ 2 * C := by
    calc
      _ = ∑ i, (E i ^ 2 * p i - (2 * M) * (E i * p i) + M ^ 2 * p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          C, T, S, p, finiteEuclideanCorrelator]
  apply (hS.div hC hPos.ne').congr_deriv
  change ((-T) * C - S * (-S)) / C ^ 2 = -((∑ i, (E i - M) ^ 2 * p i) / C)
  rw [hCentral, hMean]
  field_simp [hPos.ne'] <;> ring

/-- Strictly negative slope is equivalent to two distinct occupied energies. -/
theorem finite_euclidean_effective_energy_deriv_neg_iff {ι : Type*} [Fintype ι]
    (E w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) (t : ℝ) :
    deriv (finiteEuclideanEffectiveEnergy E w) t < 0 ↔
      ∃ a b : ι, 0 < w a ∧ 0 < w b ∧ E a ≠ E b := by
  classical
  rw [(finite_euclidean_effective_energy_derivative E w hw j hj t).deriv, neg_lt_zero]
  let p (i : ι) : ℝ := w i * Real.exp (-(E i) * t)
  let C := finiteEuclideanCorrelator E w t
  let M := finiteEuclideanEffectiveEnergy E w t
  have hPos : 0 < C := correlator_pos E w hw j hj t
  change 0 < (∑ i, (E i - M) ^ 2 * p i) / C ↔ _
  constructor
  · intro hVar
    by_contra hDistinct
    have hLevel (i : ι) (hi : 0 < w i) : E i = E j := by
      by_contra hDifferent
      exact hDistinct ⟨i, j, hi, hj, hDifferent⟩
    have hMean : M = E j := by
      change (∑ i, E i * p i) / C = E j
      apply (div_eq_iff hPos.ne').2
      change (∑ i, E i * p i) = E j * (∑ i, p i)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < w i
      · rw [hLevel i hi]
      · simp [p, le_antisymm (le_of_not_gt hi) (hw i)]
    have hZero : (∑ i, (E i - M) ^ 2 * p i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : 0 < w i
      · simp [hMean, hLevel i hi]
      · simp [p, le_antisymm (le_of_not_gt hi) (hw i)]
    rw [hZero, zero_div] at hVar
    exact (lt_irrefl 0) hVar
  · rintro ⟨a, b, ha, hb, hLevels⟩
    have hOccupied : ∃ k : ι, 0 < w k ∧ E k ≠ M := by
      by_cases haM : E a = M
      · exact ⟨b, hb, fun hbM => hLevels (haM.trans hbM.symm)⟩
      · exact ⟨a, ha, haM⟩
    obtain ⟨k, hk, hkM⟩ := hOccupied
    have hTermPos : 0 < (E k - M) ^ 2 * p k :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hkM)) (mul_pos hk (Real.exp_pos _))
    have hTermLe : (E k - M) ^ 2 * p k ≤ ∑ i, (E i - M) ^ 2 * p i := by
      exact Finset.single_le_sum (f := fun i : ι => (E i - M) ^ 2 * p i)
        (fun i _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hw i) (Real.exp_pos _).le))
        (Finset.mem_univ k)
    exact div_pos (hTermPos.trans_le hTermLe) hPos

end Coelestis.QuantumFieldTheory
