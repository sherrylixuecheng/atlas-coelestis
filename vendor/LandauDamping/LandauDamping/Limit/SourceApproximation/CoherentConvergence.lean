import LandauDamping.Limit.Smoothing.MomentSum

namespace LandauDamping.Limit

open CylinderFourier FieldTrace MultiIndex PeriodicBox
open scoped Topology

variable {d : ℕ}

theorem tendsto_sepsDerivSymbol_zero {gamma : Fin d → ℕ} (hgamma : gamma ≠ 0)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun eps => Nonlinear.sepsDerivSymbol eps gamma k eta)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hn : 0 < ∑ j, gamma j := by
    rw [Finset.sum_pos_iff]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hgamma
    exact ⟨j, Finset.mem_univ _, Nat.pos_of_ne_zero hj⟩
  have hpow : Filter.Tendsto (fun eps : ℝ =>
      Hermite.hermiteSupConst gamma * eps ^ (∑ j, gamma j)) (𝓝[>] 0) (𝓝 0) := by
    have hId : Filter.Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hn.ne'] using (hId.pow (∑ j, gamma j)).const_mul (Hermite.hermiteSupConst gamma)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ hpow
  filter_upwards [self_mem_nhdsWithin] with eps heps
  rw [Nonlinear.sepsDerivSymbol_apply]
  refine (GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian gamma heps k eta).trans ?_
  have hexp : Real.exp (-(eps ^ 2) * mixedBracket k eta ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ eps ^ 2 * mixedBracket k eta ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  exact mul_le_of_le_one_right (mul_nonneg (Hermite.hermiteSupConst_nonneg gamma)
    (pow_nonneg heps.le _)) hexp

theorem tendsto_sepsMoment_pointwise (b : (Fin d → ℕ) → MixedCoeffField d d)
    (alpha : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun eps => sepsMoment eps b alpha k eta)
      (𝓝[>] (0 : ℝ)) (𝓝 (b alpha k eta)) := by
  rw [show b alpha k eta = ∑ gamma ∈ Finset.Iic alpha,
      if gamma = 0 then b alpha k eta else 0 by simp]
  simp only [sepsMoment_eq_finsetSum_term]
  refine tendsto_finsetSum _ ?_
  intro gamma hgamma
  by_cases hz : gamma = 0
  · subst gamma
    simp only [sepsMomentTerm_zero, Seps_apply, if_pos]
    unfold sepsSymbol
    have ht : Filter.Tendsto (fun eps : ℝ => Real.exp (-(eps ^ 2) * mixedBracket k eta ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun eps : ℝ => Real.exp (-(eps ^ 2) * mixedBracket k eta ^ 2)) := by
        fun_prop
      exact (hc.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    simpa using ht.ofReal.mul (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℝ => b alpha k eta) (𝓝[>] 0) (𝓝 (b alpha k eta)))
  · simp only [hz, if_false, sepsMomentTerm]
    simpa using ((tendsto_const_nhds.mul
      (tendsto_sepsDerivSymbol_zero hz k eta).ofReal).mul tendsto_const_nhds)

end LandauDamping.Limit
