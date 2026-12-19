import LandauDamping.Limit.SourceApproximation.HeatStrongConvergence

/-! # Strong convergence of the full spatial and velocity cutoff -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

theorem Jeps_eq_Pieps_heatConvolution (eps : ℝ) (a : MixedCoeffField d d)
    (k : LatticeVec d) :
    Jeps eps a k = fun eta => (Pieps eps k : ℂ) * heatConvolution eps (a k) eta := by
  funext eta
  have hsubst : (∫ xi : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat eps (eta - xi) : ℂ) * a k xi) = heatConvolution eps (a k) eta := by
    let g : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun xi => (thetaepsHeat eps (eta - xi) : ℂ) * a k xi
    change (∫ xi, g xi) = _
    rw [← integral_sub_left_eq_self g volume eta]
    unfold heatConvolution
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun xi => by simp only [g, sub_sub_cancel]
  exact (Jeps_apply eps a k eta).trans (congrArg ((Pieps eps k : ℂ) * ·) hsubst)

theorem eventually_Pieps_eq_one (k : LatticeVec d) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), Pieps eps k = 1 := by
  have hn : 0 < latticeNorm k + 1 := by linarith [latticeNorm_nonneg k]
  have hnear : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), eps < 1 / (latticeNorm k + 1) :=
    (gt_mem_nhds (div_pos zero_lt_one hn)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hnear] with eps heps hnear
  apply Pieps_eq_one_of_le
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (show 0 < eps from heps)).mpr
  have h := (le_div_iff₀ hn).mp hnear.le
  nlinarith [show 0 < eps from heps]

theorem memLp_Jeps_fibre {eps : ℝ} (heps : 0 < eps)
    (a : MixedCoeffField d d) (k : LatticeVec d) (ha : MemLp (a k) 2 volume) :
    MemLp (Jeps eps a k) 2 volume := by
  rw [Jeps_eq_Pieps_heatConvolution]
  by_cases hk : latticeNorm k ≤ eps⁻¹
  · simpa [Pieps, hk] using memLp_heatConvolution heps ha
  · simp [Pieps, hk]

theorem eLpNorm_Jeps_sub_le {eps : ℝ} (heps : 0 < eps)
    (a : MixedCoeffField d d) (k : LatticeVec d) (ha : MemLp (a k) 2 volume) :
    eLpNorm (Jeps eps a k - a k) 2 volume ≤ eLpNorm (a k) 2 volume + eLpNorm (a k) 2 volume := by
  rw [Jeps_eq_Pieps_heatConvolution]
  by_cases hk : latticeNorm k ≤ eps⁻¹
  · simp only [Pieps, if_pos hk, Complex.ofReal_one, one_mul]
    exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add (eLpNorm_heatConvolution_le heps ha) le_rfl)
  · simp only [Pieps, if_neg hk, Complex.ofReal_zero, zero_mul]
    change eLpNorm (0 - a k) 2 volume ≤ _
    rw [zero_sub, eLpNorm_neg]
    exact le_add_self

theorem tendsto_eLpNorm_Jeps_sub_self (a : MixedCoeffField d d)
    (k : LatticeVec d) (ha : MemLp (a k) 2 volume) :
    Filter.Tendsto (fun eps => eLpNorm (Jeps eps a k - a k) 2 volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply (tendsto_eLpNorm_heatConvolution_sub_self ha).congr'
  filter_upwards [eventually_Pieps_eq_one k] with eps heps
  rw [Jeps_eq_Pieps_heatConvolution, heps]
  simp

theorem lintegral_enorm_sq_eq_eLpNorm_two_sq
    {A : Type*} [MeasurableSpace A] {mu : Measure A} (f : A → ℂ)
    (hf : AEStronglyMeasurable f mu) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂mu) = eLpNorm f 2 mu ^ 2 := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf).symm

/-- Dominated convergence over the lattice upgrades the fibre result to the whole coefficient
energy. No derivative or additional velocity moment is used. -/
theorem tendsto_weightedCoeffSq_Jeps_sub_one (a : MixedCoeffField d d)
    (ha : ∀ k, MemLp (a k) 2 volume)
    (hfin : weightedCoeffSq (fun _ _ => 1) (mixedCoeffUncurry a) ≠ ⊤) :
    Filter.Tendsto (fun eps => weightedCoeffSq (fun _ _ => 1)
      (mixedCoeffUncurry (fun k eta => Jeps eps a k eta - a k eta)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum : (∑' k, eLpNorm (a k) 2 volume ^ 2) ≠ ⊤ := by
    have heq : weightedCoeffSq (fun _ _ => 1) (mixedCoeffUncurry a) =
        ∑' k, eLpNorm (a k) 2 volume ^ 2 := by
      rw [weightedCoeffSq]
      refine tsum_congr fun k => ?_
      simpa only [ENNReal.ofReal_one, one_pow, one_mul, mixedCoeffUncurry_apply] using
        lintegral_enorm_sq_eq_eLpNorm_two_sq (a k) (ha k).aestronglyMeasurable
    rwa [heq] at hfin
  let F := fun eps k => eLpNorm (Jeps eps a k - a k) 2 volume ^ 2
  let bound := fun k => (4 : ℝ≥0∞) * eLpNorm (a k) 2 volume ^ 2
  have hbound : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ k ∂(Measure.count : Measure (LatticeVec d)), F eps k ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact Filter.Eventually.of_forall fun k => by
      have h := pow_le_pow_left' (eLpNorm_Jeps_sub_le heps a k (ha k)) 2
      change _ ≤ (4 : ℝ≥0∞) * _
      convert h using 1; ring
  have hboundfin : (∫⁻ k, bound k ∂(Measure.count : Measure (LatticeVec d))) ≠ ⊤ := by
    rw [lintegral_count]
    dsimp [bound]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) hsum
  have hlim : ∀ᵐ k ∂(Measure.count : Measure (LatticeVec d)),
      Filter.Tendsto (fun eps => F eps k) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
    Filter.Eventually.of_forall fun k => by
      simpa [F] using ENNReal.Tendsto.pow (n := 2)
        (tendsto_eLpNorm_Jeps_sub_self a k (ha k))
  have h := tendsto_lintegral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall fun eps => measurable_of_countable (F eps)) hbound hboundfin hlim
  rw [lintegral_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  rw [lintegral_count, weightedCoeffSq]
  refine tsum_congr fun k => ?_
  have hk := ((memLp_Jeps_fibre heps a k (ha k)).sub (ha k)).aestronglyMeasurable
  change eLpNorm (Jeps eps a k - a k) 2 volume ^ 2 =
    ∫⁻ eta, ENNReal.ofReal 1 ^ 2 * ‖Jeps eps a k eta - a k eta‖ₑ ^ 2
  simpa only [ENNReal.ofReal_one, one_pow, one_mul, Pi.sub_apply] using
    (lintegral_enorm_sq_eq_eLpNorm_two_sq _ hk).symm

end
end LandauDamping.Limit
