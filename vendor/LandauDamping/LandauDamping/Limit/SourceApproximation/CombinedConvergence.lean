import LandauDamping.Limit.SourceApproximation.CutoffWeightedConvergence
import LandauDamping.Limit.SourceApproximation.CoherentNormConvergence
import LandauDamping.Limit.Smoothing.MomentSum
import LandauDamping.Limit.Profile.AlgebraMoment

/-! # Carrier facts for combined source approximation -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- At every retained moment, the cutoff error is measurable and has finite mass at any fixed
polynomial weight.  This is the carrier needed to apply coherent smoothing to the cutoff datum. -/
theorem cutoffDifference_retained_carrier (P : LDParameters d)
    {q mu eps : ℝ} (hq : 0 ≤ q) (hmu : 0 < mu) (hmu1 : mu ≤ P.lam1)
    (heps : 0 < eps) (heps1 : eps ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hmem : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      ∀ k, MemLp (b alpha k) 2 volume)
    (hfin : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤) :
    (∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha))
        (coeffMeasure d d)) ∧
    (∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) ≠ ⊤) := by
  constructor
  · intro alpha halpha
    let W := sobolevGevreyWeight (d := d) (n := d) 0 mu P.s
    have hweight0 : ∀ k eta, (1 : ℝ) ≤ W k eta := by
      intro k eta
      simp only [W, sobolevGevreyWeight, Real.rpow_zero, one_mul]
      exact Real.one_le_exp
        (mul_nonneg hmu.le (Real.rpow_nonneg (mixedBracket_pos k eta).le _))
    have hfinone : weightedCoeffSq (fun _ _ => 1)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin alpha halpha)
        (weightedCoeffSq_mono_weight hweight0 _)
    exact (aestronglyMeasurable_Jeps_of_memLp heps (b alpha)
      (hmem alpha halpha) hfinone).sub (hmeas alpha halpha)
  · intro alpha halpha
    let W := sobolevGevreyWeight (d := d) (n := d) 0 mu P.s
    let A := weightedCoeffSq W (mixedCoeffUncurry (b alpha))
    let R : ℝ≥0∞ := 4 * (ENNReal.ofReal (sourceCutoffConst d P) ^ 2 * A + A)
    have hR : R ≠ ⊤ := by
      dsimp [R, A, W]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (hfin alpha halpha), hfin alpha halpha⟩)
    have hweight0 : ∀ k eta, (1 : ℝ) ≤ W k eta := by
      intro k eta
      simp only [W, sobolevGevreyWeight, Real.rpow_zero, one_mul]
      exact Real.one_le_exp
        (mul_nonneg hmu.le (Real.rpow_nonneg (mixedBracket_pos k eta).le _))
    have hfinone : weightedCoeffSq (fun _ _ => 1)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin alpha halpha)
        (weightedCoeffSq_mono_weight hweight0 _)
    have hJmeas := aestronglyMeasurable_Jeps_of_memLp heps (b alpha)
      (hmem alpha halpha) hfinone
    have hdiff : AEStronglyMeasurable
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) (coeffMeasure d d) :=
      hJmeas.sub (hmeas alpha halpha)
    have hbound : weightedCoeffSq W
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) ≤ R := by
      have hadd := weightedCoeffSq_add_le (measurable_sobolevGevreyWeight 0 mu P.s)
        hJmeas (hmeas alpha halpha).neg
      rw [weightedCoeffSq_neg] at hadd
      change weightedCoeffSq W
          (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) ≤
        4 * (weightedCoeffSq W (mixedCoeffUncurry (Jeps eps (b alpha))) + A) at hadd
      exact hadd.trans (mul_le_mul' le_rfl (add_le_add
        (weightedCoeffSq_source_Jeps_le P hmu.le hmu1 heps heps1 (b alpha)
          (fun k => (hmem alpha halpha k).aestronglyMeasurable)) le_rfl))
    have hdiffG : weightedCoeffSq W
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) ≠ ⊤ :=
      ne_top_of_le_ne_top hR hbound
    let Whalf := sobolevGevreyWeight (d := d) (n := d) 0 (mu / 2) P.s
    have hhalfG : weightedCoeffSq Whalf
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) ≠ ⊤ :=
      ne_top_of_le_ne_top hdiffG (weightedCoeffSq_mono_weight
        (fun k eta => sobolevGevreyWeight_mono_lam (by linarith) 0 P.s k eta) _)
    let K := polyGevAbsorbConst q (mu / 2) P.s
    have hK : 0 ≤ K := polyGevAbsorbConst_nonneg hq (by linarith) (s_pos P).le
    have hpoly : weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) ≤
        ENNReal.ofReal K ^ 2 * weightedCoeffSq Whalf
          (mixedCoeffUncurry (Jeps eps (b alpha) - b alpha)) := by
      exact weightedCoeffSq_le_of_le_mul hK
        (sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius hq hmu (s_pos P)) _
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hhalfG) hpoly

/-- Applying coherent moment smoothing after the physical Gaussian/spatial cutoff converges in
the retained polynomially weighted norm.  Only retained source moments are required. -/
theorem tendsto_xlowNorm_sepsMoment_Jeps_sub (P : LDParameters d)
    {q mu : ℝ} (hq : 0 ≤ q) (hmu : 0 < mu) (hmu1 : mu ≤ P.lam1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hmem : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      ∀ k, MemLp (b alpha k) 2 volume)
    (hfin : ∀ alpha ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤) :
    Filter.Tendsto (fun eps => xlowNorm P q (fun alpha => mixedCoeffUncurry
      (sepsMoment eps (fun beta => Jeps eps (b beta)) alpha - b alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let I := MultiIndex.multiIndexLeDeg d (Nat.floor P.m)
  let b0 : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    if alpha ∈ I then b alpha else 0
  have hb0 (alpha : Fin d → ℕ) (halpha : alpha ∈ I) : b0 alpha = b alpha := by
    simp [b0, halpha]
  have hb0meas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (b0 alpha)) (coeffMeasure d d) := by
    intro alpha
    by_cases halpha : alpha ∈ I
    · simpa only [hb0 alpha halpha] using hmeas alpha halpha
    · rw [show b0 alpha = 0 by simp [b0, halpha]]
      exact aestronglyMeasurable_const
  have hb0mem : ∀ alpha ∈ I, ∀ k, MemLp (b0 alpha k) 2 volume := by
    intro alpha halpha
    simpa only [hb0 alpha halpha] using hmem alpha halpha
  have hb0fin : ∀ alpha ∈ I,
      weightedCoeffSq (sobolevGevreyWeight 0 mu P.s)
        (mixedCoeffUncurry (b0 alpha)) ≠ ⊤ := by
    intro alpha halpha
    simpa only [hb0 alpha halpha] using hfin alpha halpha
  have hb0finq : ∀ alpha ∈ I, weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (b0 alpha)) ≠ ⊤ := by
    intro alpha halpha
    have hweight : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        sobolevWeight q k eta ≤
        polyGevAbsorbConst q (mu / 2) P.s *
          sobolevGevreyWeight 0 (mu / 2) P.s k eta :=
      sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius hq hmu (s_pos P)
    have hhalf : weightedCoeffSq (sobolevGevreyWeight 0 (mu / 2) P.s)
        (mixedCoeffUncurry (b0 alpha)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hb0fin alpha halpha) (weightedCoeffSq_mono_weight
        (fun k eta => sobolevGevreyWeight_mono_lam (by linarith) 0 P.s k eta) _)
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hhalf)
      (weightedCoeffSq_le_of_le_mul
        (polyGevAbsorbConst_nonneg hq (by linarith) (s_pos P).le) hweight _)
  have hcut := tendsto_xlowNorm_Jeps_sub P hq hmu hmu1 b0
    (fun alpha halpha => hb0meas alpha) hb0mem hb0fin
  have hcoh := tendsto_xlowNorm_sepsMoment_sub P q b0
    (fun alpha halpha => hb0meas alpha) hb0finq
  let C : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) *
    Nonlinear.GammaConst d (Nat.floor P.m)
  have hmajor : Filter.Tendsto (fun eps => C * xlowNorm P q
      (fun alpha => mixedCoeffUncurry (Jeps eps (b0 alpha) - b0 alpha)) +
      xlowNorm P q (fun alpha => mixedCoeffUncurry
        (sepsMoment eps b0 alpha - b0 alpha))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Pi.sub_def, mul_zero, zero_add] using hcut.const_mul C |>.add hcoh
  apply squeeze_zero' (Filter.Eventually.of_forall fun eps => xlowNorm_nonneg P q _) ?_ hmajor
  have hnear1 : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), eps ≤ 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono
      (fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, hnear1] with eps heps heps1
  have hcarrier := cutoffDifference_retained_carrier P hq hmu hmu1 heps heps1 b0
    (fun alpha halpha => hb0meas alpha) hb0mem hb0fin
  let c : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    if alpha ∈ I then Jeps eps (b0 alpha) - b0 alpha else 0
  have hc (alpha : Fin d → ℕ) (halpha : alpha ∈ I) :
      c alpha = Jeps eps (b0 alpha) - b0 alpha := by simp [c, halpha]
  have hcmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (c alpha)) (coeffMeasure d d) := by
    intro alpha
    by_cases halpha : alpha ∈ I
    · simpa only [hc alpha halpha] using hcarrier.1 alpha halpha
    · rw [show c alpha = 0 by simp [c, halpha]]
      exact aestronglyMeasurable_const
  have hcfin : ∀ alpha ∈ I, weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (c alpha)) ≠ ⊤ := by
    intro alpha halpha
    simpa only [hc alpha halpha] using hcarrier.2 alpha halpha
  have htriangle : xlowNorm P q (fun alpha => mixedCoeffUncurry
      (sepsMoment eps (fun beta => Jeps eps (b beta)) alpha - b alpha)) ≤
      xlowNorm P q (fun alpha => mixedCoeffUncurry (sepsMoment eps c alpha)) +
      xlowNorm P q (fun alpha => mixedCoeffUncurry
        (sepsMoment eps b0 alpha - b0 alpha)) := by
    rw [xlowNorm_def, xlowNorm_def, xlowNorm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun alpha halpha => ?_
    have hsubmem : ∀ gamma : Fin d → ℕ, alpha - gamma ∈ I :=
      fun gamma => Nonlinear.mem_multiIndexLeDeg_sub gamma halpha
    have hSc : sepsMoment eps c alpha =
      sepsMoment eps (fun beta => Jeps eps (b0 beta) - b0 beta) alpha := by
      funext k eta
      rw [sepsMoment_eq_finsetSum_term, sepsMoment_eq_finsetSum_term]
      apply Finset.sum_congr rfl
      intro gamma hgamma
      rw [hc (alpha - gamma) (hsubmem gamma)]
    have hsplit : sepsMoment eps (fun beta => Jeps eps (b beta)) alpha - b alpha =
      sepsMoment eps c alpha + (sepsMoment eps b0 alpha - b0 alpha) := by
      rw [hb0 alpha halpha, hSc]
      have hlin : sepsMoment eps (fun beta => Jeps eps (b0 beta) - b0 beta) alpha =
          sepsMoment eps (fun beta => Jeps eps (b0 beta)) alpha -
            sepsMoment eps b0 alpha := by
        funext k eta
        exact sepsMoment_sub_of_pointwise eps _ _ _ alpha k eta (fun beta => rfl)
      rw [hlin]
      have hSJ : sepsMoment eps (fun beta => Jeps eps (b beta)) alpha =
          sepsMoment eps (fun beta => Jeps eps (b0 beta)) alpha := by
        funext k eta
        rw [sepsMoment_eq_finsetSum_term, sepsMoment_eq_finsetSum_term]
        apply Finset.sum_congr rfl
        intro gamma hgamma
        rw [hb0 (alpha - gamma) (hsubmem gamma)]
      rw [hSJ]
      ring
    rw [hsplit]
    have hA := sobolevNormQ_sepsMoment_le heps q c alpha hcmeas
      (fun gamma hgamma => hcfin _ (hsubmem gamma))
    have hBmeas : AEStronglyMeasurable
      (mixedCoeffUncurry (sepsMoment eps b0 alpha - b0 alpha)) (coeffMeasure d d) :=
      (aestronglyMeasurable_sepsMoment eps b0 alpha hb0meas).sub (hb0meas alpha)
    have hSfin := (sobolevNormQ_sepsMoment_le heps q b0 alpha hb0meas
      (fun gamma hgamma => hb0finq _ (hsubmem gamma))).1
    have hBfin : weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (sepsMoment eps b0 alpha - b0 alpha)) ≠ ⊤ := by
      have hadd := weightedCoeffSq_add_le (measurable_sobolevWeight q)
        (aestronglyMeasurable_sepsMoment eps b0 alpha hb0meas) (hb0meas alpha).neg
      rw [weightedCoeffSq_neg] at hadd
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨hSfin, hb0finq alpha halpha⟩)) hadd
    exact sobolevNormQ_add_le q
      (aestronglyMeasurable_sepsMoment eps c alpha hcmeas) hBmeas hA.1 hBfin
  have houter := xlowNorm_sepsMoment_le P heps q c hcmeas hcfin
  have hxc : xlowNorm P q (fun alpha => mixedCoeffUncurry (c alpha)) =
      xlowNorm P q (fun alpha => mixedCoeffUncurry
        (Jeps eps (b0 alpha) - b0 alpha)) := by
    rw [xlowNorm_def, xlowNorm_def]
    apply Finset.sum_congr rfl
    intro alpha halpha
    rw [hc alpha halpha]
  calc
    xlowNorm P q (fun alpha => mixedCoeffUncurry
        (sepsMoment eps (fun beta => Jeps eps (b beta)) alpha - b alpha))
      ≤ xlowNorm P q (fun alpha => mixedCoeffUncurry (sepsMoment eps c alpha)) +
          xlowNorm P q (fun alpha => mixedCoeffUncurry
            (sepsMoment eps b0 alpha - b0 alpha)) := htriangle
    _ ≤ C * xlowNorm P q (fun beta => mixedCoeffUncurry
          (Jeps eps (b0 beta) - b0 beta)) +
          xlowNorm P q (fun beta => mixedCoeffUncurry
            (sepsMoment eps b0 beta - b0 beta)) := by
      gcongr
      rw [hxc] at houter
      simpa only [C] using houter

end
end LandauDamping.Limit
