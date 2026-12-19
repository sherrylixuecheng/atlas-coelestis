import LandauDamping.Limit.SourceApproximation.SynthesisConvergence
import LandauDamping.Limit.SourceApproximation.CoherentNormConvergence
import LandauDamping.Limit.WeightedScattering.Carrier
import LandauDamping.Gevrey.Background.Estimate.Pairing
import LandauDamping.Physical.ReconstructionMoments

/-! # Gevrey weighted coefficient convergence and physical synthesis -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory Filter MultiIndex
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A finite constant for the direct exponentially weighted `L²` to joint `L¹` estimate. -/
def gevreyL2ToL1Const (d : ℕ) (lam s : ℝ) : ℝ :=
  1 + (eLpNorm (fun p : CoeffIndex d d =>
    ((Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) : ℝ) : ℂ)) 2
      (coeffMeasure d d)).toReal

theorem gevreyL2ToL1Const_pos (d : ℕ) (lam s : ℝ) :
    0 < gevreyL2ToL1Const d lam s := by
  unfold gevreyL2ToL1Const
  positivity

private theorem inverseGevreyWeight_memLp (lam s : ℝ) (hlam : 0 < lam) (hs : 0 < s) :
    MemLp (fun p : CoeffIndex d d =>
      ((Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) : ℝ) : ℂ)) 2
      (coeffMeasure d d) := by
  have hmR : AEStronglyMeasurable (fun p : CoeffIndex d d =>
      Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))) (coeffMeasure d d) :=
    (measurable_weight_uncurry (fun k =>
      Real.measurable_exp.comp
        (((measurable_sobolevWeight s k).const_mul lam).neg))).aestronglyMeasurable
  have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable hmR
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := integrable_gevreyMajorant_coeffMeasure d (lam := 2 * lam) (s := s)
    (rho := 0) (by positivity) hs (by positivity)
  convert hi using 1
  funext p
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), gevreyMajorant,
    Real.rpow_zero, one_mul]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Finite positive-radius Gevrey weighted square implies joint coefficient integrability. -/
theorem integrable_of_gevreyWeightedCoeffSq {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (a : CoeffIndex d d → ℂ) (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight 0 lam s) a ≠ ⊤) :
    Integrable a (coeffMeasure d d) := by
  let B : CoeffIndex d d → ℂ := fun p =>
    ((sobolevGevreyWeight 0 lam s p.1 p.2 : ℝ) : ℂ) * a p
  have hB : MemLp B 2 (coeffMeasure d d) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0), lt_top_iff_ne_top]
    rw [weightedCoeffSq_eq_eLpNorm_sq (measurable_sobolevGevreyWeight 0 lam s)
      (fun k eta => sobolevGevreyWeight_nonneg 0 lam s k eta) ha,
      ENNReal.pow_ne_top_iff] at hfin
    exact hfin.resolve_right (by norm_num)
  have hp := MemLp.integrable_mul (inverseGevreyWeight_memLp (d := d) lam s hlam hs) hB
  refine hp.congr (Filter.Eventually.of_forall fun p => ?_)
  change ((Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) : ℝ) : ℂ) *
      (((sobolevGevreyWeight 0 lam s p.1 p.2 : ℝ) : ℂ) * a p) = a p
  rw [sobolevGevreyWeight, Real.rpow_zero, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  ring_nf
  simp

/-- The joint coefficient `L¹` norm is bounded by the bare Gevrey weighted `L²` norm. -/
theorem integral_norm_le_gevreyL2ToL1Const_mul {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (a : CoeffIndex d d → ℂ) (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight 0 lam s) a ≠ ⊤) :
    ∫ p, ‖a p‖ ∂coeffMeasure d d ≤ gevreyL2ToL1Const d lam s * gevL2Norm lam s a := by
  let A : CoeffIndex d d → ℂ := fun p =>
    ((Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) : ℝ) : ℂ)
  let B : CoeffIndex d d → ℝ := fun p =>
    sobolevGevreyWeight 0 lam s p.1 p.2 * ‖a p‖
  have hA := inverseGevreyWeight_memLp (d := d) lam s hlam hs
  have hB : MemLp B 2 (coeffMeasure d d) :=
    memLp_weight_mul_norm_of_weightedCoeffSq
      (measurable_sobolevGevreyWeight 0 lam s)
      (fun k eta => sobolevGevreyWeight_nonneg 0 lam s k eta) ha hfin
  have hBC : MemLp (fun p => (B p : ℂ)) 2 (coeffMeasure d d) := by
    have hm : AEStronglyMeasurable (fun p => (B p : ℂ)) (coeffMeasure d d) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hB.aestronglyMeasurable
    exact hB.congr_norm hm (Filter.Eventually.of_forall fun p => by simp)
  have htwo : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hA' : MemLp A (ENNReal.ofReal 2) (coeffMeasure d d) := by
    rw [htwo]
    simpa [A] using hA
  have hBC' : MemLp (fun p => (B p : ℂ)) (ENNReal.ofReal 2) (coeffMeasure d d) := by
    rw [htwo]
    exact hBC
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (E := ℂ) (f := A) (g := fun p => (B p : ℂ)) (p := 2) (q := 2)
    (μ := coeffMeasure d d) Real.HolderConjugate.two_two
    hA' hBC'
  simp only [Real.rpow_two] at hCS
  have hid : ∀ p : CoeffIndex d d, ‖A p‖ * ‖(B p : ℂ)‖ = ‖a p‖ := by
    intro p
    simp only [A, B, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _))]
    rw [sobolevGevreyWeight, Real.rpow_zero, one_mul, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hid)] at hCS
  rw [integral_norm_sq_eq_eLpNorm_sq hA,
    integral_norm_sq_eq_eLpNorm_sq hBC,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg] at hCS
  have hBeq : (eLpNorm (fun p => (B p : ℂ)) 2 (coeffMeasure d d)).toReal =
      gevL2Norm lam s a := by
    rw [gevL2Norm, weightedCoeffSq_eq_eLpNorm_sq
      (measurable_sobolevGevreyWeight 0 lam s)
      (fun k eta => sobolevGevreyWeight_nonneg 0 lam s k eta) ha,
      ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]
    apply congrArg ENNReal.toReal
    refine eLpNorm_congr_norm_ae hBC.aestronglyMeasurable ?_ ?_
    · exact (measurable_weight_uncurry (measurable_sobolevGevreyWeight 0 lam s)).complex_ofReal
        |>.aestronglyMeasurable.mul ha
    · exact Filter.Eventually.of_forall fun p => by
        simp [B, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rw [hBeq] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_right
    (show (eLpNorm A 2 (coeffMeasure d d)).toReal ≤ gevreyL2ToL1Const d lam s by
      unfold gevreyL2ToL1Const A
      exact le_add_of_nonneg_left zero_le_one) (gevL2Norm_nonneg _ _ _))

/-- Convergence to zero in a positive Gevrey weighted `L²` norm implies joint coefficient `L¹`
convergence. -/
theorem tendsto_integral_norm_of_gevL2Norm {I : Type*} {l : Filter I} [NeBot l]
    {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (a : I → CoeffIndex d d → ℂ)
    (hmeas : ∀ i, AEStronglyMeasurable (a i) (coeffMeasure d d))
    (hfin : ∀ i, weightedCoeffSq (sobolevGevreyWeight 0 lam s) (a i) ≠ ⊤)
    (ht : Tendsto (fun i => gevL2Norm lam s (a i)) l (nhds 0)) :
    Tendsto (fun i => ∫ p, ‖a i p‖ ∂coeffMeasure d d) l (nhds 0) := by
  refine squeeze_zero' (g := fun i => gevreyL2ToL1Const d lam s * gevL2Norm lam s (a i))
    (Filter.Eventually.of_forall fun i => integral_nonneg fun _ => norm_nonneg _) ?_ ?_
  · exact Filter.Eventually.of_forall fun i =>
      integral_norm_le_gevreyL2ToL1Const_mul hlam hs (a i) (hmeas i) (hfin i)
  · simpa using tendsto_const_nhds.mul ht

/-- A reconstructed finite-time moment identity passes to independently selected scattering
limits under positive-radius Gevrey `L²` convergence. -/
theorem scatteringProfileReconstruction_moment {N : ℕ} {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 < s)
    (f : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (finf : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeasInf : ∀ beta, AEStronglyMeasurable (mixedCoeffUncurry (finf beta))
      (coeffMeasure d d))
    (hfinInf : ∀ beta ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight 0 lam s) (mixedCoeffUncurry (finf beta)) ≠ ⊤)
    (hmeasDiff : ∀ t beta, AEStronglyMeasurable
      (mixedCoeffUncurry (f t beta - finf beta)) (coeffMeasure d d))
    (hfinDiff : ∀ t, 0 ≤ t → ∀ beta ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight 0 lam s)
        (mixedCoeffUncurry (f t beta - finf beta)) ≠ ⊤)
    (hconv : ∀ beta ∈ multiIndexLeDeg d N,
      Tendsto (fun t => gevL2Norm lam s (mixedCoeffUncurry (f t beta - finf beta)))
        atTop (nhds 0))
    (hphysical : ∀ t, 0 ≤ t → ∀ beta ∈ multiIndexLeDeg d N,
      ∀ x v, velMonomial beta v * profileReconstruction (f t 0) x v =
        profileReconstruction (IndepMV.physicalMomentCoeff (f t) beta) x v)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d N)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    velMonomial alpha v * profileReconstruction (finf 0) x v =
      profileReconstruction (IndepMV.physicalMomentCoeff finf alpha) x v := by
  have hzero : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d N := by
    rw [mem_multiIndexLeDeg]
    simp
  have hrecon (beta : Fin d → ℕ) (hbeta : beta ∈ multiIndexLeDeg d N) :
      Tendsto (fun n : ℕ => profileReconstruction (f n beta) x v) atTop
        (nhds (profileReconstruction (finf beta) x v)) := by
    have hL1 := tendsto_integral_norm_of_gevL2Norm hlam hs
      (fun n : ℕ => mixedCoeffUncurry (f n beta - finf beta))
      (fun n => hmeasDiff n beta) (fun n => hfinDiff n (Nat.cast_nonneg n) beta hbeta)
      ((hconv beta hbeta).comp tendsto_natCast_atTop_atTop)
    have hsub := profileReconstruction_sub_tendsto_zero_of_L1
      (fun n : ℕ => f n beta) (finf beta)
      (fun n => integrable_of_gevreyWeightedCoeffSq hlam hs _ (hmeasDiff n beta)
        (hfinDiff n (Nat.cast_nonneg n) beta hbeta)) hL1 x v
    rw [← tendsto_sub_nhds_zero_iff]
    apply hsub.congr'
    exact Filter.Eventually.of_forall fun n => by
      have hi := integrable_of_gevreyWeightedCoeffSq hlam hs _ (hmeasInf beta)
        (hfinInf beta hbeta)
      have hd := integrable_of_gevreyWeightedCoeffSq hlam hs _ (hmeasDiff n beta)
        (hfinDiff n (Nat.cast_nonneg n) beta hbeta)
      have hf : Integrable (mixedCoeffUncurry (f n beta)) (coeffMeasure d d) := by
        apply (hd.add hi).congr
        exact Filter.Eventually.of_forall fun p => by
          change (f n beta p.1 p.2 - finf beta p.1 p.2) + finf beta p.1 p.2 =
            f n beta p.1 p.2
          exact sub_add_cancel _ _
      exact profileReconstruction_sub_of_integrable _ _ hf hi x v
  have hleft := (hrecon 0 hzero).const_mul (velMonomial alpha v)
  have hright0 := (hrecon alpha halpha).const_mul ((-1 : ℂ) ^ (∑ i, alpha i))
  have hright : Tendsto (fun n : ℕ =>
      profileReconstruction (IndepMV.physicalMomentCoeff (f n) alpha) x v) atTop
      (nhds (profileReconstruction (IndepMV.physicalMomentCoeff finf alpha) x v)) := by
    have hlim : profileReconstruction (IndepMV.physicalMomentCoeff finf alpha) x v =
        (-1 : ℂ) ^ (∑ i, alpha i) * profileReconstruction (finf alpha) x v :=
      profileReconstruction_const_mul _ _ x v
    rw [hlim]
    apply hright0.congr'
    exact Filter.Eventually.of_forall fun n =>
      (profileReconstruction_const_mul ((-1 : ℂ) ^ (∑ i, alpha i)) (f n alpha) x v).symm
  have heq : ∀ᶠ n : ℕ in atTop,
      velMonomial alpha v * profileReconstruction (f n 0) x v =
        profileReconstruction (IndepMV.physicalMomentCoeff (f n) alpha) x v :=
    Filter.Eventually.of_forall fun n => hphysical n (Nat.cast_nonneg n) alpha halpha x v
  exact tendsto_nhds_unique hleft
    (Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) hright)

end

end LandauDamping.Limit
