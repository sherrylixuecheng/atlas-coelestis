import AnalysisBase.HarmonicAnalysis.ApproximateIdentity
import AnalysisBase.HarmonicAnalysis.ApproximateIdentityL2
import LandauDamping.Base.CoordSobolev.Separable
import LandauDamping.Base.GevreySymbol.MomentSum
import LandauDamping.Base.GevreySymbol.MomentSup
import LandauDamping.Limit.CauchyRepair.NormBridge
import LandauDamping.Limit.CauchyRepair.Regularizer

/-!
# The heat-regularizer error in the bare Sobolev norm

This file supplies the quantitative `Theta_epsilon * b - b` estimate used by the
regularizer-removal argument.  The Gaussian first moment is imported from `AnalysisBase`; the
only problem-specific step is the Peetre transport of the mixed Sobolev weight.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- The general normalized-Gaussian moment theorem, rewritten at the Landau heat kernel and the
Japanese bracket. -/
theorem integrable_thetaepsHeat_jbr_mul_norm {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 0 ≤ q) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w * jbr w ^ q * ‖w‖) := by
  simpa only [thetaepsHeat_def, jbr_rpow_eq] using
    (FunctionSpaces.integrable_normalizedHeatKernel_bracket_mul_norm
      (d := d) hε hε1 hq)

/-- The corresponding first-moment estimate at the Landau heat kernel. -/
theorem integral_thetaepsHeat_jbr_mul_norm_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 0 ≤ q) :
    (∫ w : EuclideanSpace ℝ (Fin d), thetaepsHeat ε w * jbr w ^ q * ‖w‖)
      ≤ FunctionSpaces.heatMomentConst d q * ε := by
  simpa only [thetaepsHeat_def, jbr_rpow_eq] using
    (FunctionSpaces.integral_normalizedHeatKernel_bracket_mul_norm_le
      (d := d) hε hε1 hq)

/-- Translation invariance of the mixed weighted `L²` norm when only the Euclidean frequency is
translated. -/
theorem eLpNorm_sobolevWeight_comp_sub_eq (q : ℝ)
    {a : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (c : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun p : CoeffIndex d d =>
        ((sobolevWeight q p.1 (p.2 - c) : ℝ) : ℂ) * a (p.1, p.2 - c)) 2
        (coeffMeasure d d)
      = eLpNorm (fun p : CoeffIndex d d =>
          ((sobolevWeight q p.1 p.2 : ℝ) : ℂ) * a p) 2 (coeffMeasure d d) := by
  let T : CoeffIndex d d → CoeffIndex d d := fun p => (p.1, p.2 - c)
  have hmp : MeasurePreserving T (coeffMeasure d d) (coeffMeasure d d) := by
    rw [coeffMeasure_eq_prod]
    exact MeasurePreserving.prod (MeasurePreserving.id Measure.count)
      (measurePreserving_sub_right volume c)
  have hm := aestronglyMeasurable_weight_mul (measurable_sobolevWeight q) ha
  simpa only [T, Function.comp_def] using eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hm hmp

/-- Peetre transport along a line segment.  The factor is exactly the one in the blueprint:
`2^(q/2) * <w>^q`. -/
theorem sobolevWeight_le_segment (q : ℝ) (hq : 0 ≤ q)
    (k : LatticeVec d) (η w : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    sobolevWeight q k η
      ≤ 2 ^ (q / 2) * jbr w ^ q * sobolevWeight q k (η - s • w) := by
  have hadd : (η - s • w) + s • w = η := by abel
  have hp := CylinderFourier.mixedBracket_peetre (n := d) k 0 (η - s • w) (s • w)
  rw [add_zero, hadd, mixedBracket_zero] at hp
  have hjle : jbr (s • w) ≤ jbr w := by
    rw [jbr, jbr]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    have hs_sq : s ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
    have hmul : s ^ 2 * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hs_sq (sq_nonneg ‖w‖)
    nlinarith
  have hpow := Real.rpow_le_rpow (mixedBracket_nonneg k η) hp hq
  have hjpow := Real.rpow_le_rpow (jbr_pos (s • w)).le hjle hq
  have hsqrt : Real.sqrt 2 ^ q = (2 : ℝ) ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [sobolevWeight_apply, sobolevWeight_apply]
  calc
    mixedBracket k η ^ q
        ≤ (Real.sqrt 2 * mixedBracket k (η - s • w) * jbr (s • w)) ^ q := hpow
    _ = Real.sqrt 2 ^ q * mixedBracket k (η - s • w) ^ q * jbr (s • w) ^ q := by
      rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2)
          (mixedBracket_nonneg k (η - s • w))) (jbr_pos (s • w)).le,
        Real.mul_rpow (Real.sqrt_nonneg 2) (mixedBracket_nonneg k (η - s • w))]
    _ ≤ 2 ^ (q / 2) * mixedBracket k (η - s • w) ^ q * jbr w ^ q := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_left hjpow
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          (Real.rpow_nonneg (mixedBracket_nonneg k (η - s • w)) _))
    _ = 2 ^ (q / 2) * jbr w ^ q * mixedBracket k (η - s • w) ^ q := by ring

/-- Coordinate expansion bound for a continuous functional.  Unlike the operator-norm version,
this remains meaningful in dimension zero and therefore needs no nontriviality instance. -/
theorem norm_clm_apply_le_sum_coord_mul_norm
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖L x‖ ≤ (∑ i : Fin d, ‖L (EuclideanSpace.single i (1 : ℝ))‖) * ‖x‖ := by
  have hx : (∑ i, (x i) • EuclideanSpace.single i (1 : ℝ)) = x := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  have habs : ∀ i, ‖x i‖ ≤ ‖x‖ := by
    intro i
    rw [EuclideanSpace.norm_eq,
      show ‖x i‖ = Real.sqrt (‖x i‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (‖x j‖)) (Finset.mem_univ i))
  calc
    ‖L x‖ = ‖L (∑ i, (x i) • EuclideanSpace.single i (1 : ℝ))‖ := by rw [hx]
    _ = ‖∑ i, (x i) • L (EuclideanSpace.single i (1 : ℝ))‖ := by
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖(x i) • L (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.real_smul, norm_mul, Complex.norm_real]
    _ ≤ ∑ i, ‖x‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (habs i) (norm_nonneg _)
    _ = (∑ i, ‖L (EuclideanSpace.single i (1 : ℝ))‖) * ‖x‖ := by
      rw [← Finset.mul_sum, mul_comm]

/-- The naming equation for a velocity-moment family, read as a Euclidean coordinate derivative.
Only smoothness of the zeroth fibre is needed; smoothness of every named moment follows from the
naming equation itself. -/
theorem euclidCoordDerivX_momentFamily
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k))
    (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d) :
    CoordSobolev.euclidCoordDerivX j (b α k)
      = fun η => Complex.I * b (α + Pi.single j 1) k η := by
  let c : ℂ := Complex.I ^ (∑ i, α i)
  have hc : c ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hα : CoordSobolev.euclidCoordDerivFamily (b 0 k) α = fun η => c * b α k η := by
    funext η
    change CoordSobolev.iteratedCoordDerivX α (fun ζ => b 0 k (xToEuclidean ζ))
      (euclideanToX η) = c * b α k η
    have h := congrFun (hvel α k) (euclideanToX η)
    simpa only [xToEuclidean_euclideanToX, c] using h
  have hb : b α k = fun η => c⁻¹ * CoordSobolev.euclidCoordDerivFamily (b 0 k) α η := by
    funext η
    rw [hα]
    simp [hc]
  have hbreg : ContDiff ℝ ∞ (b α k) := by
    rw [hb]
    exact contDiff_const.mul
      (CoordSobolev.contDiff_euclidCoordDerivFamily α (hreg k))
  have hnext : CoordSobolev.euclidCoordDerivFamily (b 0 k) (α + Pi.single j 1)
      = fun η => (c * Complex.I) * b (α + Pi.single j 1) k η := by
    funext η
    change CoordSobolev.iteratedCoordDerivX (α + Pi.single j 1)
      (fun ζ => b 0 k (xToEuclidean ζ)) (euclideanToX η) =
        (c * Complex.I) * b (α + Pi.single j 1) k η
    have h := congrFun (hvel (α + Pi.single j 1) k) (euclideanToX η)
    have hsum : (∑ i, ((α + Pi.single j (1 : ℕ)) : Fin d → ℕ) i)
        = (∑ i, α i) + 1 := by
      simp [Finset.sum_add_distrib]
    simpa only [xToEuclidean_euclideanToX, hsum, pow_succ, c] using h
  have hpeel := CoordSobolev.euclidCoordDerivFamily_add_single α j (hreg k)
  have hdc : CoordSobolev.euclidCoordDerivX j (fun η => c * b α k η)
      = fun η => c * CoordSobolev.euclidCoordDerivX j (b α k) η := by
    funext η
    have hcder : CoordSobolev.euclidCoordDerivX j (fun _ : EuclideanSpace ℝ (Fin d) => c) η = 0 := by
      rw [CoordSobolev.euclidCoordDerivX_eq_fderiv j η]
      · simp
      · fun_prop
    rw [CoordSobolev.euclidCoordDerivX_mul j η]
    · rw [hcder, zero_mul, zero_add]
    · fun_prop
    · exact hbreg.differentiable (by simp) η
  rw [hα, hdc] at hpeel
  funext η
  have heq : c * Complex.I * b (α + Pi.single j 1) k η
      = c * CoordSobolev.euclidCoordDerivX j (b α k) η :=
    congrFun (hnext.symm.trans hpeel) η
  exact (mul_left_cancel₀ hc (by simpa [mul_assoc] using heq)).symm

private theorem contDiff_velocityMoment_fibre
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k)) (α : Fin d → ℕ) (k : LatticeVec d) :
    ContDiff ℝ ∞ (b α k) := by
  let c : ℂ := Complex.I ^ (∑ i, α i)
  have hc : c ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hα : CoordSobolev.euclidCoordDerivFamily (b 0 k) α = fun η => c * b α k η := by
    funext η
    change CoordSobolev.iteratedCoordDerivX α (fun ζ => b 0 k (xToEuclidean ζ))
      (euclideanToX η) = c * b α k η
    have h := congrFun (hvel α k) (euclideanToX η)
    simpa only [xToEuclidean_euclideanToX, c] using h
  have hb : b α k = fun η => c⁻¹ * CoordSobolev.euclidCoordDerivFamily (b 0 k) α η := by
    funext η
    rw [hα]
    simp [hc]
  rw [hb]
  exact contDiff_const.mul
    (CoordSobolev.contDiff_euclidCoordDerivFamily α (hreg k))

set_option maxHeartbeats 800000 in
/-- Weighted `L²` continuity of translations for one lattice fibre.  This is the weighted
counterpart of `FunctionSpaces.eLpNorm_translate_sub_self_le`; Peetre is applied along the FTC
segment before translation invariance is used. -/
theorem eLpNorm_sobolevWeight_translate_sub_self_le
    (q : ℝ) (hq : 0 ≤ q)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k))
    (α : Fin d → ℕ) (k : LatticeVec d)
    (hmem : ∀ j : Fin d, MemLp
      (fun η : EuclideanSpace ℝ (Fin d) =>
        sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume)
    (w : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
        ((sobolevWeight q k η : ℝ) : ℂ) * (b α k (η - w) - b α k η)) 2 volume
      ≤ ENNReal.ofReal (2 ^ (q / 2) * jbr w ^ q * ‖w‖) *
          ∑ j : Fin d, eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
            sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume := by
  have hbreg := contDiff_velocityMoment_fibre b hvel hreg α k
  have hDcont : Continuous (fderiv ℝ (b α k)) :=
    (hbreg.of_le (by simp)).continuous_fderiv one_ne_zero
  have hcoord : ∀ (j : Fin d) (η : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (b α k) η (EuclideanSpace.single j (1 : ℝ))
        = Complex.I * b (α + Pi.single j 1) k η := by
    intro j η
    have h := congrFun (euclidCoordDerivX_momentFamily b hvel hreg α j k) η
    rw [CoordSobolev.euclidCoordDerivX_eq_fderiv j η
      (hbreg.differentiable (by simp) η)] at h
    exact h
  have hFTC : ∀ η : EuclideanSpace ℝ (Fin d),
      b α k (η - w) - b α k η =
        ∫ s in Set.Ioc (0 : ℝ) 1, -(fderiv ℝ (b α k) (η - s • w)) w := by
    intro η
    let path : ℝ → ℂ := fun s => b α k (η - s • w)
    have hpath : ContDiff ℝ 1 path := by
      dsimp [path]
      exact (hbreg.of_le (by norm_num)).comp
        (contDiff_const.sub ((contDiff_id.smul contDiff_const)))
    have hderiv : ∀ s : ℝ,
        deriv path s = -(fderiv ℝ (b α k) (η - s • w)) w := by
      intro s
      have hinner : HasDerivAt (fun r : ℝ => η - r • w) (-w) s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_sub η
      have hcomp := (hbreg.differentiable (by simp) (η - s • w)).hasFDerivAt.comp_hasDerivAt s hinner
      simpa [path, Function.comp_def] using hcomp.deriv
    have h := intervalIntegral.integral_deriv_of_contDiffOn_Icc hpath.contDiffOn zero_le_one
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    calc
      b α k (η - w) - b α k η = path 1 - path 0 := by simp [path]
      _ = ∫ s in Set.Ioc (0 : ℝ) 1, deriv path s := h.symm
      _ = ∫ s in Set.Ioc (0 : ℝ) 1, -(fderiv ℝ (b α k) (η - s • w)) w := by
        apply integral_congr_ae
        filter_upwards with s
        exact hderiv s
  let nu : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun η s =>
    ((sobolevWeight q k η : ℝ) : ℂ) * (-(fderiv ℝ (b α k) (η - s • w)) w)
  have hFcont : Continuous (Function.uncurry F) := by
    have hWcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
        sobolevWeight q k z.1) :=
      (continuous_mixedBracket_rpow q k).comp continuous_fst
    have harg : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ => z.1 - z.2 • w) := by
      fun_prop
    have happ : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
        (fderiv ℝ (b α k) (z.1 - z.2 • w)) w) :=
      (hDcont.comp harg).clm_apply continuous_const
    change Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((sobolevWeight q k z.1 : ℝ) : ℂ) * (-(fderiv ℝ (b α k) (z.1 - z.2 • w)) w))
    exact (Complex.continuous_ofReal.comp hWcont).mul happ.neg
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod nu) :=
    hFcont.aestronglyMeasurable
  have hslice : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      eLpNorm (fun η => F η s) 2 volume
        ≤ ENNReal.ofReal (2 ^ (q / 2) * jbr w ^ q * ‖w‖) *
            ∑ j : Fin d, eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
              sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hs1 : s ≤ 1 := hs.2
    let C : ℝ := 2 ^ (q / 2) * jbr w ^ q * ‖w‖
    let G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j η =>
      sobolevWeight q k (η - s • w) * ‖b (α + Pi.single j 1) k (η - s • w)‖
    have hpoint : ∀ η : EuclideanSpace ℝ (Fin d), ‖F η s‖ ≤ C * ∑ j : Fin d, G j η := by
      intro η
      have hW0 : 0 ≤ sobolevWeight q k η := (sobolevWeight_pos q k η).le
      have hseg := sobolevWeight_le_segment q hq k η w hs0 hs1
      have happ : ‖(fderiv ℝ (b α k) (η - s • w)) w‖
          ≤ (∑ j : Fin d, ‖b (α + Pi.single j 1) k (η - s • w)‖) * ‖w‖ := by
        refine (norm_clm_apply_le_sum_coord_mul_norm
          (fderiv ℝ (b α k) (η - s • w)) w).trans_eq ?_
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [hcoord j (η - s • w), norm_mul, Complex.norm_I, one_mul]
      calc
        ‖F η s‖ = sobolevWeight q k η * ‖(fderiv ℝ (b α k) (η - s • w)) w‖ := by
          change ‖((sobolevWeight q k η : ℝ) : ℂ) *
            (-(fderiv ℝ (b α k) (η - s • w)) w)‖ = _
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hW0]
        _ ≤ sobolevWeight q k η *
            ((∑ j : Fin d, ‖b (α + Pi.single j 1) k (η - s • w)‖) * ‖w‖) :=
          mul_le_mul_of_nonneg_left happ hW0
        _ ≤ (2 ^ (q / 2) * jbr w ^ q * sobolevWeight q k (η - s • w)) *
            ((∑ j : Fin d, ‖b (α + Pi.single j 1) k (η - s • w)‖) * ‖w‖) := by
          gcongr
        _ = C * ∑ j : Fin d, G j η := by
          dsimp [C, G]
          let A : ℝ := 2 ^ (q / 2) * jbr w ^ q *
            sobolevWeight q k (η - s • w)
          calc
            A * ((∑ j : Fin d, ‖b (α + Pi.single j 1) k (η - s • w)‖) * ‖w‖)
                = (A * ‖w‖) * ∑ j : Fin d,
                    ‖b (α + Pi.single j 1) k (η - s • w)‖ := by ring
            _ = ∑ j : Fin d, (A * ‖w‖) *
                    ‖b (α + Pi.single j 1) k (η - s • w)‖ :=
              Finset.mul_sum _ _ _
            _ = _ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              dsimp [A]
              ring
    let slice (η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) × ℝ := (η, s)
    have hSliceCont : Continuous slice := continuous_id.prodMk continuous_const
    have hsCont : Continuous (fun η => F η s) := by
      change Continuous (Function.uncurry F ∘ slice)
      exact hFcont.comp hSliceCont
    calc
      eLpNorm (fun η => F η s) 2 volume
          ≤ eLpNorm (fun η => C * ∑ j : Fin d, G j η) 2 volume :=
        eLpNorm_mono_real hsCont.aestronglyMeasurable hpoint
      _ = ENNReal.ofReal C * eLpNorm (fun η => ∑ j : Fin d, G j η) 2 volume := by
        have hsmul : (fun η : EuclideanSpace ℝ (Fin d) => C * ∑ j : Fin d, G j η)
            = C • (fun η : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, G j η) := by
          funext η
          simp [smul_eq_mul]
        rw [hsmul, eLpNorm_const_smul, ← ofReal_norm_eq_enorm]
        rw [Real.norm_of_nonneg]
        dsimp [C]
        exact mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            (Real.rpow_nonneg (jbr_pos w).le _)) (norm_nonneg w)
      _ ≤ ENNReal.ofReal C * ∑ j : Fin d, eLpNorm (G j) 2 volume := by
        gcongr
        have H := eLpNorm_sum_le (μ := volume) (p := (2 : ℝ≥0∞)) (s := Finset.univ)
          (f := G) (by norm_num)
        have hfun : (∑ j : Fin d, G j) = fun η => ∑ j : Fin d, G j η := by
          funext η
          simp
        rw [← hfun]
        simpa using H
      _ = ENNReal.ofReal C * ∑ j : Fin d, eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
            sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have ht := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
          (hmem j).aestronglyMeasurable
          (measurePreserving_sub_right volume (s • w))
        simpa only [G, Function.comp_def] using ht
  have hprofile : (∫⁻ s, eLpNorm (fun η => F η s) 2 volume ∂nu)
      ≤ ENNReal.ofReal (2 ^ (q / 2) * jbr w ^ q * ‖w‖) *
          ∑ j : Fin d, eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
            sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume := by
    calc
      (∫⁻ s, eLpNorm (fun η => F η s) 2 volume ∂nu)
          ≤ ∫⁻ _s : ℝ, ENNReal.ofReal (2 ^ (q / 2) * jbr w ^ q * ‖w‖) *
              ∑ j : Fin d, eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
                sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume ∂nu := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact hslice s hs
      _ = _ := by simp [nu, Real.volume_Ioc]
  have hprofile_top : (∫⁻ s, eLpNorm (fun η => F η s) 2 volume ∂nu) ≠ (⊤ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top ?_ hprofile
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ENNReal.sum_ne_top.mpr fun j _ => (hmem j).eLpNorm_ne_top
  have hmink := FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (nu := nu)
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      hFmeas hprofile_top
  calc
    eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
        ((sobolevWeight q k η : ℝ) : ℂ) * (b α k (η - w) - b α k η)) 2 volume
        = eLpNorm (fun η => ∫ s, F η s ∂nu) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards with η
          rw [hFTC η]
          simp only [F, nu]
          exact (integral_const_mul _ _).symm
    _ ≤ (∫⁻ s, eLpNorm (fun η => F η s) 2 volume ∂nu) := hmink.2
    _ ≤ _ := hprofile

set_option maxHeartbeats 800000 in
/-- The heat-kernel error estimate on one lattice fibre. -/
theorem eLpNorm_sobolevWeight_heatDiff_fibre_le
    (q : ℝ) (hq : 0 ≤ q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k))
    (α : Fin d → ℕ) (k : LatticeVec d)
    (hmem : ∀ j : Fin d, MemLp
      (fun η : EuclideanSpace ℝ (Fin d) =>
        sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume)
    (hint : ∀ η : EuclideanSpace ℝ (Fin d), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) volume) :
    eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
        ((sobolevWeight q k η : ℝ) : ℂ) *
          ((∫ ξ, (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η)) 2 volume
      ≤ ENNReal.ofReal
          (2 ^ (q / 2) * FunctionSpaces.heatMomentConst d q * ε) *
          ∑ j : Fin d, eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
            sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : E → ℂ := fun w => (thetaepsHeat ε w : ℂ)
  let S : ℝ≥0∞ := ∑ j : Fin d, eLpNorm (fun η : E =>
    sobolevWeight q k η * ‖b (α + Pi.single j 1) k η‖) 2 volume
  let F : E → E → ℂ := fun η w => K w *
    (((sobolevWeight q k η : ℝ) : ℂ) * (b α k (η - w) - b α k η))
  have hKcont : Continuous K := by
    dsimp [K, thetaepsHeat]
    fun_prop
  have hbreg := contDiff_velocityMoment_fibre b hvel hreg α k
  have hFcont : Continuous (Function.uncurry F) := by
    have hW : Continuous (fun z : E × E => sobolevWeight q k z.1) :=
      (continuous_mixedBracket_rpow q k).comp continuous_fst
    have hb : Continuous (fun z : E × E => b α k (z.1 - z.2) - b α k z.1) := by
      exact (hbreg.continuous.comp (continuous_fst.sub continuous_snd)).sub
        (hbreg.continuous.comp continuous_fst)
    change Continuous (fun z : E × E => K z.2 *
      (((sobolevWeight q k z.1 : ℝ) : ℂ) * (b α k (z.1 - z.2) - b α k z.1)))
    exact (hKcont.comp continuous_snd).mul ((Complex.continuous_ofReal.comp hW).mul hb)
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    hFcont.aestronglyMeasurable
  have hslice : ∀ w : E,
      eLpNorm (fun η => F η w) 2 volume
        ≤ ENNReal.ofReal (thetaepsHeat ε w *
            (2 ^ (q / 2) * jbr w ^ q * ‖w‖)) * S := by
    intro w
    have hθ0 : 0 ≤ thetaepsHeat ε w := thetaepsHeat_nonneg hε w
    have hsmul : (fun η : E => F η w) = K w • fun η : E =>
        ((sobolevWeight q k η : ℝ) : ℂ) * (b α k (η - w) - b α k η) := by
      funext η
      simp [F, smul_eq_mul]
    calc
      eLpNorm (fun η => F η w) 2 volume
          = ‖K w‖ₑ * eLpNorm (fun η : E =>
              ((sobolevWeight q k η : ℝ) : ℂ) * (b α k (η - w) - b α k η)) 2 volume := by
        rw [hsmul, eLpNorm_const_smul]
      _ ≤ ‖K w‖ₑ * (ENNReal.ofReal (2 ^ (q / 2) * jbr w ^ q * ‖w‖) * S) := by
        gcongr
        exact eLpNorm_sobolevWeight_translate_sub_self_le q hq b hvel hreg α k hmem w
      _ = ENNReal.ofReal (thetaepsHeat ε w *
            (2 ^ (q / 2) * jbr w ^ q * ‖w‖)) * S := by
        have hKn : ‖K w‖ₑ = ENNReal.ofReal (thetaepsHeat ε w) := by
          rw [← ofReal_norm_eq_enorm]
          simp [K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ0]
        rw [hKn, ← mul_assoc, ← ENNReal.ofReal_mul hθ0]
  have hmoment := integrable_thetaepsHeat_jbr_mul_norm (d := d) hε hε1 hq
  have hmomentC : Integrable (fun w : E => thetaepsHeat ε w *
      (2 ^ (q / 2) * jbr w ^ q * ‖w‖)) := by
    have h := hmoment.const_mul (2 ^ (q / 2))
    convert h using 1
    funext w
    ring
  have hprofile : (∫⁻ w, eLpNorm (fun η => F η w) 2 volume ∂volume)
      ≤ ENNReal.ofReal (2 ^ (q / 2) * FunctionSpaces.heatMomentConst d q * ε) * S := by
    calc
      (∫⁻ w, eLpNorm (fun η => F η w) 2 volume ∂volume)
          ≤ ∫⁻ w, ENNReal.ofReal (thetaepsHeat ε w *
              (2 ^ (q / 2) * jbr w ^ q * ‖w‖)) * S ∂volume :=
        lintegral_mono hslice
      _ = (∫⁻ w, ENNReal.ofReal (thetaepsHeat ε w *
              (2 ^ (q / 2) * jbr w ^ q * ‖w‖)) ∂volume) * S := by
        rw [lintegral_mul_const']
        exact ENNReal.sum_ne_top.mpr fun j _ => (hmem j).eLpNorm_ne_top
      _ = ENNReal.ofReal (∫ w : E, thetaepsHeat ε w *
              (2 ^ (q / 2) * jbr w ^ q * ‖w‖)) * S := by
        rw [ofReal_integral_eq_lintegral_ofReal hmomentC]
        filter_upwards with w
        exact mul_nonneg (thetaepsHeat_nonneg hε w)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            (Real.rpow_nonneg (jbr_pos w).le _)) (norm_nonneg w))
      _ ≤ ENNReal.ofReal (2 ^ (q / 2) * FunctionSpaces.heatMomentConst d q * ε) * S := by
        gcongr
        have hreal : (∫ w : E, thetaepsHeat ε w *
              (2 ^ (q / 2) * jbr w ^ q * ‖w‖))
            ≤ 2 ^ (q / 2) * FunctionSpaces.heatMomentConst d q * ε := by
          have hpow0 : 0 ≤ (2 : ℝ) ^ (q / 2) := Real.rpow_nonneg (by norm_num) _
          have hm := integral_thetaepsHeat_jbr_mul_norm_le (d := d) hε hε1 hq
          calc
            (∫ w : E, thetaepsHeat ε w *
                (2 ^ (q / 2) * jbr w ^ q * ‖w‖))
                = 2 ^ (q / 2) * ∫ w : E,
                    thetaepsHeat ε w * jbr w ^ q * ‖w‖ := by
                  rw [← integral_const_mul]
                  apply integral_congr_ae
                  filter_upwards with w
                  ring
            _ ≤ 2 ^ (q / 2) * (FunctionSpaces.heatMomentConst d q * ε) :=
              mul_le_mul_of_nonneg_left hm hpow0
            _ = _ := by ring
        exact hreal
  have hprofile_top : (∫⁻ w, eLpNorm (fun η => F η w) 2 volume ∂volume) ≠ (⊤ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top ?_ hprofile
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun j _ => (hmem j).eLpNorm_ne_top)
  have hmink := FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general
    (mu := (volume : Measure E)) (nu := (volume : Measure E)) (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hFmeas hprofile_top
  have hKint : Integrable K volume := by
    exact (integrable_thetaepsHeat (n := d) hε).ofReal
  have hrepl : ∀ η : E,
      ((sobolevWeight q k η : ℝ) : ℂ) *
          ((∫ ξ, (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η)
        = ∫ w, F η w := by
    intro η
    let g : E → ℂ := fun w => K w * b α k (η - w)
    have hmp := (volume : Measure E).measurePreserving_sub_left η
    have hchange : (∫ ξ, (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) = ∫ w, g w := by
      have hc := hmp.integral_comp (measurableEmbedding_subLeft η) g
      simpa [g, K, sub_sub_cancel] using hc
    have hshift : Integrable g volume := by
      have hc := hmp.integrable_comp_emb (measurableEmbedding_subLeft η) (g := g)
      apply hc.mp
      convert hint η using 1
      funext t
      simp [g, K]
    have hconst : Integrable (fun w => K w * b α k η) volume := hKint.mul_const _
    have hKmass : (∫ w, K w) = (1 : ℂ) := by
      have hof := integral_complex_ofReal
        (f := (thetaepsHeat ε : E → ℝ)) (μ := volume)
      rw [integral_thetaepsHeat (n := d) hε] at hof
      simpa [K] using hof
    rw [hchange]
    calc
      ((sobolevWeight q k η : ℝ) : ℂ) * ((∫ w, g w) - b α k η)
          = ((sobolevWeight q k η : ℝ) : ℂ) *
              ((∫ w, g w) - (∫ w, K w) * b α k η) := by
        rw [hKmass, one_mul]
      _ = ((sobolevWeight q k η : ℝ) : ℂ) *
              ((∫ w, g w) - ∫ w, K w * b α k η) := by
        congr 2
        exact (integral_mul_const (μ := volume) (b α k η) K).symm
      _ = ((sobolevWeight q k η : ℝ) : ℂ) *
              ∫ w, (g w - K w * b α k η) := by
        rw [integral_sub hshift hconst]
      _ = ∫ w, F η w := by
        calc
          ((sobolevWeight q k η : ℝ) : ℂ) * ∫ w, (g w - K w * b α k η)
              = ∫ w, ((sobolevWeight q k η : ℝ) : ℂ) *
                  (g w - K w * b α k η) := (integral_const_mul _ _).symm
          _ = ∫ w, F η w := by
            apply integral_congr_ae
            filter_upwards with w
            dsimp [F, g]
            ring
  calc
    eLpNorm (fun η : E => ((sobolevWeight q k η : ℝ) : ℂ) *
        ((∫ ξ, (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η)) 2 volume
        = eLpNorm (fun η => ∫ w, F η w) 2 volume :=
      eLpNorm_congr_ae (Filter.Eventually.of_forall hrepl)
    _ ≤ (∫⁻ w, eLpNorm (fun η => F η w) 2 volume ∂volume) := hmink.2
    _ ≤ _ := by simpa [S] using hprofile

/-- The weighted `L²` norm of one velocity fibre, in the `ℝ≥0∞` spelling used by
`ennMixedL2`, is the ordinary complex `eLpNorm` of the weighted fibre. -/
theorem ennFiberL2_sobolevWeight_norm_eq_eLpNorm (q : ℝ) (c : MixedCoeffField d d)
    (k : LatticeVec d) (hc : AEStronglyMeasurable (c k) volume) :
    ennFiberL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖c k η‖ₑ) k
      = eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
          ((sobolevWeight q k η : ℝ) : ℂ) * c k η) 2 volume := by
  rw [← ennFiberL2_enorm_eq_eLpNorm
    (fun k η => ((sobolevWeight q k η : ℝ) : ℂ) * c k η) k
    ((Complex.measurable_ofReal.comp (measurable_sobolevWeight q k)).aestronglyMeasurable.mul hc)]
  apply congrArg (fun f => ennFiberL2 f k)
  funext k' η
  rw [enorm_mul, ← ofReal_norm_eq_enorm ((sobolevWeight q k' η : ℝ) : ℂ),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sobolevWeight_pos q k' η).le]

theorem ennFiberL2_sobolevWeight_norm_eq_eLpNorm_real (q : ℝ) (c : MixedCoeffField d d)
    (k : LatticeVec d)
    (hc : AEStronglyMeasurable (fun η => sobolevWeight q k η * ‖c k η‖) volume) :
    ennFiberL2 (fun k η => ENNReal.ofReal (sobolevWeight q k η) * ‖c k η‖ₑ) k
      = eLpNorm (fun η : EuclideanSpace ℝ (Fin d) =>
          sobolevWeight q k η * ‖c k η‖) 2 volume := by
  rw [ennFiberL2, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hc]
  simp only [ENNReal.toReal_ofNat, one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast]
  congr 1
  apply lintegral_congr
  intro η
  rw [← ofReal_norm_eq_enorm (sobolevWeight q k η * ‖c k η‖), Real.norm_of_nonneg
      (mul_nonneg (sobolevWeight_pos q k η).le (norm_nonneg _)),
    ENNReal.ofReal_mul (sobolevWeight_pos q k η).le, ofReal_norm_eq_enorm (c k η)]

set_option maxHeartbeats 800000 in
/-- The `ℝ≥0∞` mixed-norm majorant underlying the heat approximate-identity estimate.  Keeping
this statement before the real-valued headline exposes the finiteness information that would be
lost through `ENNReal.toReal`. -/
theorem ennMixedL2_conv_sub_self_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k))
    (α : Fin d → ℕ)
    (hmem : ∀ (j : Fin d) (k : LatticeVec d), MemLp
      (fun η : EuclideanSpace ℝ (Fin d) =>
        sobolevWeight q0 k η * ‖b (α + Pi.single j 1) k η‖) 2 volume)
    (hfin : ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (b (α + Pi.single j 1))) ≠ ⊤)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) volume) :
    ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η) *
        ‖(∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η‖ₑ)
      ≤ ENNReal.ofReal
          (2 ^ (q0 / 2) * FunctionSpaces.heatMomentConst d q0 * ε *
            ∑ j : Fin d,
              sobolevNormQ q0 (mixedCoeffUncurry (b (α + Pi.single j 1)))) := by
  classical
  let H : MixedCoeffField d d := fun k η =>
    (∫ ξ : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η
  let A : LatticeVec d → ℝ≥0∞ := fun k => eLpNorm
    (fun η : EuclideanSpace ℝ (Fin d) =>
      ((sobolevWeight q0 k η : ℝ) : ℂ) * H k η) 2 volume
  let B : Fin d → LatticeVec d → ℝ≥0∞ := fun j k => eLpNorm
    (fun η : EuclideanSpace ℝ (Fin d) =>
      sobolevWeight q0 k η * ‖b (α + Pi.single j 1) k η‖) 2 volume
  let C : ℝ := 2 ^ (q0 / 2) * FunctionSpaces.heatMomentConst d q0 * ε
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (FunctionSpaces.heatMomentConst_pos d q0).le) hε.le
  have hfib : ∀ k : LatticeVec d, A k ≤ ENNReal.ofReal C * ∑ j : Fin d, B j k := by
    intro k
    simpa only [A, B, C, H] using
      (eLpNorm_sobolevWeight_heatDiff_fibre_le q0 hq0.pos.le hε hε1 b hvel hreg α k
        (fun j => hmem j k) (hint k))
  have hleft :
      ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η) * ‖H k η‖ₑ)
        = ennL2 A := by
    rw [ennMixedL2]
    apply congrArg ennL2
    funext k
    have hb : Continuous (b α k) := (contDiff_velocityMoment_fibre b hvel hreg α k).continuous
    have hθ : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε ξ : ℂ)) := by
      unfold thetaepsHeat
      fun_prop
    have hkernel : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (z.1 - z.2) : ℂ) * b α k z.2) :=
      (hθ.comp (continuous_fst.sub continuous_snd)).mul (hb.comp continuous_snd)
    have hH : AEStronglyMeasurable (H k) volume := by
      exact (hkernel.aestronglyMeasurable.integral_prod_right').sub hb.aestronglyMeasurable
    exact ennFiberL2_sobolevWeight_norm_eq_eLpNorm q0 H k hH
  have hright : ∀ j : Fin d,
      ennL2 (B j) = ENNReal.ofReal
        (sobolevNormQ q0 (mixedCoeffUncurry (b (α + Pi.single j 1)))) := by
    intro j
    rw [← ennMixedL2_weighted_eq_ofReal_sobolevNormQ
      (b (α + Pi.single j 1)) (hfin j), ennMixedL2]
    apply congrArg ennL2
    funext k
    exact (ennFiberL2_sobolevWeight_norm_eq_eLpNorm_real q0
      (b (α + Pi.single j 1)) k (hmem j k).aestronglyMeasurable).symm
  have hmink : ennL2 (fun k : LatticeVec d => ∑ j : Fin d, B j k)
      ≤ ∑ j : Fin d, ennL2 (B j) := by
    simpa only [ennL2, one_div] using
      (FieldTrace.rpow_tsum_sq_finset_sum_le (Finset.univ : Finset (Fin d)) B)
  calc
    ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η) *
        ‖(∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η‖ₑ)
        = ennL2 A := by simpa only [H] using hleft
    _ ≤ ennL2 (fun k : LatticeVec d => ENNReal.ofReal C * ∑ j : Fin d, B j k) :=
      ennL2_mono hfib
    _ = ENNReal.ofReal C * ennL2 (fun k : LatticeVec d => ∑ j : Fin d, B j k) :=
      ennL2_const_mul _ _
    _ ≤ ENNReal.ofReal C * ∑ j : Fin d, ennL2 (B j) := by gcongr
    _ = ENNReal.ofReal C * ∑ j : Fin d,
        ENNReal.ofReal (sobolevNormQ q0
          (mixedCoeffUncurry (b (α + Pi.single j 1)))) := by
      congr 1
      exact Finset.sum_congr rfl fun j _ => hright j
    _ = ENNReal.ofReal (C * ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (b (α + Pi.single j 1)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun j _ => sobolevNormQ_nonneg q0 _), ← ENNReal.ofReal_mul hC0]
    _ = _ := by rfl

/-- The same heat-kernel majorant proves that the regularizer-error field has finite weighted
square.  This companion is kept separate because `sobolevNormQ` itself forgets finiteness through
`ENNReal.toReal`. -/
theorem weightedCoeffSq_conv_sub_self_ne_top (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k))
    (α : Fin d → ℕ)
    (hmem : ∀ (j : Fin d) (k : LatticeVec d), MemLp
      (fun η : EuclideanSpace ℝ (Fin d) =>
        sobolevWeight q0 k η * ‖b (α + Pi.single j 1) k η‖) 2 volume)
    (hfin : ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (b (α + Pi.single j 1))) ≠ ⊤)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) volume) :
    weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (fun k η =>
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η)) ≠ ⊤ := by
  apply weightedCoeffSq_ne_top_of_ennMixedL2_le
    (fun k η =>
      (∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η)
  exact ennMixedL2_conv_sub_self_le P hq0 hε hε1 b hvel hreg α hmem hfin hint

/-- **`lem:P15-reg-error`, heat-convolution half (blueprint item 11).**  The normalized heat
kernel differs from the identity by one velocity derivative: at moment `α`, the weighted mixed
Sobolev error is `O(ε)` times the sum of the `α + e_j` moment norms. -/
theorem sobolevNormQ_conv_sub_self_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ∞ (b 0 k))
    (α : Fin d → ℕ)
    (hmem : ∀ (j : Fin d) (k : LatticeVec d), MemLp
      (fun η : EuclideanSpace ℝ (Fin d) =>
        sobolevWeight q0 k η * ‖b (α + Pi.single j 1) k η‖) 2 volume)
    (hfin : ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (b (α + Pi.single j 1))) ≠ ⊤)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) volume) :
    sobolevNormQ q0
      (mixedCoeffUncurry (fun k η =>
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η))
      ≤ 2 ^ (q0 / 2) * FunctionSpaces.heatMomentConst d q0 * ε *
          ∑ j : Fin d,
            sobolevNormQ q0 (mixedCoeffUncurry (b (α + Pi.single j 1))) := by
  let H : MixedCoeffField d d := fun k η =>
    (∫ ξ : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat ε (η - ξ) : ℂ) * b α k ξ) - b α k η
  let C : ℝ := 2 ^ (q0 / 2) * FunctionSpaces.heatMomentConst d q0 * ε *
    ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (b (α + Pi.single j 1)))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (FunctionSpaces.heatMomentConst_pos d q0).le) hε.le)
      (Finset.sum_nonneg fun j _ => sobolevNormQ_nonneg q0 _)
  apply sobolevNormQ_le_of_ennMixedL2_le H hC0
  simpa only [H, C] using
    (ennMixedL2_conv_sub_self_le P hq0 hε hε1 b hvel hreg α hmem hfin hint)

end

end Limit

end LandauDamping
