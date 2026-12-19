import LandauDamping.Limit.RegLicence.Class
import LandauDamping.Limit.RegFieldModeSum
import LandauDamping.Limit.Existence.Barrier.L2Class

/-!
# Cross-scale field difference

This module isolates the direct trace estimate needed by the P15 regularized Cauchy remainder.
The proof works on the original smooth fibre: an FTC estimate for the heat error spends exactly
one velocity moment, while the cutoff tail spends the fixed polynomial reserve
`pmidOf q0 d - q0 = d + 1`.  It therefore does not assert that heat convolution preserves the
velocity-moment naming equations.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- A polynomially weighted `L²` fibre is `L¹` once the weight order exceeds the dimension.
This is the Cauchy--Schwarz seam used to construct the `L¹` clauses of the shifted `S3RegX`
bundle from the one-extra-moment data. -/
theorem integrable_of_sobolevWeight_sq_integrable {r : ℝ} (hdr : (d : ℝ) < r)
    {k : LatticeVec d} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume)
    (hL2 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k eta * ‖f eta‖) ^ 2) volume) :
    Integrable f volume := by
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg d) hdr.le
  let A : EuclideanSpace ℝ (Fin d) → ℂ := fun eta =>
    ((mixedBracket k eta ^ (-r) : ℝ) : ℂ)
  let B : EuclideanSpace ℝ (Fin d) → ℂ := fun eta =>
    ((sobolevWeight r k eta : ℝ) : ℂ) * f eta
  have hAm : AEStronglyMeasurable A volume := by
    exact (Complex.continuous_ofReal.comp
      ((continuous_mixedBracket k).rpow_const
        (fun eta => Or.inl (mixedBracket_pos k eta).ne'))).aestronglyMeasurable
  have hA2 : MemLp A 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hAm]
    refine (integrable_mixedBracket_rpow_neg hdr k).congr
      (Filter.Eventually.of_forall fun eta => ?_)
    simp only [A, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (mixedBracket_pos k eta).le _)]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (mixedBracket_pos k eta).le]
    congr 1
    ring
  have hwmeas : AEStronglyMeasurable
      (fun eta : EuclideanSpace ℝ (Fin d) => ((sobolevWeight r k eta : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_sobolevWeight r k)).aestronglyMeasurable
  have hBm : AEStronglyMeasurable B volume := hwmeas.mul hf
  have hB2 : MemLp B 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hBm]
    refine hL2.congr (Filter.Eventually.of_forall fun eta => ?_)
    simp only [B, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevWeight_pos r k eta).le]
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hAB : Integrable (A * B) volume :=
    memLp_one_iff_integrable.mp (hA2.mul hB2)
  refine hAB.congr (Filter.Eventually.of_forall fun eta => ?_)
  simp only [Pi.mul_apply, A, B, sobolevWeight_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (mixedBracket_pos k eta)]
  simp

/-- Dropping a nonnegative Sobolev weight from a squared fibre preserves integrability. -/
theorem integrable_norm_sq_of_sobolevWeight_sq_integrable {r : ℝ} (hr : 0 ≤ r)
    {k : LatticeVec d} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume)
    (hL2 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k eta * ‖f eta‖) ^ 2) volume) :
    Integrable (fun eta => ‖f eta‖ ^ 2) volume := by
  refine hL2.mono' (hf.norm.pow 2) (Filter.Eventually.of_forall fun eta => ?_)
  have hn := norm_nonneg (f eta)
  have hw : 1 ≤ sobolevWeight r k eta := one_le_sobolevWeight hr k eta
  have hmul : ‖f eta‖ ≤ sobolevWeight r k eta * ‖f eta‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hn
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hn hmul 2

/-- Smoothness of a named moment, requiring the naming equation only at that moment. -/
theorem contDiff_momentFamilyOn
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    {alpha : Fin d → ℕ} {S : Finset (Fin d → ℕ)} (halpha : alpha ∈ S)
    (hvel : IsVelocityMomentFamilyOn S a)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun zeta : X d => a alpha k (xToEuclidean zeta)) := by
  let c : ℂ := Complex.I ^ (∑ i, alpha i)
  have hc : c ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hname := hvel alpha halpha k
  have hfun : (fun zeta : X d => a alpha k (xToEuclidean zeta)) =
      fun zeta : X d => c⁻¹ *
        CoordSobolev.iteratedCoordDerivX alpha
          (fun z : X d => a 0 k (xToEuclidean z)) zeta := by
    funext zeta
    rw [hname]
    simp [c, hc]
  rw [hfun]
  exact contDiff_const.mul
    (FieldTrace.contDiff_iteratedCoordDerivX alpha (hreg k))

/-- The first coordinate derivative of the zero moment, from the truncated naming equation. -/
theorem euclidCoordDerivX_zero_momentOn
    (q : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (j : Fin d) (k : LatticeVec d) :
    CoordSobolev.euclidCoordDerivX j (a 0 k) =
      fun eta => Complex.I * a (Pi.single j 1) k eta := by
  classical
  have he : Pi.single j 1 ∈ multiIndexLeDeg d (q + 1) := by
    rw [mem_multiIndexLeDeg]
    simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
  have hname : CoordSobolev.euclidCoordDerivFamily (a 0 k) (Pi.single j 1) =
      fun eta => Complex.I * a (Pi.single j 1) k eta := by
    funext eta
    have h := congrFun (hvel (Pi.single j 1) he k) (euclideanToX eta)
    change CoordSobolev.iteratedCoordDerivX (Pi.single j 1)
      (fun ζ => a 0 k (xToEuclidean ζ)) (euclideanToX eta) =
        Complex.I * a (Pi.single j 1) k eta
    simpa only [Function.comp_apply,
      xToEuclidean_euclideanToX, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, pow_one] using h
  have hregE : ContDiff ℝ ∞ (a 0 k) := by
    change ContDiff ℝ ∞ (a 0 k)
    have heq : ((fun ζ : X d => a 0 k (xToEuclidean ζ)) ∘ piLpCLE d) = a 0 k := by
      funext eta
      change a 0 k (xToEuclidean (euclideanToX eta)) = a 0 k eta
      rw [xToEuclidean_euclideanToX]
    rw [← heq]
    exact
      (hreg k).comp (piLpCLE d).contDiff
  have hpeel := CoordSobolev.euclidCoordDerivFamily_add_single
    (0 : Fin d → ℕ) j hregE
  simp only [zero_add] at hpeel
  have hzero : CoordSobolev.euclidCoordDerivFamily (a 0 k) (0 : Fin d → ℕ) = a 0 k :=
    CoordSobolev.euclidCoordDerivFamily_zero _
  rw [hzero] at hpeel
  exact hpeel.symm.trans hname

/-- Pointwise FTC along a velocity-frequency segment, with coordinatewise derivative bounds. -/
theorem norm_sub_le_sum_coordDeriv_bound
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f)
    (B : Fin d → ℝ) (hB : ∀ j eta,
      ‖fderiv ℝ f eta (EuclideanSpace.single j (1 : ℝ))‖ ≤ B j)
    (eta w : EuclideanSpace ℝ (Fin d)) :
    ‖f (eta - w) - f eta‖ ≤ (∑ j, B j) * ‖w‖ := by
  let path : ℝ → ℂ := fun s => f (eta - s • w)
  have hpath : ContDiff ℝ 1 path := by
    dsimp [path]
    exact (hf.of_le (by norm_num)).comp
      (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hderiv : ∀ s : ℝ, deriv path s = -(fderiv ℝ f (eta - s • w)) w := by
    intro s
    have hinner : HasDerivAt (fun r : ℝ => eta - r • w) (-w) s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_sub eta
    have hcomp := (hf.differentiable (by simp) (eta - s • w)).hasFDerivAt.comp_hasDerivAt s hinner
    simpa [path, Function.comp_def] using hcomp.deriv
  let g : ℝ → ℂ := fun s => -(fderiv ℝ f (eta - s • w)) w
  have hFTC : f (eta - w) - f eta =
      ∫ s in (0 : ℝ)..1, g s := by
    have h := intervalIntegral.integral_deriv_of_contDiffOn_Icc hpath.contDiffOn zero_le_one
    calc
      f (eta - w) - f eta = path 1 - path 0 := by simp [path]
      _ = ∫ s in (0 : ℝ)..1, deriv path s := h.symm
      _ = ∫ s in (0 : ℝ)..1, g s := by
        apply intervalIntegral.integral_congr
        intro s _
        exact (hderiv s).trans (by rfl)
  rw [hFTC]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := (∑ j, B j) * ‖w‖) (f := g) (fun s _ => by
      dsimp only [g]
      rw [norm_neg]
      refine (norm_clm_apply_le_sum_coord_mul_norm (fderiv ℝ f (eta - s • w)) w).trans ?_
      gcongr
      exact hB _ (eta - s • w))
  simpa using hnorm

/-- A pointwise first-order approximate-identity estimate for the Landau heat kernel. -/
theorem norm_heatConv_sub_self_le_of_coordDeriv_bound
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hint : ∀ eta : EuclideanSpace ℝ (Fin d), Integrable (fun xi =>
      (thetaepsHeat eps (eta - xi) : ℂ) * f xi) volume)
    (B : Fin d → ℝ) (hB : ∀ j eta,
      ‖fderiv ℝ f eta (EuclideanSpace.single j (1 : ℝ))‖ ≤ B j)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * f xi) - f eta‖ ≤
      FunctionSpaces.heatMomentConst d 0 * eps * ∑ j, B j := by
  let K : EuclideanSpace ℝ (Fin d) → ℂ := fun w => (thetaepsHeat eps w : ℂ)
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun w => K w * (f (eta - w) - f eta)
  have hKint : Integrable K volume := (integrable_thetaepsHeat (n := d) heps).ofReal
  have hchange : (∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * f xi) =
      ∫ w, K w * f (eta - w) := by
    have hc := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left eta
      |>.integral_comp (measurableEmbedding_subLeft eta)
        (fun w => K w * f (eta - w))
    simpa only [K, sub_sub_cancel] using hc
  have hshift : Integrable (fun w => K w * f (eta - w)) volume := by
    have hc := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left eta
      |>.integrable_comp_emb (measurableEmbedding_subLeft eta)
        (g := fun w => K w * f (eta - w))
    apply hc.mp
    convert hint eta using 1
    funext xi
    simp only [Function.comp_apply, K, sub_sub_cancel]
  have hconst : Integrable (fun w => K w * f eta) volume := hKint.mul_const _
  have hmass : (∫ w, K w) = (1 : ℂ) := by
    have hof := integral_complex_ofReal
      (f := (thetaepsHeat eps : EuclideanSpace ℝ (Fin d) → ℝ)) (μ := volume)
    rw [integral_thetaepsHeat (n := d) heps] at hof
    simpa only [K, Complex.ofReal_one] using hof
  have hrepl : (∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * f xi) - f eta = ∫ w, G w := by
    rw [hchange]
    calc
      (∫ w, K w * f (eta - w)) - f eta =
          (∫ w, K w * f (eta - w)) - (∫ w, K w) * f eta := by rw [hmass, one_mul]
      _ = (∫ w, K w * f (eta - w)) - ∫ w, K w * f eta := by
        congr 1
        exact (integral_mul_const (μ := volume) (f eta) K).symm
      _ = ∫ w, (K w * f (eta - w) - K w * f eta) :=
        (integral_sub hshift hconst).symm
      _ = ∫ w, G w := by
        apply integral_congr_ae
        filter_upwards with w
        simp only [G]
        ring
  have hmaj : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat eps w * ((∑ j, B j) * ‖w‖)) volume := by
    have hm := integrable_thetaepsHeat_jbr_mul_norm (d := d) heps heps1 (le_refl (0 : ℝ))
    have hc := hm.const_mul (∑ j, B j)
    convert hc using 1
    funext w
    simp only [Real.rpow_zero, mul_one]
    ring
  rw [hrepl]
  refine (norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · have htheta : 0 ≤ thetaepsHeat eps w := thetaepsHeat_nonneg heps w
    have hdiff := norm_sub_le_sum_coordDeriv_bound hf B hB eta w
    simp only [G, K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htheta]
    exact mul_le_mul_of_nonneg_left hdiff htheta
  · have hm := integral_thetaepsHeat_jbr_mul_norm_le
      (d := d) heps heps1 (le_refl (0 : ℝ))
    have hsum0 : 0 ≤ ∑ j, B j := by
      exact Finset.sum_nonneg fun j _ =>
        le_trans (norm_nonneg _) (hB j eta)
    calc
      (∫ w : EuclideanSpace ℝ (Fin d),
          thetaepsHeat eps w * ((∑ j, B j) * ‖w‖)) =
          (∑ j, B j) * ∫ w : EuclideanSpace ℝ (Fin d),
            thetaepsHeat eps w * jbr w ^ (0 : ℝ) * ‖w‖ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with w
        simp only [Real.rpow_zero, mul_one]
        ring
      _ ≤ (∑ j, B j) * (FunctionSpaces.heatMomentConst d 0 * eps) :=
        mul_le_mul_of_nonneg_left hm hsum0
      _ = _ := by ring

/-- Derivatives of the moment shifted by one coordinate are named by the correspondingly shifted
moments.  Only indices through `q+1` occur. -/
theorem iteratedCoordDerivX_shifted_moment
    (q : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (j : Fin d) (beta : Fin d → ℕ) (hbeta : (∑ i, beta i) ≤ q)
    (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX beta
        (fun zeta : X d => a (Pi.single j 1) k (xToEuclidean zeta)) =
      fun zeta : X d => Complex.I ^ (∑ i, beta i) *
        a (Pi.single j 1 + beta) k (xToEuclidean zeta) := by
  classical
  let e : Fin d → ℕ := Pi.single j 1
  let f0 : X d → ℂ := fun zeta => a 0 k (xToEuclidean zeta)
  let fe : X d → ℂ := fun zeta => a e k (xToEuclidean zeta)
  have hesum : (∑ i, e i) = 1 := by
    simp only [e, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he : e ∈ multiIndexLeDeg d (q + 1) := by
    rw [mem_multiIndexLeDeg]
    rw [hesum]
    omega
  have hbe : beta + e ∈ multiIndexLeDeg d (q + 1) := by
    rw [mem_multiIndexLeDeg]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hesum]
    omega
  have hf0 : ContDiff ℝ ∞ f0 := hreg k
  have hfe : ContDiff ℝ ∞ fe :=
    contDiff_momentFamilyOn a he hvel hreg k
  have hnamee : CoordSobolev.iteratedCoordDerivX e f0 =
      fun zeta : X d => Complex.I * fe zeta := by
    simpa only [e, f0, fe, hesum, pow_one] using hvel e he k
  have hnamebe : CoordSobolev.iteratedCoordDerivX (beta + e) f0 =
      fun zeta : X d => Complex.I ^ ((∑ i, beta i) + 1) *
        a (e + beta) k (xToEuclidean zeta) := by
    have h := hvel (beta + e) hbe k
    simpa only [f0, Pi.add_apply, Finset.sum_add_distrib, hesum,
      add_comm beta e] using h
  have hadd := FieldTrace.iteratedCoordDerivX_add beta e hf0
  rw [hnamebe, hnamee,
    iteratedCoordDerivX_complex_const_mul beta Complex.I hfe] at hadd
  funext zeta
  have hz := congrFun hadd zeta
  simp only [pow_succ] at hz
  have hc : Complex.I *
      (Complex.I ^ (∑ i, beta i) * a (e + beta) k (xToEuclidean zeta)) =
      Complex.I * CoordSobolev.iteratedCoordDerivX beta fe zeta := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hz
  have hcancel := mul_left_cancel₀ Complex.I_ne_zero hc
  simpa only [e, fe] using hcancel.symm

/-- The one-extra-moment weighted `L²` data construct the full `S3RegX` bundle for every
first-shifted fibre. -/
theorem shiftedMoment_s3RegX
    (q : ℕ) {r : ℝ} (hdr : (d : ℝ) < r) (hr : 0 ≤ r)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (hmeas : ∀ alpha k, AEStronglyMeasurable (a alpha k) volume)
    (hL2 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight r k eta * ‖a alpha k eta‖) ^ 2) volume)
    (j : Fin d) (k : LatticeVec d) :
    S3RegX q (fun zeta : X d =>
      a (Pi.single j 1) k (xToEuclidean zeta)) := by
  classical
  let e : Fin d → ℕ := Pi.single j 1
  have hesum : (∑ i, e i) = 1 := by
    simp only [e, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he : e ∈ multiIndexLeDeg d (q + 1) := by
    rw [mem_multiIndexLeDeg, hesum]
    omega
  have hidx : ∀ beta : Fin d → ℕ, (∑ i, beta i) ≤ q →
      e + beta ∈ multiIndexLeDeg d (q + 1) := by
    intro beta hbeta
    rw [mem_multiIndexLeDeg]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hesum]
    omega
  have hderiv : ∀ beta : Fin d → ℕ, (∑ i, beta i) ≤ q →
      CoordSobolev.iteratedCoordDerivX beta
          (fun zeta : X d => a e k (xToEuclidean zeta)) =
        fun zeta : X d => Complex.I ^ (∑ i, beta i) *
          a (e + beta) k (xToEuclidean zeta) := by
    intro beta hbeta
    simpa only [e] using
      iteratedCoordDerivX_shifted_moment q a hvel hreg j beta hbeta k
  refine ⟨CoordSobolev.contDiff_nat_of_infty
    (contDiff_momentFamilyOn a he hvel hreg k) (q + 2), ?_, ?_⟩
  · intro beta hbeta
    rw [hderiv beta hbeta]
    have hbE : Integrable (a (e + beta) k) volume :=
      integrable_of_sobolevWeight_sq_integrable hdr (hmeas _ _) (hL2 k _ (hidx beta hbeta))
    have hbX : Integrable
        (fun zeta : X d => a (e + beta) k (xToEuclidean zeta)) volume :=
      by
        have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        change Integrable ((a (e + beta) k) ∘ xToEuclidean) volume
        rw [(xToEuclidean_measurePreserving d).integrable_comp_emb hemb]
        exact hbE
    exact hbX.const_mul _
  · intro beta hbeta
    rw [hderiv beta hbeta]
    have hbSq : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        ‖a (e + beta) k eta‖ ^ 2) volume :=
      integrable_norm_sq_of_sobolevWeight_sq_integrable hr (hmeas _ _)
        (hL2 k _ (hidx beta hbeta))
    have hbE : MemLp (a (e + beta) k) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (hmeas _ _)).mpr hbSq
    have hbX : MemLp
        (fun zeta : X d => a (e + beta) k (xToEuclidean zeta)) 2 volume :=
      hbE.comp_measurePreserving (xToEuclidean_measurePreserving d)
    exact hbX.const_mul _

/-- Pointwise control of a first velocity moment from the one-extra-moment fibre budget.  The
embedding is deliberately unweighted in velocity; the lattice Sobolev weight is restored after
the estimate, which avoids asking for an `S3RegX` bundle of a weighted shifted fibre. -/
theorem norm_shiftedMoment_le_sum_fibreSq_zero
    (q : ℕ) (hq : d < 2 * q) {r : ℝ} (hdr : (d : ℝ) < r) (hr : 0 ≤ r)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (hmeas : ∀ alpha k, AEStronglyMeasurable (a alpha k) volume)
    (hL2 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight r k eta * ‖a alpha k eta‖) ^ 2) volume)
    (j : Fin d) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖a (Pi.single j 1) k eta‖ ≤
      Csup d q 0 0 0 * ∑ beta ∈ multiIndexLeDeg d q,
        Real.sqrt (fibreSq 0 (a (Pi.single j 1 + beta)) k) := by
  classical
  let ashift : (Fin d → ℕ) → MixedCoeffField d d :=
    fun beta => a (Pi.single j 1 + beta)
  have hvelShift : IsVelocityMomentFamilyOn (multiIndexLeDeg d q) ashift := by
    intro beta hbeta k'
    rw [mem_multiIndexLeDeg] at hbeta
    simpa only [ashift, add_zero] using
      iteratedCoordDerivX_shifted_moment q a hvel hreg j beta hbeta k'
  have hregShift : ∀ k' : LatticeVec d, S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight 0 0 0 k' (xToEuclidean zeta) : ℝ) : ℂ) *
        ashift 0 k' (xToEuclidean zeta)) := by
    intro k'
    simpa only [ashift, add_zero, sobolevGevreyWeight_zero_zero,
      sobolevWeight_apply, Real.rpow_zero, Complex.ofReal_one, one_mul] using
      shiftedMoment_s3RegX q hdr hr a hvel hreg hmeas hL2 j k'
  have hL2Shift : ∀ beta ∈ multiIndexLeDeg d q,
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight 0 0 0 k xi * ‖ashift beta k xi‖) ^ 2) := by
    intro beta hbeta
    rw [mem_multiIndexLeDeg] at hbeta
    have hidx : Pi.single j 1 + beta ∈ multiIndexLeDeg d (q + 1) := by
      rw [mem_multiIndexLeDeg]
      classical
      simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      omega
    simpa only [ashift, sobolevGevreyWeight_zero_zero, sobolevWeight_apply,
      Real.rpow_zero, one_mul] using
      integrable_norm_sq_of_sobolevWeight_sq_integrable hr (hmeas _ _) (hL2 k _ hidx)
  have h := fiber_sup_le_moment_sum_on q hq (le_refl (0 : ℝ)) zero_le_one ashift
    hvelShift hregShift k hL2Shift eta
  simpa only [ashift, add_zero, fibreSq, sobolevGevreyWeight_zero_zero,
    sobolevWeight_apply, Real.rpow_zero, one_mul] using h

/-- The lattice Sobolev weight can be moved inside a fibre square root. -/
theorem latticeBracket_rpow_mul_sqrt_fibreSq_zero_le
    {q0 : ℝ} (hq0 : 0 ≤ q0) (f : MixedCoeffField d d) (k : LatticeVec d)
    (hmeas : AEStronglyMeasurable (f k) volume)
    (hint : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight q0 k eta * ‖f k eta‖) ^ 2) volume) :
    latticeBracket k ^ q0 * Real.sqrt (fibreSq 0 f k) ≤
      Real.sqrt (fibreSq q0 f k) := by
  have hzero : Integrable (fun eta : EuclideanSpace ℝ (Fin d) => ‖f k eta‖ ^ 2) volume :=
    integrable_norm_sq_of_sobolevWeight_sq_integrable hq0 hmeas hint
  have hA0 : 0 ≤ latticeBracket k ^ q0 :=
    Real.rpow_nonneg (latticeBracket_nonneg k) _
  have hInt : (latticeBracket k ^ q0) ^ 2 * fibreSq 0 f k ≤ fibreSq q0 f k := by
    rw [fibreSq, fibreSq]
    simp only [sobolevWeight_apply, Real.rpow_zero, one_mul]
    rw [← integral_const_mul]
    refine integral_mono (hzero.const_mul _) hint ?_
    intro eta
    have hbr : latticeBracket k ^ q0 ≤ mixedBracket k eta ^ q0 :=
      Real.rpow_le_rpow (latticeBracket_nonneg k)
        (Background.latticeBracket_le_mixedBracket k eta) hq0
    have hn := norm_nonneg (f k eta)
    nlinarith [pow_le_pow_left₀ hA0 hbr 2, sq_nonneg (‖f k eta‖)]
  calc
    latticeBracket k ^ q0 * Real.sqrt (fibreSq 0 f k)
        = Real.sqrt ((latticeBracket k ^ q0) ^ 2) *
            Real.sqrt (fibreSq 0 f k) := by rw [Real.sqrt_sq hA0]
    _ = Real.sqrt ((latticeBracket k ^ q0) ^ 2 * fibreSq 0 f k) := by
      rw [Real.sqrt_mul (sq_nonneg _)]
    _ ≤ Real.sqrt (fibreSq q0 f k) := Real.sqrt_le_sqrt hInt

/-- The heat part of the direct trace error, with the lattice Sobolev weight restored. -/
theorem latticeBracket_rpow_mul_norm_heatConv_sub_self_le
    (q : ℕ) (hq : d < 2 * q) {q0 r eps : ℝ}
    (hq0 : 0 ≤ q0) (hdr : (d : ℝ) < r) (hr : 0 ≤ r)
    (heps : 0 < eps) (heps1 : eps ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (hmeas : ∀ alpha k, AEStronglyMeasurable (a alpha k) volume)
    (hL2 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight r k eta * ‖a alpha k eta‖) ^ 2) volume)
    (hL2q0 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight q0 k eta * ‖a alpha k eta‖) ^ 2) volume)
    (k : LatticeVec d)
    (hint : ∀ eta : EuclideanSpace ℝ (Fin d), Integrable (fun xi =>
      (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) volume)
    (eta : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ q0 *
        ‖(∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) - a 0 k eta‖ ≤
      FunctionSpaces.heatMomentConst d 0 * eps * Csup d q 0 0 0 *
        ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq q0 (a (Pi.single j 1 + beta)) k) := by
  classical
  let B : Fin d → ℝ := fun j => Csup d q 0 0 0 *
    ∑ beta ∈ multiIndexLeDeg d q,
      Real.sqrt (fibreSq 0 (a (Pi.single j 1 + beta)) k)
  have hregE : ContDiff ℝ ∞ (a 0 k) := by
    have heq : ((fun ζ : X d => a 0 k (xToEuclidean ζ)) ∘ piLpCLE d) = a 0 k := by
      funext eta
      change a 0 k (xToEuclidean (euclideanToX eta)) = a 0 k eta
      rw [xToEuclidean_euclideanToX]
    rw [← heq]
    exact
      (hreg k).comp (piLpCLE d).contDiff
  have hcoord : ∀ j eta',
      ‖fderiv ℝ (a 0 k) eta' (EuclideanSpace.single j (1 : ℝ))‖ ≤ B j := by
    intro j eta'
    have hname := congrFun (euclidCoordDerivX_zero_momentOn q a hvel hreg j k) eta'
    rw [CoordSobolev.euclidCoordDerivX_eq_fderiv j eta'
      (hregE.differentiable (by simp) eta')] at hname
    calc
      ‖fderiv ℝ (a 0 k) eta' (EuclideanSpace.single j (1 : ℝ))‖
          = ‖Complex.I * a (Pi.single j 1) k eta'‖ := congrArg norm hname
      _ = ‖a (Pi.single j 1) k eta'‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ B j :=
        norm_shiftedMoment_le_sum_fibreSq_zero q hq hdr hr a hvel hreg hmeas hL2 j k eta'
  have hheat := norm_heatConv_sub_self_le_of_coordDeriv_bound
    (d := d) heps heps1 hregE hint B hcoord eta
  have hA0 : 0 ≤ latticeBracket k ^ q0 :=
    Real.rpow_nonneg (latticeBracket_nonneg k) _
  have hsum : latticeBracket k ^ q0 * ∑ j, B j ≤
      Csup d q 0 0 0 * ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
        Real.sqrt (fibreSq q0 (a (Pi.single j 1 + beta)) k) := by
    dsimp only [B]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      latticeBracket k ^ q0 *
          (Csup d q 0 0 0 * ∑ beta ∈ multiIndexLeDeg d q,
            Real.sqrt (fibreSq 0 (a (Pi.single j 1 + beta)) k)) =
          Csup d q 0 0 0 *
            (latticeBracket k ^ q0 * ∑ beta ∈ multiIndexLeDeg d q,
              Real.sqrt (fibreSq 0 (a (Pi.single j 1 + beta)) k)) := by ring
      _ ≤ Csup d q 0 0 0 * ∑ beta ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq q0 (a (Pi.single j 1 + beta)) k) := by
        refine mul_le_mul_of_nonneg_left ?_ (Csup_pos d q hq 0 0 0).le
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun beta hbeta => ?_
        have hidx : Pi.single j 1 + beta ∈ multiIndexLeDeg d (q + 1) := by
          rw [mem_multiIndexLeDeg] at hbeta ⊢
          simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          omega
        exact latticeBracket_rpow_mul_sqrt_fibreSq_zero_le hq0
          (a (Pi.single j 1 + beta)) k (hmeas _ _) (hL2q0 k _ hidx)
  calc
    latticeBracket k ^ q0 *
        ‖(∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) - a 0 k eta‖
        ≤ latticeBracket k ^ q0 *
            (FunctionSpaces.heatMomentConst d 0 * eps * ∑ j, B j) :=
          mul_le_mul_of_nonneg_left hheat hA0
    _ = FunctionSpaces.heatMomentConst d 0 * eps *
          (latticeBracket k ^ q0 * ∑ j, B j) := by ring
    _ ≤ FunctionSpaces.heatMomentConst d 0 * eps *
          (Csup d q 0 0 0 * ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
            Real.sqrt (fibreSq q0 (a (Pi.single j 1 + beta)) k)) := by
          exact mul_le_mul_of_nonneg_left hsum
            (mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le heps.le)
    _ = _ := by ring

/-- Polynomial reserve at a mode removed by `Pieps`. -/
theorem latticeBracket_rpow_le_eps_gap_mul_mixedBracket_rpow_of_Pieps_ne_one
    {q0 r eps : ℝ} (hq0 : 0 ≤ q0) (hqr : q0 ≤ r) (heps : 0 < eps)
    {k : LatticeVec d} (hcut : Pieps eps k ≠ 1)
    (eta : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ q0 ≤ eps ^ (r - q0) * mixedBracket k eta ^ r := by
  have hgap : 0 ≤ r - q0 := sub_nonneg.mpr hqr
  have hk : eps⁻¹ < latticeNorm k := by
    by_contra hcon
    exact hcut (Pieps_eq_one_of_le (not_lt.mp hcon))
  have hmix : eps⁻¹ < mixedBracket k eta :=
    lt_of_lt_of_le hk (latticeNorm_le_mixedBracket k eta)
  have heinv : 0 < eps⁻¹ := inv_pos.mpr heps
  have hdecay : mixedBracket k eta ^ (-(r - q0)) ≤ eps ^ (r - q0) := by
    have hmono : (eps⁻¹) ^ (r - q0) ≤ mixedBracket k eta ^ (r - q0) :=
      Real.rpow_le_rpow heinv.le hmix.le hgap
    have hpos : 0 < (eps⁻¹) ^ (r - q0) := Real.rpow_pos_of_pos heinv _
    have hval : ((eps⁻¹) ^ (r - q0))⁻¹ = eps ^ (r - q0) := by
      rw [Real.inv_rpow heps.le, inv_inv]
    rw [Real.rpow_neg (mixedBracket_pos k eta).le, ← hval]
    exact inv_anti₀ hpos hmono
  have hlat : latticeBracket k ^ q0 ≤ mixedBracket k eta ^ q0 :=
    Real.rpow_le_rpow (latticeBracket_nonneg k)
      (Background.latticeBracket_le_mixedBracket k eta) hq0
  calc
    latticeBracket k ^ q0 ≤ mixedBracket k eta ^ q0 := hlat
    _ = mixedBracket k eta ^ r * mixedBracket k eta ^ (-(r - q0)) := by
      rw [← Real.rpow_add (mixedBracket_pos k eta)]
      congr 1
      ring
    _ ≤ mixedBracket k eta ^ r * eps ^ (r - q0) :=
      mul_le_mul_of_nonneg_left hdecay
        (Real.rpow_nonneg (mixedBracket_nonneg k eta) _)
    _ = _ := by ring

/-- Pointwise cutoff error at the trace, paid by a polynomial reserve. -/
theorem latticeBracket_rpow_mul_norm_Pieps_sub_one_le
    (q : ℕ) (hq : d < 2 * q) {q0 r eps : ℝ}
    (hq0 : 0 ≤ q0) (hqr : q0 ≤ r) (heps : 0 < eps)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d q) a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight r 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
        a 0 k (xToEuclidean zeta)))
    (hL2 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d q,
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight r k eta * ‖a alpha k eta‖) ^ 2) volume)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ q0 *
        ‖(Pieps eps k : ℂ) * a 0 k eta - a 0 k eta‖ ≤
      eps ^ (r - q0) * Csup d q 0 0 r *
        ∑ alpha ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq r (a alpha) k) := by
  by_cases hcut : Pieps eps k = 1
  · simp only [hcut, Complex.ofReal_one, one_mul, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg heps.le _)
      (Csup_pos d q hq 0 0 r).le)
      (Finset.sum_nonneg fun alpha _ => Real.sqrt_nonneg _)
  · have hzero : Pieps eps k = 0 := by
      have hk : eps⁻¹ < latticeNorm k := by
        by_contra hcon
        exact hcut (Pieps_eq_one_of_le (not_lt.mp hcon))
      exact Pieps_eq_zero_of_lt hk
    simp only [hzero, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
    have htrace := fiber_sup_le_moment_sum_on q hq (le_refl (0 : ℝ)) zero_le_one a
      hvel hreg k (fun alpha halpha => by
        simpa only [sobolevGevreyWeight_zero_zero] using hL2 k alpha halpha) eta
    have htrace' : mixedBracket k eta ^ r * ‖a 0 k eta‖ ≤
        Csup d q 0 0 r * ∑ alpha ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq r (a alpha) k) := by
      simpa only [fibreSq, sobolevGevreyWeight_zero_zero, sobolevWeight_apply] using htrace
    have hlat :=
      latticeBracket_rpow_le_eps_gap_mul_mixedBracket_rpow_of_Pieps_ne_one
        hq0 hqr heps hcut eta
    calc
      latticeBracket k ^ q0 * ‖a 0 k eta‖ ≤
          (eps ^ (r - q0) * mixedBracket k eta ^ r) * ‖a 0 k eta‖ :=
        mul_le_mul_of_nonneg_right hlat (norm_nonneg _)
      _ = eps ^ (r - q0) * (mixedBracket k eta ^ r * ‖a 0 k eta‖) := by ring
      _ ≤ eps ^ (r - q0) *
          (Csup d q 0 0 r * ∑ alpha ∈ multiIndexLeDeg d q,
            Real.sqrt (fibreSq r (a alpha) k)) :=
        mul_le_mul_of_nonneg_left htrace' (Real.rpow_nonneg heps.le _)
      _ = _ := by ring

/-- Full direct trace error for one regularization scale: heat error plus cutoff error. -/
theorem latticeBracket_rpow_mul_norm_Jeps_sub_self_le
    (q : ℕ) (hq : d < 2 * q) {q0 r eps : ℝ}
    (hq0 : 0 ≤ q0) (hdr : (d : ℝ) < r) (hqr : q0 ≤ r)
    (heps : 0 < eps) (heps1 : eps ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvelTop : IsVelocityMomentFamilyOn (multiIndexLeDeg d (q + 1)) a)
    (hreg0 : ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => a 0 k (xToEuclidean zeta)))
    (hregR : ∀ k : LatticeVec d, S3RegX q (fun zeta : X d =>
      ((sobolevGevreyWeight r 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
        a 0 k (xToEuclidean zeta)))
    (hmeas : ∀ alpha k, AEStronglyMeasurable (a alpha k) volume)
    (hL2R : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight r k eta * ‖a alpha k eta‖) ^ 2) volume)
    (hL2q0 : ∀ k, ∀ alpha ∈ multiIndexLeDeg d (q + 1),
      Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight q0 k eta * ‖a alpha k eta‖) ^ 2) volume)
    (hint : ∀ k eta, Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) volume)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ q0 * ‖Jeps eps (a 0) k eta - a 0 k eta‖ ≤
      FunctionSpaces.heatMomentConst d 0 * eps * Csup d q 0 0 0 *
          ∑ j : Fin d, ∑ beta ∈ multiIndexLeDeg d q,
            Real.sqrt (fibreSq q0 (a (Pi.single j 1 + beta)) k)
        + eps ^ (r - q0) * Csup d q 0 0 r *
          ∑ alpha ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq r (a alpha) k) := by
  have hheat := latticeBracket_rpow_mul_norm_heatConv_sub_self_le q hq hq0 hdr
    (le_trans (Nat.cast_nonneg d) hdr.le) heps heps1 a hvelTop hreg0 hmeas hL2R hL2q0 k
      (hint k) eta
  have hmono : ∀ alpha ∈ multiIndexLeDeg d q,
      alpha ∈ multiIndexLeDeg d (q + 1) := by
    intro alpha halpha
    rw [mem_multiIndexLeDeg] at halpha ⊢
    omega
  have hcut := latticeBracket_rpow_mul_norm_Pieps_sub_one_le q hq hq0 hqr heps a
    (fun alpha halpha k' => hvelTop alpha (hmono alpha halpha) k') hregR
    (fun k' alpha halpha => hL2R k' alpha (hmono alpha halpha)) k eta
  rw [Jeps_apply]
  have halg : (Pieps eps k : ℂ) *
        (∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) - a 0 k eta =
      (Pieps eps k : ℂ) *
          ((∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) - a 0 k eta)
        + ((Pieps eps k : ℂ) * a 0 k eta - a 0 k eta) := by ring
  rw [halg]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (Real.rpow_nonneg (latticeBracket_nonneg k) _)) ?_
  have hp : ‖((Pieps eps k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pieps_nonneg eps k)]
    exact Pieps_le_one eps k
  calc
    latticeBracket k ^ q0 *
        (‖(Pieps eps k : ℂ) *
            ((∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) - a 0 k eta)‖ +
          ‖(Pieps eps k : ℂ) * a 0 k eta - a 0 k eta‖)
        ≤ latticeBracket k ^ q0 *
            ‖(∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * a 0 k xi) - a 0 k eta‖
          + latticeBracket k ^ q0 *
            ‖(Pieps eps k : ℂ) * a 0 k eta - a 0 k eta‖ := by
          rw [mul_add]
          refine add_le_add ?_ le_rfl
          have hA0 : 0 ≤ latticeBracket k ^ q0 :=
            Real.rpow_nonneg (latticeBracket_nonneg k) _
          refine mul_le_mul_of_nonneg_left ?_ hA0
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hp
    _ ≤ _ := add_le_add hheat hcut

end

end Limit

end LandauDamping
