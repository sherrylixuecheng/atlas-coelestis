import LandauDamping.Limit.RegularizerError.HeatDiff
import LandauDamping.Limit.RegularizerError.CutoffDiff

/-!
# The combined regularizer error

This module combines the velocity-frequency heat error with the spatial mode-cutoff error.

The source blueprint proposed a bound linear in `epsilon` for every `q0Admissible P q0`.  In that
generality the cutoff estimate has rate `epsilon ^ nuOf P q0`, where admissibility gives only
`0 < nuOf P q0`, not `1 <= nuOf P q0`.  The faithful general-order modulus is therefore
`epsilon + epsilon ^ nuOf P q0` (equivalently, up to constants on `(0,1]`,
`epsilon ^ min 1 (nuOf P q0)`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The one-moment-lower version of `xlowNorm`.  This is the natural target for the heat error,
whose velocity FTC estimate consumes `alpha + e_j`. -/
noncomputable def xlowNormLo (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : ℝ :=
  ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1), sobolevNormQ q (a alpha)

theorem xlowNormLo_le_xlowNorm (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xlowNormLo P q a ≤ xlowNorm P q a := by
  rw [xlowNormLo, xlowNorm]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro alpha halpha
    rw [mem_multiIndexLeDeg] at halpha ⊢
    exact halpha.trans (Nat.sub_le _ _)
  · intro alpha _ _
    exact sobolevNormQ_nonneg q (a alpha)

theorem xlowNormLo_add_le (P : LDParameters d) (q : ℝ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (a alpha) (coeffMeasure d d))
    (hb : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (b alpha) (coeffMeasure d d))
    (hafin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q) (a alpha) ≠ ⊤)
    (hbfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q) (b alpha) ≠ ⊤) :
    xlowNormLo P q (a + b) ≤ xlowNormLo P q a + xlowNormLo P q b := by
  rw [xlowNormLo, xlowNormLo, xlowNormLo, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun alpha halpha => ?_
  exact sobolevNormQ_add_le q (ha alpha halpha) (hb alpha halpha)
    (hafin alpha halpha) (hbfin alpha halpha)

theorem xlowNormLo_sub_le (P : LDParameters d) (q : ℝ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (a alpha) (coeffMeasure d d))
    (hb : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (b alpha) (coeffMeasure d d))
    (hafin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q) (a alpha) ≠ ⊤)
    (hbfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q) (b alpha) ≠ ⊤) :
    xlowNormLo P q (a - b) ≤ xlowNormLo P q a + xlowNormLo P q b := by
  rw [xlowNormLo, xlowNormLo, xlowNormLo, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun alpha halpha => ?_
  exact sobolevNormQ_sub_le q (ha alpha halpha) (hb alpha halpha)
    (hafin alpha halpha) (hbfin alpha halpha)

/-- Every named velocity moment is measurable on the mixed carrier once the zeroth fibres are
smooth. -/
theorem continuous_momentFamily
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b 0 k))
    (alpha : Fin d → ℕ) (k : LatticeVec d) : Continuous (b alpha k) := by
  let c : ℂ := Complex.I ^ (∑ i, alpha i)
  have hc : c ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have halpha : CoordSobolev.euclidCoordDerivFamily (b 0 k) alpha =
      fun eta => c * b alpha k eta := by
    funext eta
    have h := congrFun (hvel alpha k) (euclideanToX eta)
    change CoordSobolev.iteratedCoordDerivX alpha (fun ζ => b 0 k (xToEuclidean ζ))
      (euclideanToX eta) = c * b alpha k eta
    simpa only [Function.comp_apply, xToEuclidean_euclideanToX, c] using h
  have hb : b alpha k =
      fun eta => c⁻¹ * CoordSobolev.euclidCoordDerivFamily (b 0 k) alpha eta := by
    funext eta
    rw [halpha]
    simp [hc]
  rw [hb]
  exact (contDiff_const.mul
    (CoordSobolev.contDiff_euclidCoordDerivFamily alpha (hreg k))).continuous

theorem aestronglyMeasurable_mixedCoeffUncurry_momentFamily
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b 0 k))
    (alpha : Fin d → ℕ) :
    AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d) := by
  exact (measurable_from_prod_countable_right fun k =>
    (continuous_momentFamily b hvel hreg alpha k).measurable).aestronglyMeasurable

/-- Mixed-carrier measurability of the heat-convolution error. -/
theorem aestronglyMeasurable_heatDiff {eps : ℝ} (heps : 0 < eps)
    (c : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (hL2 : MixedCoeffL2 c) (hcont : ∀ k : LatticeVec d, Continuous (c k)) :
    AEStronglyMeasurable (mixedCoeffUncurry (fun k eta =>
      (∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * c k xi) - c k eta))
      (coeffMeasure d d) := by
  have hcontinuous : ∀ k : LatticeVec d, Continuous (fun eta =>
      (∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * c k xi) - c k eta) := by
    intro k
    exact (continuous_convHeat heps c hmeas hL2 k).sub
      (hcont k)
  exact (measurable_from_prod_countable_right fun k =>
    (hcontinuous k).measurable).aestronglyMeasurable

theorem aestronglyMeasurable_Pieps_mul (eps : ℝ) (c : MixedCoeffField d d)
    (hc : AEStronglyMeasurable (mixedCoeffUncurry c) (coeffMeasure d d)) :
    AEStronglyMeasurable
      (mixedCoeffUncurry (fun k eta => (Pieps eps k : ℂ) * c k eta))
      (coeffMeasure d d) := by
  have hpi : Measurable (fun p : CoeffIndex d d => ((Pieps eps p.1 : ℝ) : ℂ)) := by
    exact Complex.measurable_ofReal.comp
      ((measurable_of_countable (f := fun k : LatticeVec d => Pieps eps k)).comp measurable_fst)
  exact hpi.aestronglyMeasurable.mul hc

/-- The regularized coefficient field is measurable on the mixed carrier. -/
theorem aestronglyMeasurable_mixedCoeffUncurry_Jeps {eps : ℝ} (heps : 0 < eps)
    (c : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (hL2 : MixedCoeffL2 c) :
    AEStronglyMeasurable (mixedCoeffUncurry (Jeps eps c)) (coeffMeasure d d) := by
  have hmeasurable : Measurable (mixedCoeffUncurry (Jeps eps c)) := by
    exact measurable_from_prod_countable_right fun k =>
      (densityTrace_wellDefined heps c hmeas hL2 k).measurable
  exact hmeasurable.aestronglyMeasurable

/-- Sobolev finiteness is preserved by `Jeps`.  This is the finiteness half implicit in the
landed bare-weight boundedness proof, exposed here for subsequent triangle inequalities. -/
theorem weightedCoeffSq_Jeps_ne_top {q eps : ℝ} (hq : 0 ≤ q)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (c : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (c k) volume)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Jeps eps c)) ≠ ⊤ := by
  have hkey : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Jeps eps c))
      ≤ ENNReal.ofReal (CJlow d q) ^ 2
        * weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) := by
    rw [weightedCoeffSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k =>
      lintegral_sobolev_Jeps_le hq heps heps1 c hmeas k
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin) hkey

theorem weightedCoeffSq_sobolev_ne_top_of_gevrey (P : LDParameters d) (t : ℝ)
    {q : ℝ} (hq : q ≤ P.sigma + 1) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hfin ?_
  exact weightedCoeffSq_mono_weight
    (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t hq k eta)
    (mixedCoeffUncurry c)

theorem mixedCoeffL2_of_gevrey_ne_top (P : LDParameters d) (t : ℝ)
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (mixedCoeffUncurry c) ≠ ⊤) :
    MixedCoeffL2 c := by
  rw [MixedCoeffL2, mixedCoeffSquare]
  refine (lt_top_iff_ne_top).2 (ne_top_of_le_ne_top hfin ?_)
  exact weightedCoeffSq_mono_weight
    (fun k eta => one_le_sobolevGevreyWeight
      (by linarith [sigma_nonneg P]) (lam_pos P t).le P.s k eta)
    (mixedCoeffUncurry c)

/-- Multiplication by the sharp spatial cutoff is a contraction in every bare Sobolev norm. -/
theorem sobolevNormQ_Pieps_mul_le (q eps : ℝ) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    sobolevNormQ q (mixedCoeffUncurry (fun k eta => (Pieps eps k : ℂ) * c k eta))
      ≤ sobolevNormQ q (mixedCoeffUncurry c) := by
  rw [sobolevNormQ_def, sobolevNormQ_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  refine weightedCoeffSq_mono_field _ (fun k => Filter.Eventually.of_forall (fun eta => ?_))
  simp only [mixedCoeffUncurry_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Pieps_nonneg eps k)]
  exact mul_le_of_le_one_left (norm_nonneg (c k eta)) (Pieps_le_one eps k)

theorem weightedCoeffSq_Pieps_mul_ne_top (q eps : ℝ) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (fun k eta => (Pieps eps k : ℂ) * c k eta)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hfin ?_
  refine weightedCoeffSq_mono_field _ (fun k => Filter.Eventually.of_forall (fun eta => ?_))
  simp only [mixedCoeffUncurry_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Pieps_nonneg eps k)]
  exact mul_le_of_le_one_left (norm_nonneg (c k eta)) (Pieps_le_one eps k)

/-- A uniform constant for the combined heat and cutoff errors.  The factor `d` comes from
summing the one-coordinate velocity derivatives after each fixed coordinate shift has been
injected into the full moment-index set. -/
noncomputable def jRate (d : ℕ) (_P : LDParameters d) (q0 : ℝ) : ℝ :=
  1 + (d : ℝ) * (2 ^ (q0 / 2) * FunctionSpaces.heatMomentConst d q0)

theorem jRate_pos (d : ℕ) (P : LDParameters d) (q0 : ℝ) : 0 < jRate d P q0 := by
  rw [jRate]
  have hpow : 0 < (2 : ℝ) ^ (q0 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hmoment : 0 < FunctionSpaces.heatMomentConst d q0 :=
    FunctionSpaces.heatMomentConst_pos d q0
  positivity

/-- The general-`q0` convergence modulus.  The second term is forced by the spectral gap
`nuOf P q0`; it cannot uniformly be replaced by `epsilon` under `q0Admissible` alone. -/
noncomputable def jModulus (P : LDParameters d) (q0 eps : ℝ) : ℝ :=
  eps + eps ^ nuOf P q0

theorem jModulus_pos {P : LDParameters d} {q0 eps : ℝ}
    (_hq0 : q0Admissible P q0) (heps : 0 < eps) : 0 < jModulus P q0 eps := by
  rw [jModulus]
  exact add_pos heps (Real.rpow_pos_of_pos heps _)

theorem jModulus_mono {P : LDParameters d} {q0 eps eps' : ℝ}
    (hq0 : q0Admissible P q0) (heps : 0 < eps) (hleeps : eps ≤ eps') :
    jModulus P q0 eps ≤ jModulus P q0 eps' := by
  rw [jModulus, jModulus]
  exact add_le_add hleeps
    (Real.rpow_le_rpow heps.le hleeps (nuOf_pos hq0).le)

/-- A fixed coordinate shift injects the low moment indices into the full energy range.  The
extra hypothesis is already a field of the downstream regularity class; it also rules out the
`Nat.floor P.m = 0` truncation pathology. -/
theorem sum_low_shifted_gevreyNormB_le (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) {M : ℝ}
    (hM : ∑ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b beta)) ≤ M) (j : Fin d) :
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
        gevreyNormB P t (mixedCoeffUncurry (b (alpha + Pi.single j 1))) ≤ M := by
  classical
  let G : (Fin d → ℕ) → ℝ :=
    fun beta => gevreyNormB P t (mixedCoeffUncurry (b beta))
  let shift : (Fin d → ℕ) → (Fin d → ℕ) :=
    fun alpha => alpha + Pi.single j 1
  have hinj : ∀ alpha₁ ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      ∀ alpha₂ ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
        shift alpha₁ = shift alpha₂ → alpha₁ = alpha₂ := by
    intro alpha₁ _ alpha₂ _ h
    exact add_right_cancel h
  have hfloor : 1 ≤ Nat.floor P.m := by omega
  have himage : (multiIndexLeDeg d (Nat.floor P.m - 1)).image shift ⊆
      multiIndexLeDeg d (Nat.floor P.m) := by
    intro beta hbeta
    rw [Finset.mem_image] at hbeta
    obtain ⟨alpha, halpha, rfl⟩ := hbeta
    rw [mem_multiIndexLeDeg]
    have halpha' := mem_multiIndexLeDeg.mp halpha
    have hsum : (∑ i, shift alpha i) = (∑ i, alpha i) + 1 := by
      simp [shift, Finset.sum_add_distrib]
    rw [hsum]
    omega
  have hrewrite : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1), G (shift alpha)
      = ∑ beta ∈ (multiIndexLeDeg d (Nat.floor P.m - 1)).image shift, G beta := by
    rw [Finset.sum_image hinj]
  calc
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
          gevreyNormB P t (mixedCoeffUncurry (b (alpha + Pi.single j 1)))
        = ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1), G (shift alpha) := by rfl
    _ = ∑ beta ∈ (multiIndexLeDeg d (Nat.floor P.m - 1)).image shift, G beta := hrewrite
    _ ≤ ∑ beta ∈ multiIndexLeDeg d (Nat.floor P.m), G beta :=
      Finset.sum_le_sum_of_subset_of_nonneg himage
        (fun beta _ _ => gevreyNormB_nonneg P t (mixedCoeffUncurry (b beta)))
    _ ≤ M := hM

theorem sum_low_shifted_sobolevNormQ_le (P : LDParameters d)
    {q0 : ℝ} (hq0 : q0Admissible P q0) (hq : d < 2 * Nat.floor P.m) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) {M : ℝ}
    (hfin : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b beta)) ≠ ⊤)
    (hM : ∑ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b beta)) ≤ M) (j : Fin d) :
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
        sobolevNormQ q0 (mixedCoeffUncurry (b (alpha + Pi.single j 1))) ≤ M := by
  have hfloor : 1 ≤ Nat.floor P.m := by omega
  calc
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
          sobolevNormQ q0 (mixedCoeffUncurry (b (alpha + Pi.single j 1)))
        ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
            gevreyNormB P t (mixedCoeffUncurry (b (alpha + Pi.single j 1))) := by
          refine Finset.sum_le_sum fun alpha halpha => ?_
          have hshift : alpha + Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) := by
            rw [mem_multiIndexLeDeg]
            have halpha' := mem_multiIndexLeDeg.mp halpha
            have hsum : (∑ i, (alpha + (Pi.single j 1 : Fin d → ℕ)) i) =
                (∑ i, alpha i) + 1 := by
              simp [Finset.sum_add_distrib]
            calc
              ∑ i, (alpha + (Pi.single j 1 : Fin d → ℕ)) i
                  = (∑ i, alpha i) + 1 := hsum
              _ ≤ (Nat.floor P.m - 1) + 1 := Nat.add_le_add_right halpha' 1
              _ = Nat.floor P.m := Nat.sub_add_cancel hfloor
          exact sobolevNormQ_le_gevreyNormB P t hq0.2.le
            (hfin (alpha + Pi.single j 1) hshift)
    _ ≤ M := sum_low_shifted_gevreyNormB_le P hq t b hM j

/-- **`lem:P15-reg-error`, `J^flat_epsilon -> I`.**

The estimate is on the one-moment-lower index range.  The hypothesis `hq` is inherited from the
downstream regularity class and is needed to make `floor(m) - 1` a genuine one-order drop.  The
general admissible-order modulus is `epsilon + epsilon ^ nu`, rather than the blueprint's invalid
uniformly linear rate: `q0Admissible` gives `nu > 0` but does not give `nu >= 1`.
-/
theorem Jeps_sub_id_xlowLo_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) (hq : d < 2 * Nat.floor P.m)
    {eps t M : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) (ht : 0 ≤ t)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b 0 k))
    (hmem : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      ∀ (j : Fin d) (k : LatticeVec d), MemLp
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          sobolevWeight q0 k eta * ‖b (alpha + Pi.single j 1) k eta‖) 2 volume)
    (hint : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
          (thetaepsHeat eps (eta - xi) : ℂ) * b alpha k xi) volume)
    (hfin : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b beta)) ≠ ⊤)
    (hM : ∑ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b beta)) ≤ M) :
    xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - b alpha k eta))
      ≤ jRate d P q0 * jModulus P q0 eps * M := by
  classical
  let H : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta =>
    (∫ xi : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat eps (eta - xi) : ℂ) * b alpha k xi) - b alpha k eta
  let C : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta =>
    (Pieps eps k : ℂ) * H alpha k eta
  let D : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta =>
    (Pieps eps k : ℂ) * b alpha k eta - b alpha k eta
  have hfloor : 1 ≤ Nat.floor P.m := by omega
  have hshift : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1), ∀ j : Fin d,
      alpha + Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    intro alpha halpha j
    rw [mem_multiIndexLeDeg]
    have halpha' := mem_multiIndexLeDeg.mp halpha
    have hsum : (∑ i, (alpha + (Pi.single j 1 : Fin d → ℕ)) i) =
        (∑ i, alpha i) + 1 := by simp [Finset.sum_add_distrib]
    rw [hsum]
    omega
  have hbmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d) :=
    fun alpha => aestronglyMeasurable_mixedCoeffUncurry_momentFamily b hvel hreg alpha
  have hbfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (b alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sobolev_ne_top_of_gevrey P t hq0.2.le (b alpha)
      (hfin alpha halpha)
  have hHmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (H alpha)) (coeffMeasure d d) := by
    intro alpha halpha
    apply aestronglyMeasurable_heatDiff heps (b alpha)
    · exact fun k => (continuous_momentFamily b hvel hreg alpha k).aestronglyMeasurable
    · exact mixedCoeffL2_of_gevrey_ne_top P t (b alpha)
        (hfin alpha (by
          rw [mem_multiIndexLeDeg] at halpha ⊢
          exact halpha.trans (Nat.sub_le _ _)))
    · exact fun k => continuous_momentFamily b hvel hreg alpha k
  have hHfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (H alpha)) ≠ ⊤ := by
    intro alpha halpha
    simpa only [H] using weightedCoeffSq_conv_sub_self_ne_top P hq0 heps heps1 b hvel hreg
      alpha (hmem alpha halpha)
      (fun j => hbfin (alpha + Pi.single j 1) (hshift alpha halpha j))
      (hint alpha halpha)
  have hCmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (C alpha)) (coeffMeasure d d) := by
    intro alpha halpha
    exact aestronglyMeasurable_Pieps_mul eps (H alpha) (hHmeas alpha halpha)
  have hCfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (C alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_Pieps_mul_ne_top q0 eps (H alpha) (hHfin alpha halpha)
  have hDmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (D alpha)) (coeffMeasure d d) := by
    intro alpha _
    exact (aestronglyMeasurable_Pieps_mul eps (b alpha) (hbmeas alpha)).sub (hbmeas alpha)
  have hDfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (D alpha)) ≠ ⊤ := by
    intro alpha halpha
    have halphaFull : alpha ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg] at halpha ⊢
      exact halpha.trans (Nat.sub_le _ _)
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (aestronglyMeasurable_Pieps_mul eps (b alpha) (hbmeas alpha)) (hbmeas alpha)
      (weightedCoeffSq_Pieps_mul_ne_top q0 eps (b alpha) (hbfin alpha halphaFull))
      (hbfin alpha halphaFull)
  have hsplit : (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - b alpha k eta)) =
      (fun alpha => mixedCoeffUncurry (C alpha)) +
        (fun alpha => mixedCoeffUncurry (D alpha)) := by
    funext alpha p
    rcases p with ⟨k, eta⟩
    simp only [Pi.add_apply, mixedCoeffUncurry_apply, H, C, D, Jeps_apply]
    ring
  have htriangle : xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - b alpha k eta))
      ≤ xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (C alpha))
        + xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (D alpha)) := by
    rw [hsplit]
    exact xlowNormLo_add_le P q0 hCmeas hDmeas hCfin hDfin
  let A : ℝ := 2 ^ (q0 / 2) * FunctionSpaces.heatMomentConst d q0
  have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (FunctionSpaces.heatMomentConst_pos d q0).le
  have hCheat : xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (C alpha))
      ≤ (d : ℝ) * A * eps * M := by
    rw [xlowNormLo]
    calc
      ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
          sobolevNormQ q0 (mixedCoeffUncurry (C alpha))
          ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
              A * eps * ∑ j : Fin d,
                sobolevNormQ q0 (mixedCoeffUncurry (b (alpha + Pi.single j 1))) := by
            refine Finset.sum_le_sum fun alpha halpha => ?_
            calc
              sobolevNormQ q0 (mixedCoeffUncurry (C alpha))
                  ≤ sobolevNormQ q0 (mixedCoeffUncurry (H alpha)) :=
                    sobolevNormQ_Pieps_mul_le q0 eps (H alpha) (hHfin alpha halpha)
              _ ≤ A * eps * ∑ j : Fin d,
                    sobolevNormQ q0 (mixedCoeffUncurry (b (alpha + Pi.single j 1))) := by
                  simpa only [A, H, mul_assoc] using
                    sobolevNormQ_conv_sub_self_le P hq0 heps heps1 b hvel hreg alpha
                      (hmem alpha halpha)
                      (fun j => hbfin (alpha + Pi.single j 1) (hshift alpha halpha j))
                      (hint alpha halpha)
      _ = A * eps * ∑ j : Fin d,
            ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
              sobolevNormQ q0 (mixedCoeffUncurry (b (alpha + Pi.single j 1))) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ A * eps * ∑ _j : Fin d, M := by
          gcongr with j
          exact sum_low_shifted_sobolevNormQ_le P hq0 hq t b hfin hM j
      _ = (d : ℝ) * A * eps * M := by simp [mul_assoc, mul_comm, mul_left_comm]
  have hDcut : xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (D alpha))
      ≤ eps ^ nuOf P q0 * M := by
    exact le_trans (xlowNormLo_le_xlowNorm P q0 (fun alpha => mixedCoeffUncurry (D alpha)))
      (by simpa only [D] using Pieps_sub_one_xlow_le P hq0 heps ht b hfin hM)
  have hM0 : 0 ≤ M := le_trans
    (Finset.sum_nonneg fun alpha _ => gevreyNormB_nonneg P t (mixedCoeffUncurry (b alpha))) hM
  have hj1 : 1 ≤ jRate d P q0 := by
    rw [jRate]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg d) hA0)
  have hjheat : (d : ℝ) * A ≤ jRate d P q0 := by
    rw [jRate]
    linarith
  calc
    xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
        Jeps eps (b alpha) k eta - b alpha k eta))
        ≤ xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (C alpha))
          + xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (D alpha)) := htriangle
    _ ≤ (d : ℝ) * A * eps * M + eps ^ nuOf P q0 * M := add_le_add hCheat hDcut
    _ ≤ jRate d P q0 * eps * M + jRate d P q0 * eps ^ nuOf P q0 * M := by
      have hjpow : eps ^ nuOf P q0 ≤ jRate d P q0 * eps ^ nuOf P q0 := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hj1 (Real.rpow_nonneg heps.le (nuOf P q0)))
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hjheat heps.le) hM0)
        (mul_le_mul_of_nonneg_right hjpow hM0)
    _ = jRate d P q0 * jModulus P q0 eps * M := by rw [jModulus]; ring

/-- **`lem:P15-reg-error`, `eq:P15-Seps-error`, the `J^flat` half.**

This deliberately goes through the identity at the two scales; it does not form a difference of
heat kernels.  Relative to the source display, the index range is one moment lower and the rate is
the valid general-order modulus `epsilon + epsilon ^ nu`.  The additional `hq` is already carried
by the downstream regularity class and ensures that the one-moment-lower range is meaningful.
-/
theorem Jeps_sub_xlowLo_le (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) (hq : d < 2 * Nat.floor P.m)
    {eps eps' eps1 t M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps')
    (h1 : eps ≤ eps1) (h1' : eps' ≤ eps1) (heps1 : eps1 ≤ 1) (ht : 0 ≤ t)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily b)
    (hreg : ∀ k : LatticeVec d,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b 0 k))
    (hmem : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      ∀ (j : Fin d) (k : LatticeVec d), MemLp
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          sobolevWeight q0 k eta * ‖b (alpha + Pi.single j 1) k eta‖) 2 volume)
    (hint : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
          (thetaepsHeat eps (eta - xi) : ℂ) * b alpha k xi) volume)
    (hint' : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
          (thetaepsHeat eps' (eta - xi) : ℂ) * b alpha k xi) volume)
    (hfin : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b beta)) ≠ ⊤)
    (hM : ∑ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b beta)) ≤ M) :
    xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - Jeps eps' (b alpha) k eta))
      ≤ 2 * jRate d P q0 * jModulus P q0 (max eps eps') * M := by
  let E : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta =>
    Jeps eps (b alpha) k eta - b alpha k eta
  let E' : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta =>
    Jeps eps' (b alpha) k eta - b alpha k eta
  have hepsOne : eps ≤ 1 := h1.trans heps1
  have hepsOne' : eps' ≤ 1 := h1'.trans heps1
  have hbmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d) :=
    fun alpha => aestronglyMeasurable_mixedCoeffUncurry_momentFamily b hvel hreg alpha
  have hbfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (b alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sobolev_ne_top_of_gevrey P t hq0.2.le (b alpha)
      (hfin alpha halpha)
  have halphaFull : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    intro alpha halpha
    rw [mem_multiIndexLeDeg] at halpha ⊢
    exact halpha.trans (Nat.sub_le _ _)
  have hJmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (Jeps eps (b alpha)))
        (coeffMeasure d d) := by
    intro alpha halpha
    exact aestronglyMeasurable_mixedCoeffUncurry_Jeps heps (b alpha)
      (fun k => (continuous_momentFamily b hvel hreg alpha k).aestronglyMeasurable)
      (mixedCoeffL2_of_gevrey_ne_top P t (b alpha) (hfin alpha (halphaFull alpha halpha)))
  have hJmeas' : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (Jeps eps' (b alpha)))
        (coeffMeasure d d) := by
    intro alpha halpha
    exact aestronglyMeasurable_mixedCoeffUncurry_Jeps heps' (b alpha)
      (fun k => (continuous_momentFamily b hvel hreg alpha k).aestronglyMeasurable)
      (mixedCoeffL2_of_gevrey_ne_top P t (b alpha) (hfin alpha (halphaFull alpha halpha)))
  have hJfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (Jeps eps (b alpha))) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_Jeps_ne_top hq0.pos.le heps hepsOne (b alpha)
      (fun k => (continuous_momentFamily b hvel hreg alpha k).aestronglyMeasurable)
      (hbfin alpha (halphaFull alpha halpha))
  have hJfin' : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (Jeps eps' (b alpha))) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_Jeps_ne_top hq0.pos.le heps' hepsOne' (b alpha)
      (fun k => (continuous_momentFamily b hvel hreg alpha k).aestronglyMeasurable)
      (hbfin alpha (halphaFull alpha halpha))
  have hEmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (E alpha)) (coeffMeasure d d) := by
    intro alpha halpha
    exact (hJmeas alpha halpha).sub (hbmeas alpha)
  have hEmeas' : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      AEStronglyMeasurable (mixedCoeffUncurry (E' alpha)) (coeffMeasure d d) := by
    intro alpha halpha
    exact (hJmeas' alpha halpha).sub (hbmeas alpha)
  have hEfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (E alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (hJmeas alpha halpha) (hbmeas alpha) (hJfin alpha halpha)
      (hbfin alpha (halphaFull alpha halpha))
  have hEfin' : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (E' alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (hJmeas' alpha halpha) (hbmeas alpha) (hJfin' alpha halpha)
      (hbfin alpha (halphaFull alpha halpha))
  have hsplit : (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - Jeps eps' (b alpha) k eta)) =
      (fun alpha => mixedCoeffUncurry (E alpha)) -
        (fun alpha => mixedCoeffUncurry (E' alpha)) := by
    funext alpha p
    rcases p with ⟨k, eta⟩
    simp only [Pi.sub_apply, mixedCoeffUncurry_apply, E, E']
    ring
  have htriangle : xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
      Jeps eps (b alpha) k eta - Jeps eps' (b alpha) k eta))
      ≤ xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (E alpha))
        + xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (E' alpha)) := by
    rw [hsplit]
    exact xlowNormLo_sub_le P q0 hEmeas hEmeas' hEfin hEfin'
  have htoId := Jeps_sub_id_xlowLo_le P hq0 hq heps hepsOne ht b hvel hreg
    hmem hint hfin hM
  have htoId' := Jeps_sub_id_xlowLo_le P hq0 hq heps' hepsOne' ht b hvel hreg
    hmem hint' hfin hM
  have hM0 : 0 ≤ M := le_trans
    (Finset.sum_nonneg fun alpha _ => gevreyNormB_nonneg P t (mixedCoeffUncurry (b alpha))) hM
  have hj0 : 0 ≤ jRate d P q0 := (jRate_pos d P q0).le
  have hmpos : 0 < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have hmod0 : 0 ≤ jModulus P q0 (max eps eps') :=
    (jModulus_pos hq0 hmpos).le
  have hmod : jModulus P q0 eps ≤ jModulus P q0 (max eps eps') :=
    jModulus_mono hq0 heps (le_max_left _ _)
  have hmod' : jModulus P q0 eps' ≤ jModulus P q0 (max eps eps') :=
    jModulus_mono hq0 heps' (le_max_right _ _)
  calc
    xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (fun k eta =>
        Jeps eps (b alpha) k eta - Jeps eps' (b alpha) k eta))
        ≤ xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (E alpha))
          + xlowNormLo P q0 (fun alpha => mixedCoeffUncurry (E' alpha)) := htriangle
    _ ≤ jRate d P q0 * jModulus P q0 eps * M
          + jRate d P q0 * jModulus P q0 eps' * M := add_le_add htoId htoId'
    _ ≤ jRate d P q0 * jModulus P q0 (max eps eps') * M
          + jRate d P q0 * jModulus P q0 (max eps eps') * M := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod hj0) hM0)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod' hj0) hM0)
    _ = 2 * jRate d P q0 * jModulus P q0 (max eps eps') * M := by ring

end

end Limit

end LandauDamping
