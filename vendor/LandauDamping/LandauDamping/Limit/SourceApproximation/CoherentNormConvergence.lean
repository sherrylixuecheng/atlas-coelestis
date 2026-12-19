import LandauDamping.Limit.SourceApproximation.CoherentConvergence

namespace LandauDamping.Limit

open CylinderFourier FieldTrace MultiIndex PeriodicBox

variable {d : ℕ}

noncomputable def sepsMomentMajorant
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ gamma ∈ Finset.Iic alpha,
    ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ) *
      GaussianSymbol.SigmaConst d (∑ j, gamma j) * ‖b (alpha - gamma) k eta‖) +
    ‖b alpha k eta‖

theorem norm_sepsMoment_sub_le_majorant {eps : ℝ} (heps : 0 < eps)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖sepsMoment eps b alpha k eta - b alpha k eta‖ ≤
      sepsMomentMajorant b alpha k eta := by
  rw [sepsMoment_eq_finsetSum_term]
  unfold sepsMomentMajorant
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun gamma hgamma => ?_)
  rw [sepsMomentTerm, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Nonlinear.sepsDerivSymbol_apply]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one gamma heps k eta)
      (Nat.cast_nonneg _)) (norm_nonneg _)

theorem sepsMomentMajorant_nonneg
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sepsMomentMajorant b alpha k eta := by
  unfold sepsMomentMajorant
  exact add_nonneg (Finset.sum_nonneg fun gamma _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _))
      (norm_nonneg _)) (norm_nonneg _)

end LandauDamping.Limit

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LandauDamping.Limit
open CylinderFourier FieldTrace MultiIndex PeriodicBox
variable {d : ℕ}

theorem memLp_weight_mul_norm_of_weightedCoeffSq
    {W : MixedWeight d d} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k eta, 0 ≤ W k eta)
    {a : CoeffIndex d d → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hfin : weightedCoeffSq W a ≠ ⊤) :
    MemLp (fun p : CoeffIndex d d => W p.1 p.2 * ‖a p‖) 2 (coeffMeasure d d) := by
  have hm : MemLp (fun p : CoeffIndex d d => (W p.1 p.2 : ℂ) * a p)
      2 (coeffMeasure d d) := by
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
      (lt_top_iff_ne_top.mpr ?_)
    rw [weightedCoeffSq_eq_eLpNorm_sq hW hWnn ha, ENNReal.pow_ne_top_iff] at hfin
    exact hfin.resolve_right (by norm_num)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hWnn _ _)] using hm.norm

theorem memLp_weight_sepsMomentMajorant
    {W : MixedWeight d d} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k eta, 0 ≤ W k eta)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ)
    (hmeas : ∀ beta ≤ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (b beta)) (coeffMeasure d d))
    (hfin : ∀ beta ≤ alpha, weightedCoeffSq W (mixedCoeffUncurry (b beta)) ≠ ⊤) :
    MemLp (fun p : CoeffIndex d d => W p.1 p.2 * sepsMomentMajorant b alpha p.1 p.2)
      2 (coeffMeasure d d) := by
  classical
  have hm (beta : Fin d → ℕ) (hb : beta ≤ alpha) :=
    memLp_weight_mul_norm_of_weightedCoeffSq hW hWnn (hmeas beta hb) (hfin beta hb)
  have hsum := memLp_finsetSum (Finset.Iic alpha) (fun gamma _ =>
    (hm (alpha - gamma) (tsub_le_self)).const_mul
      (((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ) *
        GaussianSymbol.SigmaConst d (∑ j, gamma j)))
  have hh := hsum.add (hm alpha le_rfl)
  convert hh using 1
  funext p
  simp only [sepsMomentMajorant, mul_add, Finset.mul_sum, mixedCoeffUncurry]
  congr 1
  apply Finset.sum_congr rfl
  intro gamma _
  ring

end LandauDamping.Limit

namespace LandauDamping.Limit
open CylinderFourier FieldTrace MultiIndex PeriodicBox
variable {d : ℕ}

/-- Coherent smoothing converges at every retained moment without assuming a next moment. -/
theorem tendsto_weightedCoeffSq_sepsMoment_sub
    {W : MixedWeight d d} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k eta, 0 ≤ W k eta)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ)
    (hmeas : ∀ beta ≤ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (b beta)) (coeffMeasure d d))
    (hfin : ∀ beta ≤ alpha, weightedCoeffSq W (mixedCoeffUncurry (b beta)) ≠ ⊤) :
    Filter.Tendsto (fun eps => weightedCoeffSq W
      (mixedCoeffUncurry (fun k eta => sepsMoment eps b alpha k eta - b alpha k eta)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let F := fun eps (p : CoeffIndex d d) => ENNReal.ofReal
    ((W p.1 p.2 * ‖sepsMoment eps b alpha p.1 p.2 - b alpha p.1 p.2‖) ^ 2)
  let B := fun p : CoeffIndex d d => ENNReal.ofReal
    ((W p.1 p.2 * sepsMomentMajorant b alpha p.1 p.2) ^ 2)
  have hm := memLp_weight_sepsMomentMajorant hW hWnn b alpha hmeas hfin
  have hB : (∫⁻ p, B p ∂coeffMeasure d d) ≠ ⊤ := by
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hi' : Integrable
        (fun p : CoeffIndex d d => (W p.1 p.2 * sepsMomentMajorant b alpha p.1 p.2) ^ 2)
        (coeffMeasure d d) := by simpa only [Real.norm_eq_abs, sq_abs] using hi
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      fun p : CoeffIndex d d => sq_nonneg (W p.1 p.2 * sepsMomentMajorant b alpha p.1 p.2))).mp hi'.2 |>.ne
  have hmerr (eps : ℝ) : AEStronglyMeasurable
      (mixedCoeffUncurry (fun k eta => sepsMoment eps b alpha k eta - b alpha k eta))
      (coeffMeasure d d) := by
    have hsum := aestronglyMeasurable_coeffFinsetSum (Finset.Iic alpha)
      (fun gamma => sepsMomentTerm eps alpha gamma (b (alpha - gamma)))
      (fun gamma _ => aestronglyMeasurable_sepsMomentTerm eps alpha gamma
        (b (alpha - gamma)) (hmeas _ tsub_le_self))
    simp only [sepsMoment_eq_finsetSum_term]
    change AEStronglyMeasurable
      (mixedCoeffUncurry (fun k eta => ∑ i ∈ Finset.Iic alpha,
        sepsMomentTerm eps alpha i (b (alpha - i)) k eta) - mixedCoeffUncurry (b alpha))
      (coeffMeasure d d)
    exact hsum.sub (hmeas alpha le_rfl)
  have hF (eps : ℝ) : AEMeasurable (F eps) (coeffMeasure d d) :=
    (((measurable_weight_uncurry hW).aestronglyMeasurable.mul
      (hmerr eps).norm).pow 2).aemeasurable.ennreal_ofReal
  have hdom : ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ᵐ p ∂coeffMeasure d d, F eps p ≤ B p := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact Filter.Eventually.of_forall fun p => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg (hWnn _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (norm_sepsMoment_sub_le_majorant heps b alpha p.1 p.2) (hWnn _ _)) 2)
  have hlim : ∀ᵐ p ∂coeffMeasure d d,
      Filter.Tendsto (fun eps => F eps p) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ENNReal)) := by
    exact Filter.Eventually.of_forall fun p => by
      simpa only [F, sub_self, norm_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((((tendsto_sepsMoment_pointwise b alpha p.1 p.2).sub (tendsto_const_nhds (x := b alpha p.1 p.2))).norm.const_mul
          (W p.1 p.2)).pow 2)
  have ht : Filter.Tendsto (fun eps => ∫⁻ p, F eps p ∂coeffMeasure d d)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫⁻ _p : CoeffIndex d d, (0 : ENNReal) ∂coeffMeasure d d)) := by
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx.eventually hdom)
    rw [← tendsto_add_atTop_iff_nat N]
    apply tendsto_lintegral_of_dominated_convergence' B
      (fun n => hF (x (n + N))) (fun n => hN _ (Nat.le_add_left N n)) hB
    filter_upwards [hlim] with p hp
    exact hp.comp (hx.comp (tendsto_add_atTop_nat N))
  have heq (eps : ℝ) : weightedCoeffSq W
      (mixedCoeffUncurry (fun k eta => sepsMoment eps b alpha k eta - b alpha k eta)) =
      ∫⁻ p, F eps p ∂coeffMeasure d d := by
    rw [weightedCoeffSq_eq_lintegral hW (hmerr eps)]
    apply lintegral_congr
    intro p
    change _ = ENNReal.ofReal ((W p.1 p.2 *
      ‖sepsMoment eps b alpha p.1 p.2 - b alpha p.1 p.2‖) ^ 2)
    rw [ENNReal.ofReal_pow (mul_nonneg (hWnn _ _) (norm_nonneg _)),
      ENNReal.ofReal_mul (hWnn _ _), ofReal_norm_eq_enorm, mul_pow]
    rfl
  simpa only [heq, lintegral_zero] using ht

end LandauDamping.Limit



namespace LandauDamping.Limit
open CylinderFourier FieldTrace MultiIndex PeriodicBox
variable {d : ℕ}

/-- The finite retained-moment norm converges under coherent smoothing. -/
theorem tendsto_xlowNorm_sepsMoment_sub (P : LDParameters d) (q : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b alpha)) ≠ ⊤) :
    Filter.Tendsto (fun eps => xlowNorm P q (fun alpha => mixedCoeffUncurry
      (fun k eta => sepsMoment eps b alpha k eta - b alpha k eta)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hterm : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Filter.Tendsto (fun eps => Real.sqrt ((weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (fun k eta => sepsMoment eps b alpha k eta - b alpha k eta))).toReal))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro alpha halpha
    have hsub (beta : Fin d → ℕ) (hb : beta ≤ alpha) :
        beta ∈ multiIndexLeDeg d (Nat.floor P.m) :=
      mem_multiIndexLeDeg.mpr ((Finset.sum_le_sum (fun i _ => hb i)).trans
        (mem_multiIndexLeDeg.mp halpha))
    have ht := tendsto_weightedCoeffSq_sepsMoment_sub (measurable_sobolevWeight q)
      (fun k eta => (sobolevWeight_pos q k eta).le) b alpha
      (fun beta hb => hmeas beta (hsub beta hb)) (fun beta hb => hfin beta (hsub beta hb))
    have hr := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hr
  simpa only [xlowNorm, sobolevNormQ, Finset.sum_const_zero] using
    tendsto_finsetSum (multiIndexLeDeg d (Nat.floor P.m)) hterm

end LandauDamping.Limit
