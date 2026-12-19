import LandauDamping.Book.Independent.SourceRegularity
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Derivative bounds for mixed-frequency reconstruction

Mathlib's vector Fourier integral already performs the all-order dominated differentiation.  This
module records the uniform derivative bound in the form needed after the discrete-continuous
coefficient measure is transported to a finite-dimensional real frequency space.
-/

namespace LandauDamping.IndepMV

open CylinderFourier Geometry MeasureTheory PeriodicBox
open scoped ContDiff FourierTransform

noncomputable section

/-- Every derivative of a Fourier integral is bounded by the matching polynomial frequency
moment.  The measure is arbitrary; only the moment integrability hypotheses are used. -/
theorem norm_iteratedFDeriv_fourierIntegral_le_moment
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [SecondCountableTopology W]
    {mu : Measure V} {f : V → ℂ} (L : V →L[ℝ] W →L[ℝ] ℝ)
    (hf : ∀ n : ℕ, Integrable (fun v => ‖v‖ ^ n * ‖f v‖) mu)
    (hfm : AEStronglyMeasurable f mu) (n : ℕ) (w : W) :
    ‖iteratedFDeriv ℝ n
        (VectorFourier.fourierIntegral 𝐞 mu L.toLinearMap₁₂ f) w‖ ≤
      (2 * Real.pi * ‖L‖) ^ n * ∫ v, ‖v‖ ^ n * ‖f v‖ ∂mu := by
  rw [VectorFourier.iteratedFDeriv_fourierIntegral
    (N := (⊤ : ℕ∞)) L (fun k _ => hf k) hfm (by simp)]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 mu
    L.toLinearMap₁₂ (fun v => VectorFourier.fourierPowSMulRight L f v n) w).trans ?_
  have hdom : ∀ v,
      ‖VectorFourier.fourierPowSMulRight L f v n‖ ≤
        (2 * Real.pi * ‖L‖) ^ n * (‖v‖ ^ n * ‖f v‖) := by
    intro v
    simpa only [mul_assoc] using VectorFourier.norm_fourierPowSMulRight_le L f v n
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun v => norm_nonneg _)
    ((hf n).const_mul _) (Filter.Eventually.of_forall hdom)

variable {d : ℕ}

/-- Embed the discrete-continuous coefficient frequency into a real finite-dimensional frequency
space. The push-forward of `count × volume` along this map is the measure used by the vector
Fourier integral. -/
def mixedFreqEmbed (p : CoeffIndex d d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (latticeToEuclidean p.1, p.2)

private theorem injective_latticeToEuclidean :
    Function.Injective (latticeToEuclidean : LatticeVec d → EuclideanSpace ℝ (Fin d)) := by
  intro k l h
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
  simp only [latticeToEuclidean_apply] at hi
  exact_mod_cast hi

theorem measurableEmbedding_mixedFreqEmbed :
    MeasurableEmbedding (mixedFreqEmbed : CoeffIndex d d →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := by
  have hk : MeasurableEmbedding
      (latticeToEuclidean : LatticeVec d → EuclideanSpace ℝ (Fin d)) := by
    refine MeasurableEmbedding.mk injective_latticeToEuclidean (measurable_of_countable _) ?_
    intro s _
    exact (Set.to_countable s).image latticeToEuclidean |>.measurableSet
  have heq : (mixedFreqEmbed : CoeffIndex d d → _) = Prod.map latticeToEuclidean id := by
    funext p
    rfl
  rw [heq]
  exact hk.prodMap MeasurableEmbedding.id

/-- Extend a mixed coefficient off the embedded lattice. Values away from the image do not affect
the pushed-forward coefficient measure. -/
def mixedCoeffExtend
    (b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  Function.extend mixedFreqEmbed (Function.uncurry b) 0 z

@[simp] theorem mixedCoeffExtend_embed
    (b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (p : CoeffIndex d d) :
    mixedCoeffExtend b (mixedFreqEmbed p) = b p.1 p.2 := by
  unfold mixedCoeffExtend
  rw [Function.Injective.extend_apply
    (measurableEmbedding_mixedFreqEmbed (d := d)).injective]
  rfl

/-- The discrete-continuous frequency measure realized on a real vector space. -/
def mixedFreqMeasure : Measure
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Measure.map mixedFreqEmbed (coeffMeasure d d)

theorem aestronglyMeasurable_mixedCoeffExtend
    {b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : AEStronglyMeasurable (Function.uncurry b) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffExtend b) (mixedFreqMeasure (d := d)) := by
  rw [mixedFreqMeasure,
    (measurableEmbedding_mixedFreqEmbed (d := d)).aestronglyMeasurable_map_iff]
  convert hb using 1
  funext p
  change mixedCoeffExtend b (mixedFreqEmbed p) = b p.1 p.2
  rw [mixedCoeffExtend_embed]

theorem norm_mixedFreqEmbed_le (p : CoeffIndex d d) :
    ‖mixedFreqEmbed p‖ ≤ mixedBracket p.1 p.2 := by
  rw [Prod.norm_def, mixedFreqEmbed]
  exact max_le (latticeNorm_le_mixedBracket _ _) (norm_le_mixedBracket _ _)

theorem integrable_mixedCoeffExtend_moment
    {b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ} (n : ℕ)
    (hbm : AEStronglyMeasurable (Function.uncurry b) (coeffMeasure d d))
    (hb : Integrable (fun p : CoeffIndex d d =>
      mixedBracket p.1 p.2 ^ (n : ℝ) * ‖b p.1 p.2‖) (coeffMeasure d d)) :
    Integrable (fun z => ‖z‖ ^ n * ‖mixedCoeffExtend b z‖)
      (mixedFreqMeasure (d := d)) := by
  rw [mixedFreqMeasure,
    (measurableEmbedding_mixedFreqEmbed (d := d)).integrable_map_iff]
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · convert ((measurableEmbedding_mixedFreqEmbed (d := d)).measurable.norm.pow_const n)
      |>.aestronglyMeasurable.mul hbm.norm using 1
    funext p
    change ‖mixedFreqEmbed p‖ ^ n * ‖mixedCoeffExtend b (mixedFreqEmbed p)‖ =
      ‖mixedFreqEmbed p‖ ^ n * ‖b p.1 p.2‖
    rw [mixedCoeffExtend_embed]
  · simp only [Function.comp_apply, mixedCoeffExtend_embed, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (norm_mixedFreqEmbed_le p) (Nat.cast_nonneg n))
      (norm_nonneg _)

/-- Integration against the realized frequency measure is integration over the original mixed
coefficient index. -/
theorem integral_mixedFreqMeasure
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫ z, g z ∂mixedFreqMeasure (d := d) =
      ∫ p, g (mixedFreqEmbed p) ∂(coeffMeasure d d) := by
  exact (measurableEmbedding_mixedFreqEmbed (d := d)).integral_map g

/-- The bilinear form whose Mathlib Fourier character is `exp (i (k·x + eta·v))`. -/
noncomputable def sourceSynthesisPairing :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := by
  let B : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ :=
    { toFun := fun z =>
        { toFun := fun w => inner ℝ z.1 w.1 + inner ℝ z.2 w.2
          map_add' := by intro x y; simp [inner_add_right]; ring
          map_smul' := by intro c x; simp [inner_smul_right]; ring }
      map_add' := by intro x y; ext z <;> simp [inner_add_left]
      map_smul' := by intro c x; ext z <;> simp [inner_smul_left] }
  have hB : ∀ x y, ‖B x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
    intro x y
    have h1 : ‖inner ℝ x.1 y.1‖ ≤ ‖x.1‖ * ‖y.1‖ := by
      simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm x.1 y.1
    have h2 : ‖inner ℝ x.2 y.2‖ ≤ ‖x.2‖ * ‖y.2‖ := by
      simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm x.2 y.2
    calc
      ‖B x y‖ ≤ ‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖ := by
        dsimp [B]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 2 * ‖x‖ * ‖y‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        nlinarith [le_max_left ‖x.1‖ ‖x.2‖, le_max_right ‖x.1‖ ‖x.2‖,
          le_max_left ‖y.1‖ ‖y.2‖, le_max_right ‖y.1‖ ‖y.2‖,
          norm_nonneg x.1, norm_nonneg x.2, norm_nonneg y.1, norm_nonneg y.2]
  exact (-(2 * Real.pi)⁻¹) • B.mkContinuous₂ 2 hB

/-- The Fourier character of the transported bilinear form is the product of the source's
position and velocity characters. -/
theorem fourierChar_sourceSynthesisPairing (k : LatticeVec d)
    (eta x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    𝐞 (-sourceSynthesisPairing (mixedFreqEmbed (k, eta)) (x, v)) =
      velChar eta v * posChar k (fun i => x i) := by
  simp only [sourceSynthesisPairing, mixedFreqEmbed, ContinuousLinearMap.smul_apply,
    LinearMap.mkContinuous₂_apply, smul_eq_mul, neg_mul, neg_neg]
  rw [Real.fourierChar_apply, velChar, posChar]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  change ((inner ℝ (latticeToEuclidean k) x + inner ℝ eta v : ℝ) : ℂ) = _
  simp only [PiLp.inner_apply, latticeToEuclidean_apply, Complex.ofReal_add,
    Complex.ofReal_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ((x i * (k i : ℝ) : ℝ) : ℂ) = _
  push_cast
  ring

/-- The transported Fourier integral of a mixed coefficient. -/
noncomputable def mixedFourierIntegral
    (b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  VectorFourier.fourierIntegral 𝐞 (mixedFreqMeasure (d := d))
    (sourceSynthesisPairing (d := d)).toLinearMap₁₂ (mixedCoeffExtend b) z

private theorem integrable_coeff_mul_chars
    {b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hbm : AEStronglyMeasurable (Function.uncurry b) (coeffMeasure d d))
    (hb : Integrable (fun p : CoeffIndex d d => ‖b p.1 p.2‖) (coeffMeasure d d))
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : CoeffIndex d d =>
      (velChar p.2 v * posChar p.1 (fun i => x i)) * b p.1 p.2)
      (coeffMeasure d d) := by
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have hchar : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        velChar p.2 v * posChar p.1 (fun i => x i)) (coeffMeasure d d) := by
      have hswap : Measurable (fun p : CoeffIndex d d => (p.2, p.1)) :=
        measurable_snd.prodMk measurable_fst
      refine ((measurable_uncurry_of_continuous_of_measurable
        (u := fun eta k => velChar eta v * posChar k (fun i => x i)) ?_ ?_).comp hswap)
        |>.aestronglyMeasurable
      · intro k
        simp only [velChar]
        fun_prop
      · intro eta
        exact measurable_of_countable _
    exact hchar.mul hbm
  · simp

/-- Fubini identifies the vector Fourier integral with the source's lattice-sum synthesis. -/
theorem mixedFourierIntegral_eq_tsum
    {b : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hbm : AEStronglyMeasurable (Function.uncurry b) (coeffMeasure d d))
    (hb : Integrable (fun p : CoeffIndex d d => ‖b p.1 p.2‖) (coeffMeasure d d))
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    mixedFourierIntegral b (x, v) =
      ∑' k : LatticeVec d,
        (∫ eta : EuclideanSpace ℝ (Fin d), b k eta * velChar eta v) *
          posChar k (fun i => x i) := by
  rw [mixedFourierIntegral, VectorFourier.fourierIntegral, integral_mixedFreqMeasure]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun p => by
    change 𝐞 (-sourceSynthesisPairing (mixedFreqEmbed (p.1, p.2)) (x, v)) *
      mixedCoeffExtend b (mixedFreqEmbed p) = _
    rw [mixedCoeffExtend_embed, fourierChar_sourceSynthesisPairing])]
  rw [integral_coeffMeasure_eq_tsum_integral _
    (integrable_coeff_mul_chars hbm hb x v)]
  congr 1
  funext k
  calc
    (∫ eta, (velChar eta v * posChar k (fun i => x i)) * b k eta) =
        ∫ eta, (b k eta * velChar eta v) * posChar k (fun i => x i) := by
      apply integral_congr_ae
      filter_upwards [] with eta
      ring
    _ = (∫ eta, b k eta * velChar eta v) * posChar k (fun i => x i) :=
      integral_mul_const (posChar k (fun i => x i)) (fun eta => b k eta * velChar eta v)

/-- A positive-radius source datum is smooth with a uniform bound for every total derivative in
the Euclidean physical chart.  The constant uses only the matching frequency moment of the
zeroth retained coefficient. -/
theorem SourceDatum.contDiff_bounded {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s) :
    ContDiff ℝ ∞ (Function.uncurry u) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ r
            (fun z => u (fun i => z.1 i) z.2) z‖ ≤ C := by
  refine ⟨D.smooth, fun r => ?_⟩
  let c : ℂ := ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)
  let moment : ℝ := ∫ p : CoeffIndex d d,
    mixedBracket p.1 p.2 ^ (r : ℝ) * ‖a 0 p.1 p.2‖ ∂(coeffMeasure d d)
  let C : ℝ := ‖c‖ * (2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ r * moment
  refine ⟨C, ?_, fun z => ?_⟩
  · dsimp [C, moment]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _))
      (integral_nonneg fun p => mul_nonneg
        (Real.rpow_nonneg (mixedBracket_nonneg p.1 p.2) _) (norm_nonneg _))
  have hzero : (0 : Fin d → ℕ) ∈ multiIdx d m := by
    rw [mem_multiIdx]
    simp
  have hpoly := fun n => D.integrable_poly_mul_coeff hlam hs n
  have hmom : ∀ n : ℕ, Integrable (fun z => ‖z‖ ^ n * ‖mixedCoeffExtend (a 0) z‖)
      (mixedFreqMeasure (d := d)) := fun n =>
    integrable_mixedCoeffExtend_moment n (D.finite 0 hzero).1 (hpoly n)
  have hfourier : ContDiff ℝ ∞ (mixedFourierIntegral (a 0)) :=
    VectorFourier.contDiff_fourierIntegral (L := sourceSynthesisPairing (d := d))
      (fun n _ => hmom n)
  have hrecon : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      u (fun i => z.1 i) z.2) = fun z => c * mixedFourierIntegral (a 0) z := by
    funext w
    have hsynth := D.synthesis 0 hzero (fun i => w.1 i) w.2
    simp only [velMonomial, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      Nat.cast_one, Complex.ofReal_one, one_mul] at hsynth
    rw [hsynth, mixedFourierIntegral_eq_tsum (D.finite 0 hzero).1
      (hpoly 0 |>.congr (Filter.Eventually.of_forall fun p => by
        simp))]
    dsimp [c]
    rw [← tsum_mul_left]
    congr 1
    funext k
    ring
  rw [hrecon]
  change ‖iteratedFDeriv ℝ r (fun z => c • mixedFourierIntegral (a 0) z) z‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply'
    ((hfourier.of_le (by exact_mod_cast le_top)).contDiffAt), norm_smul]
  dsimp [C, moment]
  have hder := norm_iteratedFDeriv_fourierIntegral_le_moment
    (sourceSynthesisPairing (d := d)) hmom
    (aestronglyMeasurable_mixedCoeffExtend (D.finite 0 hzero).1) r z
  have hint : (∫ v, ‖v‖ ^ r * ‖mixedCoeffExtend (a 0) v‖
      ∂mixedFreqMeasure (d := d)) ≤
      ∫ p : CoeffIndex d d,
        mixedBracket p.1 p.2 ^ (r : ℝ) * ‖a 0 p.1 p.2‖ ∂coeffMeasure d d := by
    rw [mixedFreqMeasure, (measurableEmbedding_mixedFreqEmbed (d := d)).integral_map]
    have hnonneg : ∀ᶠ p : CoeffIndex d d in ae (coeffMeasure d d),
        0 ≤ ‖mixedFreqEmbed p‖ ^ r * ‖mixedCoeffExtend (a 0) (mixedFreqEmbed p)‖ :=
      Filter.Eventually.of_forall fun p =>
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    refine integral_mono_of_nonneg hnonneg (hpoly r)
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [mixedCoeffExtend_embed]
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (norm_mixedFreqEmbed_le p) (Nat.cast_nonneg r))
      (norm_nonneg _)
  have hmain := hder.trans (mul_le_mul_of_nonneg_left hint (pow_nonneg (by positivity) r))
  have hcmain := mul_le_mul_of_nonneg_left hmain (norm_nonneg c)
  unfold mixedFourierIntegral
  simpa only [mul_assoc] using hcmain

end

end LandauDamping.IndepMV
