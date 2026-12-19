import LandauDamping.Book.Independent.SourceDerivativeBounds
import LandauDamping.Limit.SourceApproximation.InitialIdentification

/-! # Literal source synthesis and the constructed reconstruction
The countable integral exchange needs only coefficient L1, supplied by positive source Gevrey
radius. No pointwise-continuous representative or additional source moment is used.
-/

namespace LandauDamping.IndepMV
open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis
open Limit
noncomputable section
variable {d : ℕ}

@[simp] theorem fourierMode_eq_normalization_posChar (k : LatticeVec d) (x : X d) :
    fourierMode k x = (fourierModeNormalization d : ℂ) * posChar k x := rfl

@[simp] theorem velocityMode_eq_velChar (eta v : EuclideanSpace ℝ (Fin d)) :
    velocityMode eta v = velChar eta v := rfl

/-- Integral reconstruction equals the source's lattice sum with exactly one spatial
normalization factor. -/
theorem profileReconstruction_eq_source_sum
    {b : MixedCoeffField d d} (hb : Integrable (mixedCoeffUncurry b) (coeffMeasure d d))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction b x v = (fourierModeNormalization d : ℂ) *
      ∑' k : LatticeVec d, (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ eta, b k eta * velChar eta v) * posChar k x := by
  let F := fun k eta => b k eta * posChar k x * velChar eta v
  have hm (k : LatticeVec d) : AEStronglyMeasurable (F k) volume := by
    have hbmeas := aestronglyMeasurable_slice_of_coeffMeasure hb.aestronglyMeasurable k
    have hc : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => velChar eta v) := by
      unfold velChar
      fun_prop
    exact (hbmeas.mul_const _).mul hc.aestronglyMeasurable
  have hF : (∑' k, ∫⁻ eta, ‖F k eta‖ₑ) ≠ ⊤ := by
    have hn : ∀ k eta, ‖F k eta‖ₑ = ‖b k eta‖ₑ := by
      intro k eta
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
      simp [F]
    simp_rw [hn]
    have he := lintegral_coeffMeasure_eq_tsum_lintegral hb.aestronglyMeasurable.enorm
    change (∫⁻ p, ‖mixedCoeffUncurry b p‖ₑ ∂coeffMeasure d d) =
      ∑' k, ∫⁻ eta, ‖b k eta‖ₑ at he
    rw [← he]
    exact hb.hasFiniteIntegral.ne
  rw [profileReconstruction_def, velocitySynthesis_def]
  have heq : (fun eta => latticeProfile b x eta * velocityMode eta v) =
      fun eta => (fourierModeNormalization d : ℂ) * ∑' k, F k eta := by
    funext eta
    simp only [latticeProfile_def, fourierMode_eq_normalization_posChar,
      velocityMode_eq_velChar, ← tsum_mul_right, ← tsum_mul_left]
    congr 1
    funext k
    dsimp [F]
    ring
  have hc : (∫ eta, (fourierModeNormalization d : ℂ) * ∑' k, F k eta) =
      (fourierModeNormalization d : ℂ) * ∫ eta, ∑' k, F k eta :=
    integral_const_mul (fourierModeNormalization d : ℂ) (fun eta => ∑' k, F k eta)
  rw [heq, hc, integral_tsum hm hF]
  simp only [velocitySynthesisNormalization]
  simp_rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [F]
  have hi : (∫ eta, b k eta * posChar k x * velChar eta v) =
      (∫ eta, b k eta * velChar eta v) * posChar k x := by
    calc
      _ = ∫ eta, (b k eta * velChar eta v) * posChar k x :=
        integral_congr_ae (Eventually.of_forall fun eta => by ring)
      _ = _ := integral_mul_const (posChar k x) (fun eta => b k eta * velChar eta v)
  rw [hi]
  ring

/-- The independent source's initial function is the normalization-correct reconstruction of
its zeroth retained coefficient. -/
theorem SourceDatum.source_eq_reconstruction
    {m : ℕ} {lam s : ℝ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    u x v = (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (a 0) x v := by
  have hz : (0 : Fin d → ℕ) ∈ multiIdx d m := by simp [mem_multiIdx]
  have hnorm : Integrable (fun p : CoeffIndex d d => ‖a 0 p.1 p.2‖)
      (coeffMeasure d d) := by
    simpa [coeffMeasure_eq_prod] using D.integrable_poly_mul_coeff hlam hs 0
  have hb : Integrable (mixedCoeffUncurry (a 0)) (coeffMeasure d d) :=
    (integrable_norm_iff (D.finite 0 hz).1).mp hnorm
  rw [profileReconstruction_eq_source_sum hb]
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (show 0 < fourierModeNormalization d by unfold fourierModeNormalization; positivity).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnu, one_mul]
  simpa [IsMixedSynthesis, velMonomial] using D.synthesis 0 hz x v

end
end LandauDamping.IndepMV


namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
  PeriodicSynthesis
open scoped ENNReal FourierTransform Topology

noncomputable section

variable {d : ℕ}

private theorem mixedCoeffExtend_sub (a b : MixedCoeffField d d) :
    IndepMV.mixedCoeffExtend (a - b) =
      IndepMV.mixedCoeffExtend a - IndepMV.mixedCoeffExtend b := by
  funext z
  by_cases hz : ∃ p : CoeffIndex d d, IndepMV.mixedFreqEmbed p = z
  · obtain ⟨p, rfl⟩ := hz
    simp only [IndepMV.mixedCoeffExtend_embed, Pi.sub_apply]
  · simp only [IndepMV.mixedCoeffExtend, Function.extend_apply' _ _ z hz, Pi.sub_apply,
      Pi.zero_apply]
    simp

/-- Reconstruction is linear under joint coefficient integrability. -/
theorem profileReconstruction_sub_of_integrable (a b : MixedCoeffField d d)
    (ha : Integrable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hb : Integrable (mixedCoeffUncurry b) (coeffMeasure d d))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (a - b) x v =
      profileReconstruction a x v - profileReconstruction b x v := by
  have hsub : Integrable (mixedCoeffUncurry (a - b)) (coeffMeasure d d) := by
    exact (ha.sub hb).congr (Filter.Eventually.of_forall fun _ => rfl)
  have hrecon (c : MixedCoeffField d d)
      (hc : Integrable (mixedCoeffUncurry c) (coeffMeasure d d)) :
      profileReconstruction c x v =
        (fourierModeNormalization d : ℂ) *
          (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
            IndepMV.mixedFourierIntegral c (xToEuclidean x, v)) := by
    rw [IndepMV.profileReconstruction_eq_source_sum hc]
    have hs : (∑' k : LatticeVec d, (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ eta, c k eta * IndepMV.velChar eta v) * IndepMV.posChar k x) =
        (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
          IndepMV.mixedFourierIntegral c (xToEuclidean x, v)) := by
      rw [IndepMV.mixedFourierIntegral_eq_tsum hc.aestronglyMeasurable hc.norm]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      simp only [xToEuclidean_eq_toEuclid, CoordSobolev.toEuclid_apply_coord]
      ring
    rw [hs]
  rw [hrecon (a - b) hsub, hrecon a ha, hrecon b hb]
  have haext : Integrable (IndepMV.mixedCoeffExtend a)
      (IndepMV.mixedFreqMeasure (d := d)) := by
    rw [← integrable_norm_iff
      (IndepMV.aestronglyMeasurable_mixedCoeffExtend ha.aestronglyMeasurable)]
    simpa only [pow_zero, one_mul] using
      IndepMV.integrable_mixedCoeffExtend_moment 0 ha.aestronglyMeasurable (by
        convert ha.norm using 1
        funext p
        simp only [Nat.cast_zero, Real.rpow_zero, one_mul, mixedCoeffUncurry])
  have hbext : Integrable (IndepMV.mixedCoeffExtend b)
      (IndepMV.mixedFreqMeasure (d := d)) := by
    rw [← integrable_norm_iff
      (IndepMV.aestronglyMeasurable_mixedCoeffExtend hb.aestronglyMeasurable)]
    simpa only [pow_zero, one_mul] using
      IndepMV.integrable_mixedCoeffExtend_moment 0 hb.aestronglyMeasurable (by
        convert hb.norm using 1
        funext p
        simp only [Nat.cast_zero, Real.rpow_zero, one_mul, mixedCoeffUncurry])
  unfold IndepMV.mixedFourierIntegral VectorFourier.fourierIntegral
  rw [mixedCoeffExtend_sub]
  have hia := (VectorFourier.fourierIntegral_convergent_iff
    (μ := IndepMV.mixedFreqMeasure (d := d))
    (L := (IndepMV.sourceSynthesisPairing (d := d)).toLinearMap₁₂)
    Real.continuous_fourierChar (IndepMV.sourceSynthesisPairing (d := d)).continuous₂
    (xToEuclidean x, v)).2 haext
  have hib := (VectorFourier.fourierIntegral_convergent_iff
    (μ := IndepMV.mixedFreqMeasure (d := d))
    (L := (IndepMV.sourceSynthesisPairing (d := d)).toLinearMap₁₂)
    Real.continuous_fourierChar (IndepMV.sourceSynthesisPairing (d := d)).continuous₂
    (xToEuclidean x, v)).2 hbext
  rw [show (fun z ↦ 𝐞 (-IndepMV.sourceSynthesisPairing.toLinearMap₁₂ z
      (xToEuclidean x, v)) • (IndepMV.mixedCoeffExtend a - IndepMV.mixedCoeffExtend b) z) =
      (fun z ↦ 𝐞 (-IndepMV.sourceSynthesisPairing.toLinearMap₁₂ z
        (xToEuclidean x, v)) • IndepMV.mixedCoeffExtend a z) -
      (fun z ↦ 𝐞 (-IndepMV.sourceSynthesisPairing.toLinearMap₁₂ z
        (xToEuclidean x, v)) • IndepMV.mixedCoeffExtend b z) by
    funext z
    simp only [Pi.sub_apply, smul_sub]]
  change (fourierModeNormalization d : ℂ) *
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ z, (𝐞 (-IndepMV.sourceSynthesisPairing.toLinearMap₁₂ z (xToEuclidean x, v)) •
          IndepMV.mixedCoeffExtend a z -
          𝐞 (-IndepMV.sourceSynthesisPairing.toLinearMap₁₂ z (xToEuclidean x, v)) •
            IndepMV.mixedCoeffExtend b z) ∂IndepMV.mixedFreqMeasure) = _
  rw [integral_sub hia hib]
  ring


end

end LandauDamping.Limit
