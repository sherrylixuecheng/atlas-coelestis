import LandauDamping.Book.Independent.ScatteringProfile
import LandauDamping.Physical.ReconstructionMoments
import LandauDamping.Limit.SourceApproximation.GevreySynthesisConvergence

/-! # Source-compatible coefficients of a reconstructed scattering profile -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open Limit
open PeriodicSynthesis

noncomputable section

variable {d N : ℕ}

/-- The source-normalized synthesis is the reconstruction divided by its spatial Fourier
normalization. -/
theorem synth_eq_inv_fourierModeNormalization_mul_profileReconstruction
    {b : MixedCoeffField d d} (hb : Integrable (mixedCoeffUncurry b) (coeffMeasure d d))
    (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    synth b x v = (fourierModeNormalization d : ℂ)⁻¹ *
      Limit.profileReconstruction b x v := by
  rw [profileReconstruction_eq_source_sum hb]
  unfold synth
  rw [← mul_assoc, inv_mul_cancel₀ (Limit.fourierModeNormalization_ne_zero_complex d), one_mul,
    ← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

/-- `synth` satisfies the independent synthesis convention by construction. -/
theorem isMixedSynthesis_synth (b : MixedCoeffField d d) : IsMixedSynthesis b (synth b) := by
  intro x v
  unfold synth
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

/-- Signed internal moment coefficients synthesize the literal moments of the source-normalized
scattering profile. No Fourier-normalization factor belongs in this coefficient family. -/
theorem scatteringProfile_momentSynthesisOn
    {lam s : ℝ} {finf : (Fin d → ℕ) → MixedCoeffField d d}
    (hfin : ∀ alpha ∈ multiIdx d N, FiniteGevreyCoeff lam s (finf alpha))
    (hlam : 0 < lam) (hs : 0 < s)
    (hmoment : ∀ alpha ∈ multiIdx d N, ∀ x v,
      velMonomial alpha v * Limit.profileReconstruction (finf 0) x v =
        Limit.profileReconstruction (physicalMomentCoeff finf alpha) x v) :
    IsMomentSynthesisOn N (fun alpha => physicalMomentCoeff finf alpha)
      (scatteringProfile finf) := by
  intro alpha halpha x v
  have hz : (0 : Fin d → ℕ) ∈ multiIdx d N := by simp [mem_multiIdx]
  have hi0 := (hfin 0 hz).integrable hlam hs
  have hia := (hfin alpha halpha).integrable hlam hs
  have his : Integrable (mixedCoeffUncurry (physicalMomentCoeff finf alpha))
      (coeffMeasure d d) := by
    rw [coeffMeasure_eq_prod]
    exact (hia.const_mul ((-1 : ℂ) ^ (∑ i, alpha i))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  rw [show (∑' k : Fin d → ℤ,
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ eta, physicalMomentCoeff finf alpha k eta * velChar eta v) * posChar k x) =
      synth (physicalMomentCoeff finf alpha) x v by
        symm
        exact isMixedSynthesis_synth _ x v]
  change ((velMonomial alpha v : ℝ) : ℂ) * synth (finf 0) x v =
    synth (physicalMomentCoeff finf alpha) x v
  rw [
    synth_eq_inv_fourierModeNormalization_mul_profileReconstruction hi0,
    synth_eq_inv_fourierModeNormalization_mul_profileReconstruction his]
  calc
    ((velMonomial alpha v : ℝ) : ℂ) *
        ((fourierModeNormalization d : ℂ)⁻¹ * Limit.profileReconstruction (finf 0) x v)
      = (fourierModeNormalization d : ℂ)⁻¹ *
          (((velMonomial alpha v : ℝ) : ℂ) * Limit.profileReconstruction (finf 0) x v) := by ring
    _ = _ := congrArg ((fourierModeNormalization d : ℂ)⁻¹ * ·)
      (hmoment alpha halpha x v)

/-- For the unnormalized reconstruction used internally by the construction, the independent
coefficient family acquires exactly one spatial normalization factor. -/
theorem reconstructedProfile_momentSynthesisOn
    {lam s : ℝ} {finf : (Fin d → ℕ) → MixedCoeffField d d}
    (hfin : ∀ alpha ∈ multiIdx d N, FiniteGevreyCoeff lam s (finf alpha))
    (hlam : 0 < lam) (hs : 0 < s)
    (hmoment : ∀ alpha ∈ multiIdx d N, ∀ x v,
      velMonomial alpha v * Limit.profileReconstruction (finf 0) x v =
        Limit.profileReconstruction (physicalMomentCoeff finf alpha) x v) :
    IsMomentSynthesisOn N
      (fun alpha k eta => (fourierModeNormalization d : ℂ) *
        physicalMomentCoeff finf alpha k eta)
      (fun x v => Limit.profileReconstruction (finf 0) x v) := by
  intro alpha halpha x v
  have hia := (hfin alpha halpha).integrable hlam hs
  have his : Integrable (mixedCoeffUncurry (physicalMomentCoeff finf alpha))
      (coeffMeasure d d) := by
    rw [coeffMeasure_eq_prod]
    exact (hia.const_mul ((-1 : ℂ) ^ (∑ i, alpha i))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have his' : Integrable (mixedCoeffUncurry (fun k eta =>
      (fourierModeNormalization d : ℂ) * physicalMomentCoeff finf alpha k eta))
      (coeffMeasure d d) := by
    exact (his.const_mul (fourierModeNormalization d : ℂ)).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  rw [show (∑' k : Fin d → ℤ,
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) * ∫ eta,
        ((fourierModeNormalization d : ℂ) * physicalMomentCoeff finf alpha k eta) *
          velChar eta v) * posChar k x) =
      synth (fun k eta => (fourierModeNormalization d : ℂ) *
        physicalMomentCoeff finf alpha k eta) x v by
          symm
          exact isMixedSynthesis_synth _ x v]
  change ((velMonomial alpha v : ℝ) : ℂ) * Limit.profileReconstruction (finf 0) x v =
    synth (fun k eta => (fourierModeNormalization d : ℂ) *
      physicalMomentCoeff finf alpha k eta) x v
  rw [synth_eq_inv_fourierModeNormalization_mul_profileReconstruction his',
    Limit.profileReconstruction_const_mul, ← mul_assoc,
    inv_mul_cancel₀ (Limit.fourierModeNormalization_ne_zero_complex d), one_mul]
  exact hmoment alpha halpha x v

end

end LandauDamping.IndepMV
