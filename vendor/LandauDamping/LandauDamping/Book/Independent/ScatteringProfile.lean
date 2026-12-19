import LandauDamping.Book.Independent.SourceDerivativeBounds

/-! # Smooth physical synthesis of a Gevrey coefficient

Positive-radius Gevrey square integrability supplies every polynomially weighted `L¹` frequency
moment. Mathlib's vector Fourier integral may therefore be differentiated to every order.
-/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Geometry MeasureTheory
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-- The source-normalized inverse synthesis of one mixed coefficient field. -/
def synth (b : MixedCoeffField d d) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑' k : Fin d → ℤ,
      (∫ eta : EuclideanSpace ℝ (Fin d), b k eta * velChar eta v) * posChar k x

/-- The physical scattering profile is synthesized from its zeroth moment coefficient. -/
def scatteringProfile
    (finf : (Fin d → ℕ) → MixedCoeffField d d) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  synth (finf 0)

/-- A measurable coefficient with finite positive-radius Gevrey square norm has a smooth physical
inverse synthesis. -/
theorem contDiff_synth_of_finiteGevreyCoeff
    {lam s : ℝ} {b : MixedCoeffField d d}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (synth b)) := by
  let c : ℂ := ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)
  have hpoly : ∀ n : ℕ, Integrable (fun p : CoeffIndex d d =>
      mixedBracket p.1 p.2 ^ (n : ℝ) * ‖b p.1 p.2‖) (coeffMeasure d d) :=
    fun n => hb.integrable_poly_mul hlam hs n
  have hmom : ∀ n : ℕ, Integrable (fun z => ‖z‖ ^ n * ‖mixedCoeffExtend b z‖)
      (mixedFreqMeasure (d := d)) := fun n =>
    integrable_mixedCoeffExtend_moment n hb.1 (hpoly n)
  have hfourier : ContDiff ℝ ∞ (mixedFourierIntegral b) :=
    VectorFourier.contDiff_fourierIntegral (L := sourceSynthesisPairing (d := d))
      (fun n _ => hmom n)
  have hnorm : Integrable (fun p : CoeffIndex d d => ‖b p.1 p.2‖)
      (coeffMeasure d d) := by
    simpa using hpoly 0
  have hchart : ContDiff ℝ ∞ (fun z : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      (xToEuclidean z.1, z.2)) :=
    ((CoordSobolev.toEuclid d).toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      contDiff_snd
  have hfourier' : ContDiff ℝ ∞ (fun z : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      mixedFourierIntegral b (xToEuclidean z.1, z.2)) :=
    hfourier.comp hchart
  have hrecon : Function.uncurry (synth b) = fun z =>
      c * mixedFourierIntegral b (xToEuclidean z.1, z.2) := by
    funext z
    rw [mixedFourierIntegral_eq_tsum hb.1 hnorm (xToEuclidean z.1) z.2]
    rfl
  rw [hrecon]
  exact contDiff_const.mul hfourier'

/-- The scattering profile synthesized from a finite zeroth coefficient is smooth. -/
theorem scatteringProfile_smooth
    {lam s : ℝ} {finf : (Fin d → ℕ) → MixedCoeffField d d}
    (hfin : FiniteGevreyCoeff lam s (finf 0)) (hlam : 0 < lam) (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (scatteringProfile finf)) := by
  exact contDiff_synth_of_finiteGevreyCoeff hfin hlam hs

end


end LandauDamping.IndepMV
