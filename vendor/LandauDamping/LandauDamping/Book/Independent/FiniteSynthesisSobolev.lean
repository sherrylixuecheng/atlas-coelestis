import LandauDamping.Book.Independent.FiniteSynthesisDerivatives
import LandauDamping.Book.Independent.PhysicalClass
import LandauDamping.Base.CoordSobolev.WordDeriv

/-!
# Physical Sobolev membership from finite Gevrey synthesis

The exact fixed-direction multiplier formula gives scalar `L²` control for every evaluation of an
iterated derivative.  A finite-basis bound then upgrades those scalar estimates to the full
continuous-multilinear-map norm on the source cylinder.
-/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- The continuous linear change from the source's physical product norm to the Euclidean chart
used by the vector Fourier integral. -/
noncomputable def physicalPhaseToEuclidean (d : ℕ) :
    PhysicalPhaseSpace d →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (CoordSobolev.toEuclid d).toContinuousLinearMap.prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))

@[simp] theorem physicalPhaseToEuclidean_apply (p : PhysicalPhaseSpace d) :
    physicalPhaseToEuclidean d p = (xToEuclidean p.1, p.2) := rfl

/-- Every fixed evaluation of every iterated derivative of a finite Gevrey synthesis belongs to
physical `L²`. -/
theorem memLp_iteratedFDeriv_synth_apply {n : ℕ} {lam s : ℝ}
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (w : Fin n → PhysicalPhaseSpace d) :
    MemLp (fun p : PhysicalPhaseSpace d =>
      iteratedFDeriv ℝ n (Function.uncurry (synth b)) p w) 2 (physicalMeasure d) := by
  let T := physicalPhaseToEuclidean d
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℂ := fun z =>
    synth b (fun i => z.1 i) z.2
  let wE : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun i => T (w i)
  have hF : ContDiff ℝ ∞ F := by
    let c : ℂ := ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)
    have hpoly : ∀ r : ℕ, Integrable (fun p : CoeffIndex d d =>
        mixedBracket p.1 p.2 ^ (r : ℝ) * ‖b p.1 p.2‖) (coeffMeasure d d) :=
      fun r => hb.integrable_poly_mul hlam hs r
    have hmom : ∀ r : ℕ, Integrable (fun z => ‖z‖ ^ r * ‖mixedCoeffExtend b z‖)
        (mixedFreqMeasure (d := d)) := fun r =>
      integrable_mixedCoeffExtend_moment r hb.1 (hpoly r)
    have hfourier : ContDiff ℝ ∞ (mixedFourierIntegral b) :=
      VectorFourier.contDiff_fourierIntegral (L := sourceSynthesisPairing (d := d))
        (fun r _ => hmom r)
    have hnorm : Integrable (fun p : CoeffIndex d d => ‖b p.1 p.2‖)
        (coeffMeasure d d) := by simpa using hpoly 0
    have hrecon : F = fun z => c * mixedFourierIntegral b z := by
      funext z
      rw [mixedFourierIntegral_eq_tsum hb.1 hnorm z.1 z.2]
      rfl
    rw [hrecon]
    exact contDiff_const.mul hfourier
  have hsynth := isMixedSynthesis_iteratedFDeriv_synth_fixedDirections hb hlam hs wE
  have hcfin := hb.fixedDirectionDerivCoeff hlam hs wE
  have hscalar : MemLp (fun p : PhysicalPhaseSpace d =>
      iteratedFDeriv ℝ n F (xToEuclidean p.1, p.2) wE) 2 (physicalMeasure d) := by
    exact hcfin.memLp_of_isMixedSynthesis (by positivity) hs hsynth
  have hfun : Function.uncurry (synth b) = F ∘ T := by
    funext p
    rfl
  have heq : (fun p : PhysicalPhaseSpace d =>
      iteratedFDeriv ℝ n (Function.uncurry (synth b)) p w) =
      fun p => iteratedFDeriv ℝ n F (xToEuclidean p.1, p.2) wE := by
    funext p
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right T hF p
      (by exact_mod_cast le_top)]
    rfl
  rw [heq]
  exact hscalar

-- The finite-basis lifting theorem synthesizes the product-space basis and its measurable-space
-- instances; give typeclass synthesis a bounded local budget for that single application.
set_option synthInstance.maxHeartbeats 100000 in
/-- Every full multilinear iterated derivative of a finite Gevrey synthesis belongs to physical
`L²`. -/
theorem memLp_iteratedFDeriv_synth {n : ℕ} {lam s : ℝ}
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s) :
    MemLp (iteratedFDeriv ℝ n (Function.uncurry (synth b))) 2 (physicalMeasure d) := by
  apply ContinuousMultilinearMap.memLp_of_forall_eval_memLp (physicalPhaseBasis d) n
  · exact ((contDiff_synth_of_finiteGevreyCoeff hb hlam hs).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable
  · exact fun w => memLp_iteratedFDeriv_synth_apply hb hlam hs w

/-- A coefficient satisfying the literal mixed synthesis identity agrees with the normalized
`synth` function. -/
theorem physicalMoment_eq_uncurry_synth_of_isMixedSynthesis
    (alpha : Fin d → ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (h : IsMixedSynthesis b (fun x v => ((velMonomial alpha v : ℝ) : ℂ) * u x v)) :
    physicalMoment alpha u = Function.uncurry (synth b) := by
  unfold IsMixedSynthesis at h
  funext p
  change ((velMonomial alpha p.2 : ℝ) : ℂ) * u p.1 p.2 = _
  have hp := h p.1 p.2
  change ((velMonomial alpha p.2 : ℝ) : ℂ) * u p.1 p.2 = _ at hp
  rw [hp]
  change (∑' k : Fin d → ℤ,
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ eta : EuclideanSpace ℝ (Fin d), b k eta * velChar eta p.2) * posChar k p.1) =
    (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑' k : Fin d → ℤ,
        (∫ eta : EuclideanSpace ℝ (Fin d), b k eta * velChar eta p.2) * posChar k p.1)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

/-- Finite Gevrey control of every retained moment coefficient gives static physical
`H^K_L` membership of the synthesized zeroth coefficient, at every finite derivative order `K`.
No coefficient beyond the retained range `|alpha| ≤ L` is used. -/
theorem memPhysicalHkEll_synth_of_momentSynthesisOn {K L : ℕ} {lam s : ℝ}
    (a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hsynth : IsMomentSynthesisOn L a (synth (a 0)))
    (hfin : ∀ alpha ∈ multiIdx d L, FiniteGevreyCoeff lam s (a alpha))
    (hlam : 0 < lam) (hs : 0 < s) :
    MemPhysicalHkEll K L (synth (a 0)) := by
  have hzero : (0 : Fin d → ℕ) ∈ multiIdx d L := by simp [mem_multiIdx]
  refine ⟨(contDiff_synth_of_finiteGevreyCoeff (hfin 0 hzero) hlam hs).of_le
    (by exact_mod_cast le_top), ?_⟩
  intro alpha halpha j _hj
  have heq : physicalMoment alpha (synth (a 0)) = Function.uncurry (synth (a alpha)) :=
    physicalMoment_eq_uncurry_synth_of_isMixedSynthesis alpha (synth (a 0)) (a alpha)
      (hsynth alpha halpha)
  rw [heq]
  exact memLp_iteratedFDeriv_synth (hfin alpha halpha) hlam hs

end

end LandauDamping.IndepMV
