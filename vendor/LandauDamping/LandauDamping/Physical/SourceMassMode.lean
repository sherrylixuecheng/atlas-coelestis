import LandauDamping.Physical.SourceGaussianL1
import LandauDamping.Physical.BoxTranslation
import LandauDamping.Book.Independent.SourceLp
import LandauDamping.Limit.SourceApproximation.ApproximationCarrier
import LandauDamping.Limit.SourceApproximation.CoherentConvergence

/-!
# The source total mass and the zero coefficient mode

The mixed physical analysis map uses position--then--velocity integration, whereas the source
statement records total mass in the opposite order.  Fubini identifies the two, with the exact
normalization forced by `Limit.physCoeff`.  The Gaussian source carrier then converges at
`(alpha,k,eta) = (0,0,0)` to the normalized source mass.
-/

namespace LandauDamping

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
  PeriodicSynthesis
open scoped Topology

noncomputable section

variable {d m : ℕ} {lam s : ℝ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → MixedCoeffField d d}

namespace IndepMV

/-- The source hypotheses with more than `d/2` retained velocity moments imply exactly the
iterated integrability needed to define `sourceTotalMass`. -/
theorem SourceDatum.sourceMassIntegrable
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ m) :
    SourceMassIntegrable u := by
  have hu := D.integrable hlam hs hq hqm
  refine ⟨?_, ?_⟩
  · intro v
    have hc : Continuous (fun x : X d => u x v) :=
      D.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hp : PeriodicBox.PeriodicX2pi (fun x : X d => u x v) := by
      intro n x
      let e : Fin d → X d := fun i j => if j = i then 2 * Real.pi else 0
      have hi (i : Fin d) : Function.Periodic (fun y : X d => u y v) (e i) := by
        intro y
        have h := D.periodic i y v
        rw [show y + e i = Function.update y i (y i + 2 * Real.pi) by
          funext j
          by_cases hji : j = i
          · subst j
            simp [e]
          · simp [e, hji]]
        exact h
      have hall : ∀ t : Finset (Fin d), Function.Periodic (fun y : X d => u y v)
          (∑ i ∈ t, (n i) • e i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro y; simp
        | @insert i t hit ih =>
            rw [Finset.sum_insert hit]
            exact (hi i).zsmul (n i) |>.add_period ih
      have hsum := hall Finset.univ
      have hshift : (∑ i, (n i) • e i) = PeriodicBox.twoPiShift n := by
        ext j
        simp [e, PeriodicBox.twoPiShift]
        ring
      rw [hshift] at hsum
      exact hsum x
    simpa [CylinderFourier.Internal.TorusBox.sourceBox, IntegrableOn] using!
      Limit.integrable_restrict_of_continuous_periodic hc hp
        (Limit.volume_sourceBox_ne_top d)
  · have hout := hu.integral_prod_right
    simpa [Limit.physProdMeasure, CylinderFourier.Internal.TorusBox.boxMeasure,
      CylinderFourier.Internal.TorusBox.sourceBox] using hout

/-- The zero mixed coefficient is the source total mass, including the exact analysis-map
normalization.  The integrability hypothesis is joint, so the reversal of the two integrals is a
genuine application of Fubini. -/
theorem fourierModeNormalization_mul_physCoeff_zero
    (hu : Integrable (Function.uncurry u) (Limit.physProdMeasure d)) :
    ((fourierModeNormalization d : ℝ) : ℂ) *
        Limit.physCoeff (fun x : X d => u x) 0 0 =
      ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) * sourceTotalMass u := by
  have hswap :
      (∫ x : X d, ∫ v : EuclideanSpace ℝ (Fin d), u x v
          ∂volume ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) =
        ∫ v : EuclideanSpace ℝ (Fin d), ∫ x : X d, u x v
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) ∂volume :=
    integral_integral_swap hu
  rw [Limit.physCoeff_eq_prodIntegral hu 0 0]
  have hchar : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      u p.1 p.2 * Limit.mixedChar 0 0 p) = Function.uncurry u := by
    funext p
    simp [Limit.mixedChar_def, Limit.boxChar_def]
    rfl
  rw [hchar]
  have hprod : (∫ p, Function.uncurry u p ∂(Limit.physProdMeasure d)) =
      ∫ x : X d, ∫ v : EuclideanSpace ℝ (Fin d), u x v
        ∂volume ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    integral_prod _ hu
  rw [hprod]
  rw [hswap]
  change ((fourierModeNormalization d : ℝ) : ℂ) *
      (((Limit.boxCoeffConst d : ℝ) : ℂ) * _) = _
  rw [Limit.boxCoeffConst_eq_fourierModeNormalization]
  have hnu : ((fourierModeNormalization d : ℝ) : ℂ) ^ 2 =
      ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) := by
    have hp : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    have hr : fourierModeNormalization d ^ 2 = ((2 * Real.pi) ^ d)⁻¹ := by
      rw [fourierModeNormalization, div_pow, one_pow, Real.sq_sqrt hp.le, one_div]
    exact_mod_cast hr
  rw [← mul_assoc, ← pow_two, hnu]
  rfl

end IndepMV

namespace Limit

/-- At the total-mass mode, the full approximation carrier is the source Gaussian cutoff mass
times the two scalar regularizer symbols and the exact box normalization. -/
theorem sourceApproxCarrier_totalMass_mode
    {eps : ℝ} (heps : 0 < eps)
    (hu : Integrable (Function.uncurry u) (physProdMeasure d)) :
    sourceApproxCarrier eps u 0 0 0 =
      ((sepsSymbol eps (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) *
          IndepMV.sourceTotalMass (IndepMV.sourceGaussianCutoff (eps ^ 2) u) := by
  have hcut : Integrable
      (Function.uncurry (IndepMV.sourceGaussianCutoff (eps ^ 2) u)) (physProdMeasure d) := by
    have hm : AEStronglyMeasurable
        (Function.uncurry (IndepMV.sourceGaussianCutoff (eps ^ 2) u)) (physProdMeasure d) := by
      have hc : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ((Real.exp (-(eps ^ 2) * ‖p.2‖ ^ 2) : ℝ) : ℂ)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hu.aestronglyMeasurable
    refine hu.mono hm (Filter.Eventually.of_forall fun p => ?_)
    exact IndepMV.norm_sourceGaussianCutoff_le (u := u) (eps ^ 2) (sq_nonneg eps) p.1 p.2
  rw [sourceApproxCarrier, sepsMoment_zero, Seps_apply, sourceApproxCutoffFamily,
    physCompetitorFamily_zero]
  have hPi : Pieps eps (0 : LatticeVec d) = 1 := by
    apply Pieps_eq_one_of_le
    rw [latticeNorm_zero]
    positivity
  rw [hPi]
  simp only [Complex.ofReal_one, one_mul]
  change ((sepsSymbol eps (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) : ℝ) : ℂ) *
      (((fourierModeNormalization d : ℝ) : ℂ) *
        physCoeff (fun x : X d => IndepMV.sourceGaussianCutoff (eps ^ 2) u x) 0 0) = _
  rw [IndepMV.fourierModeNormalization_mul_physCoeff_zero hcut]
  ring

/-- The approximation carrier's total-mass coefficient converges to the normalized physical
source mass as the regularization scale tends to zero from above. -/
theorem tendsto_sourceApproxCarrier_totalMass_mode
    (D : IndepMV.SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ m) :
    Tendsto (fun eps : ℝ => sourceApproxCarrier eps u 0 0 0)
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) * IndepMV.sourceTotalMass u)) := by
  have hu := D.integrable hlam hs hq hqm
  have hmass := D.sourceMassIntegrable hlam hs hq hqm
  have hgauss := IndepMV.tendsto_sourceTotalMass_sourceGaussianCutoff hmass
  have hsq : Tendsto (fun eps : ℝ => eps ^ 2)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    have hnhds : Tendsto (fun eps : ℝ => eps ^ 2)
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
      simpa using
        (show ContinuousAt (fun eps : ℝ => eps ^ 2) 0 from continuousAt_id.pow 2).tendsto.mono_left
          (show 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0 from inf_le_left)
    have hpos : Tendsto (fun eps : ℝ => eps ^ 2)
        (𝓝[Set.Ioi (0 : ℝ)] 0) (Filter.principal (Set.Ioi 0)) := by
      rw [tendsto_principal]
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact sq_pos_of_pos (show 0 < eps from heps)
    exact tendsto_inf.mpr ⟨hnhds, hpos⟩
  have hmass' : Tendsto (fun eps : ℝ =>
      IndepMV.sourceTotalMass (IndepMV.sourceGaussianCutoff (eps ^ 2) u))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (IndepMV.sourceTotalMass u)) := hgauss.comp hsq
  have hsym : Tendsto (fun eps : ℝ =>
      ((sepsSymbol eps (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) : ℝ) : ℂ))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 1) := by
    have hr : Tendsto (fun eps : ℝ =>
        sepsSymbol eps (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun eps : ℝ =>
          sepsSymbol eps (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d))) 0 := by
        unfold sepsSymbol
        fun_prop
      have hzero : sepsSymbol 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
        simp [sepsSymbol]
      rw [← hzero]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hr.ofReal
  have hc : Tendsto (fun _ : ℝ => ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun eps : ℝ =>
      ((sepsSymbol eps (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) *
          IndepMV.sourceTotalMass (IndepMV.sourceGaussianCutoff (eps ^ 2) u))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) * IndepMV.sourceTotalMass u)) := by
    simpa only [one_mul, mul_assoc] using hsym.mul (hc.mul hmass')
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  rw [sourceApproxCarrier_totalMass_mode heps hu]

end Limit

end

end LandauDamping
