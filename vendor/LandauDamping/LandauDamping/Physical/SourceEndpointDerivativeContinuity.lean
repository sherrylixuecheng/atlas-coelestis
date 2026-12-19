import LandauDamping.Limit.EpsilonLimit.JointRegularity.SpaceDeriv
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation

/-! # Continuity of the endpoint spatial-derivative operator formula -/

namespace LandauDamping.Limit

open Geometry Set

noncomputable section

variable {d : ℕ}

/-- The endpoint spatial derivative formula for abstract operator families. -/
def endpointSpaceDerivativeFormula
    (A : X d × EuclideanSpace ℝ (Fin d) →
      (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ)
    (B : ℝ × X d × EuclideanSpace ℝ (Fin d) →
      (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ)
    (c : ℂ) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  let px := ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))
  let pv := ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))
  c • ((A ((0 : X d), p.2.2)).comp
      ((0 : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod pv) +
    (B p).comp ((px - p.1 • ((euclideanToXL d).comp pv)).prod pv))

/-- Abstract continuity engine for the spatial derivative formula.  The two operator families
are kept abstract so elaboration never unfolds the Fourier reconstruction or a limit setup. -/
theorem continuousOn_endpointSpaceDerivativeFormula
    (A : X d × EuclideanSpace ℝ (Fin d) →
      (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ)
    (B : ℝ × X d × EuclideanSpace ℝ (Fin d) →
      (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ)
    (hA : Continuous A) {S : Set (ℝ × X d × EuclideanSpace ℝ (Fin d))}
    (hB : ContinuousOn B S) (c : ℂ) :
    ContinuousOn (endpointSpaceDerivativeFormula A B c) S := by
  let px := ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))
  let pv := ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))
  have hAe : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      A ((0 : X d), p.2.2)) S :=
    (hA.comp (continuous_const.prodMk continuous_snd.snd)).continuousOn
  have hshear : Continuous (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      ((px - p.1 • ((euclideanToXL d).comp pv)).prod pv)) := by
    have hfirst : Continuous (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        px - p.1 • ((euclideanToXL d).comp pv)) := by
      fun_prop
    exact (ContinuousLinearMap.prodL ℝ).continuous.comp
      (hfirst.prodMk continuous_const)
  have hc : ContinuousOn (fun _ : ℝ × X d × EuclideanSpace ℝ (Fin d) => c) S :=
    continuousOn_const
  simpa only [endpointSpaceDerivativeFormula, px, pv, Pi.smul_def, Pi.add_def] using! hc.smul
    ((hAe.clm_comp continuousOn_const).add (hB.clm_comp hshear.continuousOn))

/-- Continuity engine for bundling a continuous spatial derivative with the scalar time
derivative supplied by the transport equation. -/
theorem continuousOn_endpointFullDerivativeFormula
    (L : ℝ × X d × EuclideanSpace ℝ (Fin d) →
      (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ)
    (u : ℝ × X d × EuclideanSpace ℝ (Fin d) →
      X d × EuclideanSpace ℝ (Fin d))
    (z : Fin d → X d × EuclideanSpace ℝ (Fin d))
    (E : Fin d → ℝ × X d × EuclideanSpace ℝ (Fin d) → ℂ)
    {S : Set (ℝ × X d × EuclideanSpace ℝ (Fin d))}
    (hL : ContinuousOn L S) (hu : ContinuousOn u S)
    (hE : ∀ j, ContinuousOn (E j) S) :
    ContinuousOn (fun p =>
      (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))).smulRight
          (-L p (u p) - ∑ j : Fin d, E j p * L p (z j)) +
        (L p).comp ((posProj d).prod (velProj d))) S := by
  have htransport : ContinuousOn (fun p => L p (u p)) S := hL.clm_apply hu
  have hz (j : Fin d) : ContinuousOn (fun p => L p (z j)) S :=
    hL.clm_apply continuousOn_const
  have htau : ContinuousOn
      (fun p => -L p (u p) - ∑ j : Fin d, E j p * L p (z j)) S :=
    htransport.neg.sub (continuousOn_finsetSum _ fun j _ => (hE j).mul (hz j))
  exact (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ℝ × X d × EuclideanSpace ℝ (Fin d)) ℂ)
        (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d)))).continuous.continuousOn.comp
          htau (fun _ _ => Set.mem_univ _)).add
    (hL.clm_comp continuousOn_const)

/-- Continuity engine for a scalar equilibrium term plus a pulled-back profile term. -/
theorem continuousOn_endpointSolutionFormula
    (A : X d × EuclideanSpace ℝ (Fin d) → ℂ)
    (B : ℝ × X d × EuclideanSpace ℝ (Fin d) → ℂ)
    (hA : Continuous A) {S : Set (ℝ × X d × EuclideanSpace ℝ (Fin d))}
    (hB : ContinuousOn B S) (c : ℂ) :
    ContinuousOn (fun p => c * (A ((0 : X d), p.2.2) + B p)) S := by
  have hAp : ContinuousOn
      (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) => A ((0 : X d), p.2.2)) S :=
    (hA.comp (continuous_const.prodMk continuous_snd.snd)).continuousOn
  exact continuousOn_const.mul (hAp.add hB)

end

end LandauDamping.Limit
