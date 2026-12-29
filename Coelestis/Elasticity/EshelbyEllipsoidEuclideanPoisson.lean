import Coelestis.Elasticity.EshelbyEllipsoidWeakPoisson
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# EA-14 · Weak Poisson equation in Euclidean coordinates

For three positive semiaxes, the normalized confocal potential pairs with
Mathlib's Euclidean Laplacian as minus the volume measure restricted to
the closed ellipsoid. The coordinate equivalence preserves volume, and
the orthonormal coordinate basis gives the Cartesian Hessian trace.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open InnerProductSpace Laplacian MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The confocal potential has Euclidean weak Laplacian minus the ellipsoid density. -/
theorem eshelby_ellipsoid_confocal_weak_poisson_euclidean (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyEllipsoidConfocalPotential a (ofLp x) * Δ φ x) =
      -(∫ x in {x | eshelbyConfocalLevel a (ofLp x) 0 ≤ 1}, φ x) := by
  classical
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let E := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hE : MeasurePreserving E (volume : Measure (Fin 3 → ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hLap (x : Fin 3 → ℝ) :
      Δ φ (e x) = ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ (φ ∘ e)) x (Pi.single i 1) (Pi.single i 1) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let v : Fin 3 → ℝ := Pi.single i 1
    have hBasis : EuclideanSpace.basisFun (Fin 3) ℝ i = e v :=
      EuclideanSpace.basisFun_apply (Fin 3) ℝ i
    change iteratedFDeriv ℝ 2 φ (e x)
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
      fderiv ℝ (fderiv ℝ (φ ∘ e)) x v v
    rw [hBasis, ← show (fun _ : Fin 2 => e v) = ![e v, e v] by
      funext j; fin_cases j <;> rfl]
    have hDer := e.toContinuousLinearMap.iteratedFDeriv_comp_right hφ x (i := 2) (by norm_num)
    have hEval := congrArg (fun D : (Fin 3 → ℝ) [×2]→L[ℝ] ℝ => D (fun _ => v)) hDer
    simpa only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe] using hEval.symm
  rw [← hE.integral_comp E.measurableEmbedding, ← hE.setIntegral_preimage_emb E.measurableEmbedding]
  change (∫ x : Fin 3 → ℝ, eshelbyEllipsoidConfocalPotential a x * Δ φ (e x)) =
    -(∫ x in {x | eshelbyConfocalLevel a x 0 ≤ 1}, (φ ∘ e) x)
  simp_rw [hLap]
  exact eshelby_ellipsoid_confocal_weak_poisson a ha (φ ∘ e)
    (hφ.comp e.toContinuousLinearMap.contDiff) (hφc.comp_homeomorph e.toHomeomorph)

end Coelestis.Elasticity
