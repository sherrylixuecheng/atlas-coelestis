import LiebThirring.Analysis.FundamentalSolution
import Physlib.SpaceAndTime.Space.Derivatives.Laplacian

/-!
# Newton kernel identity on Physlib `Space 3`

Two bridges between Physlib's `Space 3` and the vendored LiebThirring
fundamental-solution result, which is stated on `Position = EuclideanSpace ℝ (Fin 3)` with
Mathlib's Laplacian.

* `space_laplacian_eq_laplacian`: for a `C²` function on `Space d`, Physlib's coordinate
  Laplacian `Δ = Σᵢ ∂ᵢ∂ᵢ` agrees with Mathlib's basis-free Laplacian.
* `integral_inv_norm_sub_mul_space_laplacian`: for a `C²` compactly supported
  `g : Space 3 → ℝ`, `∫ ‖x - y‖⁻¹ Δg(x) dx = -4π g(y)`. The proof transports
  `LiebThirring.integral_inv_norm_sub_mul_laplacian` along the linear isometry
  `Space.basis.repr : Space 3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`, which preserves Lebesgue measure
  and commutes with the Laplacian.

Used by the EL-17 non-zero current witness (`Electromagnetism.BiotSavartNonzeroCurrent`).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Shared

/-- Physlib's coordinate Laplacian equals Mathlib's Laplacian for `C²` functions on `Space d`. -/
theorem space_laplacian_eq_laplacian {d : ℕ} {g : Space d → ℝ} (hg : ContDiff ℝ 2 g) :
    Space.laplacian g = Laplacian.laplacian g := by
  have hD : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  funext x
  rw [Space.laplacian_eq_sum_snd_deriv,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g Space.basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Space.deriv_eq_fderiv_fun]
  rw [fderiv_clm_apply (hD x) (differentiableAt_const _)]
  simp

/-- Mathlib's Laplacian commutes with composition by a linear isometry equivalence. -/
private theorem laplacian_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x : E) :
    Laplacian.laplacian (g ∘ e.symm) (e x) = Laplacian.laplacian g x := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (g ∘ e.symm) (b.map e),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (e.symm.toContinuousLinearEquiv : F →L[ℝ] E) hg (e x) (i := 2) le_rfl
  have hfun : g ∘ ((e.symm.toContinuousLinearEquiv : F →L[ℝ] E) : F → E) = g ∘ e.symm := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    OrthonormalBasis.map_apply]
  congr 1
  · simp
  · funext j
    fin_cases j <;> simp

/-- The Newton kernel identity on Physlib `Space 3`: for `g` of class `C²` with compact support,
`∫ ‖x - y‖⁻¹ Δg(x) dx = -4π g(y)`. -/
theorem integral_inv_norm_sub_mul_space_laplacian {g : Space 3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (y : Space 3) :
    (∫ x, ‖x - y‖⁻¹ * Space.laplacian g x) = -4 * Real.pi * g y := by
  let e : Space 3 ≃ₗᵢ[ℝ] LiebThirring.Position := Space.basis.repr
  have hh : ContDiff ℝ 2 (g ∘ e.symm) := hg.comp e.symm.contDiff
  have hhc : HasCompactSupport (g ∘ e.symm) := hgc.comp_homeomorph e.symm.toHomeomorph
  have key := LiebThirring.integral_inv_norm_sub_mul_laplacian hh hhc (e y)
  have hy : (g ∘ e.symm) (e y) = g y := by simp
  rw [hy] at key
  rw [← key, ← (e.measurePreserving).integral_comp e.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [space_laplacian_eq_laplacian hg, laplacian_comp_linearIsometryEquiv e hg x, ← map_sub,
    e.norm_map]

end Coelestis.Shared
