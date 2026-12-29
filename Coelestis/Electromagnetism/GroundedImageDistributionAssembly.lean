import Coelestis.Electromagnetism.GroundedImagePointSource
import LiebThirring.Analysis.FundamentalSolutionIntegrability
import Mathlib.Analysis.Distribution.Distribution

/-!
# EL-18 · The grounded-image Poisson equation as an equality of distributions

On the positive half-space or the exterior of a sphere, the grounded image
potential defines a distribution by integration against smooth, compactly
supported real tests. Its distributional Laplacian is the Dirac distribution
at the physical source times `-4π q`, where `q / dist x y` is the physical
Coulomb pole already present in the image formula. The image charge lies
outside the test domain. We use Mathlib's continuous linear Laplacian from
iterated line derivatives.

Catalogue id: EL-18.
-/

set_option autoImplicit false

open MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem local_integrability_of_two_poles (q v : ℝ) (y a : 𝔼) :
    LocallyIntegrable (fun x : 𝔼 => q / dist x y - v / dist x a) := by
  have hPole (p : ℝ) (z : 𝔼) : LocallyIntegrable (fun x : 𝔼 => p / dist x z) := by
    rw [show (fun x : 𝔼 => p / dist x z) = p • (fun x : 𝔼 => ‖x - z‖⁻¹) by
      funext x
      simp [div_eq_mul_inv, dist_eq_norm]]
    exact (LiebThirring.locallyIntegrable_inv_norm_sub z).smul p
  exact (hPole q y).sub (hPole v a)

private theorem laplacianCLM_test_apply {Ω : Opens 𝔼} (φ : 𝓓(Ω, ℝ)) (x : 𝔼) :
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓(Ω, ℝ) φ x = Δ (φ : 𝔼 → ℝ) x := by
  let b := stdOrthonormalBasis ℝ 𝔼
  rw [LineDeriv.laplacianCLM_eq_sum b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ : 𝔼 → ℝ) b]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDeriv (g : 𝓓(Ω, ℝ)) (v : 𝔼) : ((∂_{v} g : 𝓓(Ω, ℝ)) : 𝔼 → ℝ) =
      fun z => fderiv ℝ (g : 𝔼 → ℝ) z v := by
    funext z
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact (g.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
  change (((∂_{b i} (∂_{b i} φ) : 𝓓(Ω, ℝ)) : 𝔼 → ℝ) x) =
    iteratedFDeriv ℝ 2 (φ : 𝔼 → ℝ) x ![b i, b i]
  rw [hDeriv, hDeriv, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : ContDiff ℝ 1 (fderiv ℝ (φ : 𝔼 → ℝ)) :=
    φ.contDiff.fderiv_right (m := 1) (by simp)
  change fderiv ℝ (fun z => fderiv ℝ (φ : 𝔼 → ℝ) z (b i)) x (b i) =
    fderiv ℝ (fderiv ℝ (φ : 𝔼 → ℝ)) x (b i) (b i)
  rw [fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const _)]
  simp

private theorem laplacianCLM_distribution_apply {Ω : Opens 𝔼} (T : 𝓓'(Ω, ℝ)) (φ : 𝓓(Ω, ℝ)) :
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ) T φ = T (LineDeriv.laplacianCLM ℝ 𝔼 𝓓(Ω, ℝ) φ) := by
  let b := stdOrthonormalBasis ℝ 𝔼
  rw [LineDeriv.laplacianCLM_eq_sum b, LineDeriv.laplacianCLM_eq_sum b]
  simp [sum_apply, Distribution.lineDerivOp_apply_apply, map_sum]

private theorem distributional_point_source_of_pairing {Ω : Opens 𝔼} {V : 𝔼 → ℝ}
    {q : ℝ} {y : 𝔼} (hV : LocallyIntegrable V)
    (hPair : ∀ φ : 𝓓(Ω, ℝ), (∫ x, V x * Δ (φ : 𝔼 → ℝ) x) = -4 * Real.pi * q * φ y) :
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ) (Distribution.ofFun Ω V volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) := by
  ext φ
  rw [laplacianCLM_distribution_apply, Distribution.ofFun_apply (hV.locallyIntegrableOn Ω)]
  change (∫ x, (LineDeriv.laplacianCLM ℝ 𝔼 𝓓(Ω, ℝ) φ x) * V x) =
    (-4 * Real.pi * q) * Distribution.delta y φ
  rw [Distribution.delta_apply, ← hPair φ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change LineDeriv.laplacianCLM ℝ 𝔼 𝓓(Ω, ℝ) φ x * V x = V x * Δ (φ : 𝔼 → ℝ) x
    rw [laplacianCLM_test_apply, mul_comm])

/-- Distributional Poisson equation for the grounded-plane image potential,
on the physical half-space. -/
theorem grounded_plane_image_poisson_distribution (i : Fin 3) (q : ℝ) {y : 𝔼}
    (hy : 0 < y i) :
    let Ω : Opens 𝔼 := ⟨{x : 𝔼 | 0 < x i},
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous⟩
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
        (Distribution.ofFun Ω (groundedPlanePotential i q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) := by
  exact distributional_point_source_of_pairing
    (local_integrability_of_two_poles q q y (PDE.Common.coordinateReflection i y))
    (fun φ => (grounded_plane_image_point_source i q hy φ).2)

/-- Distributional Poisson equation for the grounded-sphere image potential,
on its exterior. -/
theorem grounded_sphere_image_poisson_distribution (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c) :
    let Ω : Opens 𝔼 := ⟨{x : 𝔼 | R < dist x c},
      isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
        (Distribution.ofFun Ω (groundedSpherePotential c R q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) := by
  exact distributional_point_source_of_pairing
    (local_integrability_of_two_poles q (q * R / dist y c) y (EuclideanGeometry.inversion c R y))
    (fun φ => (grounded_sphere_image_point_source c q hR hy φ).2)

end Coelestis.Electromagnetism
