import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# FL-42 · Vorticity flux through an advected surface patch

In three dimensions, the flux density of vorticity through an oriented
parameterized patch is the determinant of the two tangent columns and the
vorticity column. If the tangents and vorticity are pushed forward by the same
volume-preserving deformation gradient, determinant multiplicativity gives
pointwise flux preservation and therefore preservation of the integral over
the fixed parameter domain. The material derivative and tangent transport
relations are inputs to this flux calculation.
-/

namespace Coelestis.ContinuumMechanics

open MeasureTheory

/-- A volume-preserving material deformation keeps the vorticity flux density
through an advected patch constant. Its matrix argument has the two oriented
tangent vectors and the vorticity vector as columns, in that order. -/
theorem helmholtz_material_flux_density
    (F axes : Matrix (Fin 3) (Fin 3) ℝ) (hisochoric : F.det = 1) :
    (F * axes).det = axes.det := by
  rw [Matrix.det_mul, hisochoric, one_mul]

/-- Flux through a material patch is constant when all three columns are
advected by a common, volume-preserving deformation gradient. The parameter
measure supplies the oriented patch's fixed integration domain. -/
theorem helmholtz_material_flux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F initial current : α → Matrix (Fin 3) (Fin 3) ℝ)
    (hisochoric : ∀ᵐ q ∂μ, (F q).det = 1)
    (hpush : ∀ᵐ q ∂μ, current q = F q * initial q)
    (hIntegrable : Integrable (fun q => (initial q).det) μ) :
    Integrable (fun q => (current q).det) μ ∧
      (∫ q, (current q).det ∂μ) = ∫ q, (initial q).det ∂μ := by
  have hpoint : (fun q => (current q).det) =ᵐ[μ] (fun q => (initial q).det) := by
    filter_upwards [hisochoric, hpush] with q hdet hcols
    exact congrArg Matrix.det hcols |>.trans (helmholtz_material_flux_density _ _ hdet)
  exact ⟨hIntegrable.congr hpoint.symm, integral_congr_ae hpoint⟩

end Coelestis.ContinuumMechanics
