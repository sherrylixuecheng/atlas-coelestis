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

/-! A tube-level cross-section consequence of the human proof. The side
boundary has zero vorticity flux, so the two cap fluxes agree. -/
theorem helmholtz_cross_section_flux_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (bottom top side : α → ℝ)
    (hBottom : Integrable bottom μ) (hTop : Integrable top μ)
    (hSide : ∫ q, side q ∂μ = 0)
    (hBalance : ∫ q, top q ∂μ - ∫ q, bottom q ∂μ + ∫ q, side q ∂μ = 0) :
    (∫ q, top q ∂μ) = ∫ q, bottom q ∂μ := by
  rw [hSide, add_zero] at hBalance
  linarith

/-- Abstract tube data used in the classical divergence-theorem proof.
The two cap flux densities and the side flux are represented on one fixed
parameter measure. -/
structure VortexTubeFluxData {α : Type*} [MeasurableSpace α]
    (μ : Measure α) where
  bottom : α → ℝ
  top : α → ℝ
  side : α → ℝ
  bottom_integrable : Integrable bottom μ
  top_integrable : Integrable top μ
  side_zero : ∫ q, side q ∂μ = 0
  balance : ∫ q, top q ∂μ - ∫ q, bottom q ∂μ + ∫ q, side q ∂μ = 0

theorem VortexTubeFluxData.cross_section_strength_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (tube : VortexTubeFluxData μ) :
    (∫ q, tube.top q ∂μ) = ∫ q, tube.bottom q ∂μ := by
  exact helmholtz_cross_section_flux_eq μ tube.bottom tube.top tube.side
    tube.bottom_integrable tube.top_integrable tube.side_zero tube.balance

end Coelestis.ContinuumMechanics
