import Coelestis.Electromagnetism.GroundedSphereSheetUniquenessAssembly

/-! # EL-18 · A genuine alternative representative of the unit-sphere sheet -/

set_option autoImplicit false

open Set Metric MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1

private noncomputable def source : 𝔼 := EuclideanSpace.single 0 2

private noncomputable def density : 𝔼 → ℝ := groundedSphereSurfaceDensity 0 1 1 source

private noncomputable def trialSheet (x : 𝔼) : ℝ :=
  if x = 0 then 1 else density x

private noncomputable def ν : Measure 𝕊 := (volume : Measure 𝔼).toSphere

private noncomputable def μ : Measure 𝔼 := groundedSphereArea 0 1

private theorem unitArea : μ = Measure.map (Subtype.val : 𝕊 → 𝔼) ν := by
  have hchart : groundedSphereChart (0 : 𝔼) 1 = (Subtype.val : 𝕊 → 𝔼) := by
    funext n
    simp [groundedSphereChart]
  simp [μ, ν, groundedSphereArea, hchart]

private theorem unitEmbedding : MeasurableEmbedding (Subtype.val : 𝕊 → 𝔼) :=
  MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet

private theorem source_exterior : (1 : ℝ) < dist source (0 : 𝔼) := by
  norm_num [source, dist_zero_right, PiLp.norm_single]

private theorem trial_supported_agreement : trialSheet =ᵐ[μ] density := by
  rw [unitArea]
  apply unitEmbedding.ae_map_iff.2
  filter_upwards with n
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hne : n.val ≠ (0 : 𝔼) := by
    intro he
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  simp only [trialSheet, if_neg hne]

private theorem canonical_integrable : Integrable density μ := by
  obtain ⟨hweighted, _⟩ := grounded_sphere_image_total_surface_charge (0 : 𝔼)
    1 1 source zero_lt_one source_exterior
  have hchart : density ∘ (Subtype.val : 𝕊 → 𝔼) =
      (fun n : 𝕊 => (1 : ℝ) ^ 2 * groundedImageSurfaceCharge
        (groundedSpherePotential 0 1 1 source) (0 + (1 : ℝ) • n.val) n.val) := by
    funext n
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    change groundedImageSurfaceCharge (groundedSpherePotential 0 1 1 source) n.val
      (‖n.val - (0 : 𝔼)‖⁻¹ • (n.val - 0)) = _
    simp only [sub_zero, hn, inv_one, one_smul, one_pow, one_mul, zero_add]
  rw [unitArea, unitEmbedding.integrable_map_iff, hchart]
  exact hweighted

/-- The trial density obeys the same Poisson law as the canonical sheet, and
the uniqueness theorem permits a different value at the center, off the sheet. -/
example :
    trialSheet 0 = 1 ∧ density 0 = 0 ∧ trialSheet =ᵐ[μ] density := by
  refine ⟨by simp [trialSheet], by simp [density, groundedSphereSurfaceDensity,
    groundedImageSurfaceCharge], ?_⟩
  let O : Set 𝔼 := {x | (1 : ℝ) < dist x 0}
  let pole : 𝔼 → ℝ := fun x => (1 : ℝ) / dist x source
  let w := groundedSpherePotential (0 : 𝔼) 1 1 source - pole
  let U : 𝔼 → ℝ := O.indicator (fun x => pole x + w x)
  let Ω : Opens 𝔼 := ⊤
  have hw : GroundedCoulombCorrection O pole w :=
    (grounded_sphere_image_dirichlet (0 : 𝔼) 1 zero_lt_one source_exterior).1
  have htrial : LocallyIntegrable trialSheet μ :=
    canonical_integrable.locallyIntegrable.congr trial_supported_agreement.symm
  have hU : U = groundedSphereZeroExtension 0 1 1 source := by
    funext x
    have hsum : pole x + w x = groundedSpherePotential (0 : 𝔼) 1 1 source x := by
      change pole x + (groundedSpherePotential (0 : 𝔼) 1 1 source x - pole x) = _
      ring
    by_cases hx : x ∈ O
    · exact (indicator_of_mem hx _).trans
        (hsum.trans (indicator_of_mem hx (groundedSpherePotential (0 : 𝔼) 1 1 source)).symm)
    · exact (indicator_of_notMem hx _).trans
        (indicator_of_notMem hx (groundedSpherePotential (0 : 𝔼) 1 1 source)).symm
  have hAE : trialSheet =ᵐ[μ.restrict Ω] density := by
    simpa only [Ω, Opens.coe_top, Measure.restrict_univ] using trial_supported_agreement
  have hDist : Distribution.ofFun Ω trialSheet μ ⊤ = Distribution.ofFun Ω density μ ⊤ :=
    Distribution.ofFun_congr_ae hAE
  have hLaw : LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ) (Distribution.ofFun Ω U volume ⊤) =
      (-4 * Real.pi * 1) • (Distribution.delta source : 𝓓'(Ω, ℝ)) -
        (4 * Real.pi) • Distribution.ofFun Ω trialSheet μ ⊤ := by
    rw [hU, hDist]
    exact grounded_sphere_zero_extension_poisson_distribution (0 : 𝔼) 1 1 source
      zero_lt_one source_exterior
  exact (grounded_sphere_admissible_correction_sheet_unique (0 : 𝔼) 1 1 source w trialSheet
    zero_lt_one source_exterior hw htrial hLaw).2

end Coelestis.Electromagnetism
