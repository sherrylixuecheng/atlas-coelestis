import Coelestis.Electromagnetism.GroundedPlaneSheetUniquenessAssembly

/-! # EL-18 · The sheet may be changed off the physical plane -/

set_option autoImplicit false

open Set Metric MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

private noncomputable def source : 𝔼 := EuclideanSpace.single 0 2

private noncomputable def offPlane : 𝔼 := EuclideanSpace.single 0 1

private noncomputable def density (x : 𝔼) : ℝ :=
  groundedImageSurfaceCharge (groundedPlanePotential 0 1 source) x (EuclideanSpace.single 0 1)

private noncomputable def trialSheet (x : 𝔼) : ℝ :=
  if x = offPlane then density x + 1 else density x

private theorem source_above : 0 < source 0 := by norm_num [source]

private theorem trial_agreement : trialSheet =ᵐ[groundedPlaneArea 0] density := by
  let chart := groundedPlaneChart 0
  have hGeo := grounded_plane_chart_geometry 0
  have hEmb : MeasurableEmbedding chart := hGeo.1.isClosedEmbedding.measurableEmbedding
  change ∀ᵐ x ∂Measure.map chart (volume : Measure 𝔼₂), trialSheet x = density x
  apply hEmb.ae_map_iff.2
  filter_upwards with z
  have hmem : chart z ∈ Set.range (groundedPlaneChart 0) := ⟨z, rfl⟩
  rw [hGeo.2] at hmem
  have hone : offPlane 0 = 1 := by simp [offPlane]
  have hne : chart z ≠ offPlane := by
    intro he
    change chart z 0 = 0 at hmem
    rw [he, hone] at hmem
    exact one_ne_zero hmem
  exact if_neg hne

/-- The altered off-plane value differs from the canonical one. The trial
still satisfies the ambient joint law, so it agrees with the canonical
density almost everywhere on the actual plane. -/
example :
    trialSheet offPlane ≠ density offPlane ∧
      trialSheet =ᵐ[groundedPlaneArea 0] density := by
  have hdiff : trialSheet offPlane = density offPlane + 1 := by simp [trialSheet]
  refine ⟨by rw [hdiff]; linarith, ?_⟩
  let O : Set 𝔼 := {x | 0 < x 0}
  let pole : 𝔼 → ℝ := fun x => (1 : ℝ) / dist x source
  let V := groundedPlanePotential 0 1 source
  let w := V - pole
  let U : 𝔼 → ℝ := O.indicator (fun x => pole x + w x)
  let Ω : Opens 𝔼 := ⊤
  have hw : GroundedCoulombCorrection O pole w :=
    (grounded_plane_image_dirichlet 0 1 source_above).1
  have hCanon : Integrable density (groundedPlaneArea 0) :=
    (grounded_plane_image_total_surface_charge 0 1 source source_above).1
  have hTrial : LocallyIntegrable trialSheet (groundedPlaneArea 0) :=
    hCanon.locallyIntegrable.congr trial_agreement.symm
  have hU : U = groundedPlaneZeroExtension 0 1 source := by
    funext x
    have he : pole x + w x = V x := by
      change pole x + (V x - pole x) = V x
      ring
    by_cases hx : x ∈ O
    · exact (indicator_of_mem hx _).trans (he.trans (indicator_of_mem hx V).symm)
    · exact (indicator_of_notMem hx _).trans (indicator_of_notMem hx V).symm
  have hAE : trialSheet =ᵐ[(groundedPlaneArea 0).restrict Ω] density := by
    simpa only [Ω, Opens.coe_top, Measure.restrict_univ] using trial_agreement
  have hD : Distribution.ofFun Ω trialSheet (groundedPlaneArea 0) ⊤ =
      Distribution.ofFun Ω density (groundedPlaneArea 0) ⊤ :=
    Distribution.ofFun_congr_ae hAE
  have hLaw : LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ) (Distribution.ofFun Ω U volume ⊤) =
      (-4 * Real.pi * 1) • (Distribution.delta source : 𝓓'(Ω, ℝ)) -
        (4 * Real.pi) • Distribution.ofFun Ω trialSheet (groundedPlaneArea 0) ⊤ := by
    rw [hU, hD]
    exact grounded_plane_zero_extension_poisson_distribution 0 1 source source_above
  exact (grounded_plane_admissible_correction_sheet_unique 0 1 source w trialSheet
    source_above hw hTrial hLaw).2

end Coelestis.Electromagnetism
