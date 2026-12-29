import Coelestis.Electromagnetism.GroundedImagePlaneDistributionJumpAssembly

/-! # EL-18 · A test across the grounded plane that misses the source -/

set_option autoImplicit false

open MeasureTheory Metric TopologicalSpace Set
open scoped Distributions Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

private noncomputable def source : 𝔼 := EuclideanSpace.single 0 1

private noncomputable def planeBump : ContDiffBump (0 : 𝔼) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def planeTest : 𝓓((⊤ : Opens 𝔼), ℝ) :=
  ⟨planeBump, planeBump.contDiff, planeBump.hasCompactSupport, by simp⟩

/-- The source contributes zero to this test but the surface contributes positively. -/
example :
    planeTest source = 0 ∧
      0 < ∫ x, groundedPlaneZeroExtension 0 1 source x * Δ (planeTest : 𝔼 → ℝ) x := by
  have hy : 0 < source 0 := by simp [source]
  have hdist : dist source (0 : 𝔼) = 1 := by
    simp [dist_eq_norm, source, PiLp.norm_single]
  have hzero : planeTest source = 0 := by
    change planeBump source = 0
    apply planeBump.zero_of_le_dist
    rw [hdist]
    norm_num [planeBump]
  refine ⟨hzero, ?_⟩
  let σ : 𝔼 → ℝ := fun x => groundedImageSurfaceCharge (groundedPlanePotential 0 1 source) x
    (EuclideanSpace.single 0 1)
  let c := groundedPlaneChart 0
  let g : 𝔼₂ → ℝ := fun z => planeTest (c z) / (2 * Real.pi * dist (c z) source ^ 3)
  have hc : Isometry c := (grounded_plane_chart_geometry 0).1
  have hcx (z : 𝔼₂) : c z 0 = 0 := by
    have hm : c z ∈ Set.range (groundedPlaneChart 0) := ⟨z, rfl⟩
    rw [(grounded_plane_chart_geometry 0).2] at hm
    exact hm
  have hd (z : 𝔼₂) : 0 < dist (c z) source := by
    apply dist_pos.mpr
    intro he
    have hz := hcx z
    rw [he] at hz
    exact hy.ne' hz
  have hden (z : 𝔼₂) : 0 < 2 * Real.pi * dist (c z) source ^ 3 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos (hd z) _)
  have hg (z : 𝔼₂) : -(σ (c z) * planeTest (c z)) = g z := by
    have hs := grounded_plane_image_surface_charge 0 1 (hcx z) hy
    change σ (c z) = _ at hs
    rw [hs]
    have hs0 : source 0 = 1 := by simp [source]
    dsimp only [g]
    rw [hs0]
    ring
  have hpair := grounded_plane_zero_extension_pairing 0 1 source hy planeTest
  have hInt : Integrable (fun x => σ x * planeTest x) (groundedPlaneArea 0) := hpair.2.1
  have hEmb := hc.isClosedEmbedding.measurableEmbedding
  have hIntg : Integrable g := by
    have hi := (hEmb.integrable_map_iff (g := fun x => σ x * planeTest x)).1 hInt
    apply hi.neg.congr
    filter_upwards with z
    exact hg z
  have hgCont : Continuous g := (planeTest.continuous.comp hc.continuous).div
    (continuous_const.mul ((hc.continuous.dist continuous_const).pow 3)) (fun z => (hden z).ne')
  have hgN : 0 ≤ g := fun z => div_nonneg planeBump.nonneg (hden z).le
  have hg0 : g 0 ≠ 0 := by
    have hC0 : c 0 = (0 : 𝔼) := by
      ext j
      refine Fin.succAboveCases (0 : Fin 3) ?_ (fun k => ?_) j
      · exact hcx 0
      · simp [c, groundedPlaneChart, PiLp.toLp_apply]
    have hB0 : planeTest (c 0) = 1 := by
      rw [hC0]
      exact planeBump.one_of_mem_closedBall (by simp [planeBump])
    exact (div_pos (by rw [hB0]; exact one_pos) (hden 0)).ne'
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hgCont hIntg hgN hg0
  have hcharge : 0 < -(∫ x, σ x * planeTest x ∂groundedPlaneArea 0) := by
    rw [groundedPlaneArea, hEmb.integral_map, ← integral_neg]
    simpa only [hg] using hpos
  rw [hpair.2.2, hzero, mul_zero, zero_sub]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos)
    (neg_pos.mp hcharge))

end Coelestis.Electromagnetism
