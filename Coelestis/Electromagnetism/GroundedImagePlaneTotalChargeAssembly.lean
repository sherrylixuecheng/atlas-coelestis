import Coelestis.Electromagnetism.GroundedImageSurfaceChargeAssembly
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# EL-18 · Total induced charge on a grounded plane

The plane has unit normal pointing into the positive coordinate half-space. Its
area measure is native Euclidean two-dimensional volume transported by the
coordinate insertion isometry. In the Gaussian convention the actual image
potential gives a signed surface density with total charge `-q` for any signed
source charge `q` at positive height. The result concerns the entire infinite
plane. The proof translates the tangential projection of the source to the
origin and integrates the radial density using the Euclidean area element.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

/-- The canonical plane chart inserts zero in the normal coordinate. -/
noncomputable def groundedPlaneChart (i : Fin 3) (z : 𝔼₂) : 𝔼 :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0 (WithLp.ofLp z))

/-- Euclidean area on the grounded plane, as a measure on the ambient space. -/
noncomputable def groundedPlaneArea (i : Fin 3) : Measure 𝔼 :=
  Measure.map (groundedPlaneChart i) (volume : Measure 𝔼₂)

private noncomputable def tangentCoordinates (i : Fin 3) (y : 𝔼) : 𝔼₂ :=
  WithLp.toLp 2 (Fin.removeNth (α := fun _ => ℝ) i (WithLp.ofLp y))

private theorem chart_normal_coord (i : Fin 3) (z : 𝔼₂) :
    groundedPlaneChart i z i = 0 := by
  simp [groundedPlaneChart, PiLp.toLp_apply]

private theorem chart_tangent_coord (i : Fin 3) (z : 𝔼₂) (j : Fin 2) :
    groundedPlaneChart i z (i.succAbove j) = z j := by
  simp [groundedPlaneChart, PiLp.toLp_apply]

private theorem tangentCoordinates_apply (i : Fin 3) (y : 𝔼) (j : Fin 2) :
    tangentCoordinates i y j = y (i.succAbove j) := rfl

private theorem chart_dist_sq (i : Fin 3) (z : 𝔼₂) (y : 𝔼) :
    dist (groundedPlaneChart i z) y ^ 2 = (y i) ^ 2 + ‖z - tangentCoordinates i y‖ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succAbove (fun k => ((groundedPlaneChart i z - y) k) ^ 2) i]
  simp only [PiLp.sub_apply, chart_normal_coord, chart_tangent_coord,
    tangentCoordinates_apply, zero_sub, neg_sq]

/-- The chart preserves distances and covers precisely the grounded plane. -/
theorem grounded_plane_chart_geometry (i : Fin 3) :
    Isometry (groundedPlaneChart i) ∧ Set.range (groundedPlaneChart i) = {x | x i = 0} := by
  constructor
  · apply Isometry.of_dist_eq
    intro z w
    have ht : tangentCoordinates i (groundedPlaneChart i w) = w := by
      ext j
      exact (tangentCoordinates_apply i (groundedPlaneChart i w) j).trans
        (chart_tangent_coord i w j)
    have hs := chart_dist_sq i z (groundedPlaneChart i w)
    rw [chart_normal_coord, ht, ← dist_eq_norm] at hs
    have hp : (0 : ℝ) ≤ dist (groundedPlaneChart i z) (groundedPlaneChart i w) := dist_nonneg
    have hq : (0 : ℝ) ≤ dist z w := dist_nonneg
    exact (sq_eq_sq₀ hp hq).1 (by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hs)
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact chart_normal_coord i z
    · intro hy
      change y i = 0 at hy
      refine ⟨tangentCoordinates i y, ?_⟩
      change WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0
        (Fin.removeNth i (WithLp.ofLp y))) = y
      simp only [← hy, Fin.insertNth_self_removeNth, WithLp.toLp_ofLp]

private theorem radial_primitive_integral {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun r : ℝ => r * (√(h ^ 2 + r ^ 2) ^ 3)⁻¹) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r * (√(h ^ 2 + r ^ 2) ^ 3)⁻¹) = h⁻¹ := by
  let g : ℝ → ℝ := fun r => -(√(h ^ 2 + r ^ 2))⁻¹
  let f : ℝ → ℝ := fun r => r * (√(h ^ 2 + r ^ 2) ^ 3)⁻¹
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (f r) r := by
    intro r _
    have hp : 0 < h ^ 2 + r ^ 2 := by positivity
    have hs : 0 < √(h ^ 2 + r ^ 2) := Real.sqrt_pos.2 hp
    have hpoly : HasDerivAt (fun s : ℝ => h ^ 2 + s ^ 2) (2 * r) r := by
      convert ((hasDerivAt_id r).pow 2).const_add (h ^ 2) using 1 <;> simp
    have hdroot := ((hpoly.sqrt hp.ne').inv hs.ne').neg
    have heq : -(-(2 * r / (2 * √(h ^ 2 + r ^ 2))) / √(h ^ 2 + r ^ 2) ^ 2) =
        f r := by
      dsimp [f]
      field_simp [hs.ne'] <;> ring
    rw [heq] at hdroot
    exact hdroot
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r := by
    intro r hr
    have hr0 : 0 ≤ r := (Set.mem_Ioi.mp hr).le
    dsimp [f]
    positivity
  have hroot : Tendsto (fun r : ℝ => √(h ^ 2 + r ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (Real.le_sqrt hr (by positivity)).2 (by nlinarith [sq_nonneg h])
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g, Function.comp_apply, neg_zero] using (tendsto_inv_atTop_zero.comp hroot).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnonneg hg, ?_⟩
  change (∫ r in Ioi (0 : ℝ), f r) = h⁻¹
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnonneg hg]
  simp [g, Real.sqrt_sq hh.le]

private theorem plane_radial_integral {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : 𝔼₂ => (√(h ^ 2 + ‖z‖ ^ 2) ^ 3)⁻¹) ∧
      (∫ z : 𝔼₂, (√(h ^ 2 + ‖z‖ ^ 2) ^ 3)⁻¹) = 2 * Real.pi * h⁻¹ := by
  let f : ℝ → ℝ := fun r => (√(h ^ 2 + r ^ 2) ^ 3)⁻¹
  have hd : Module.finrank ℝ 𝔼₂ = 2 := finrank_euclideanSpace_fin
  have hvol : (volume : Measure 𝔼₂).real (ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal, Real.pi_nonneg]
  obtain ⟨hint, hvalue⟩ := radial_primitive_integral hh
  change Integrable (fun z : 𝔼₂ => f ‖z‖) ∧ (∫ z : 𝔼₂, f ‖z‖) = _
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure 𝔼₂) (f := f)).2
    simpa [hd, smul_eq_mul, f] using hint
  · rw [integral_fun_norm_addHaar (volume : Measure 𝔼₂) f, hd, hvol]
    simp only [Nat.reduceSub, pow_one, smul_eq_mul, f, hvalue, two_nsmul] <;> ring

/-- The actual plane surface charge is integrable and its signed total is `-q`. -/
theorem grounded_plane_image_total_surface_charge (i : Fin 3) (q : ℝ) (y : 𝔼)
    (hy : 0 < y i) :
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
    Integrable σ (groundedPlaneArea i) ∧ (∫ x, σ x ∂groundedPlaneArea i) = -q := by
  dsimp only
  let σ : 𝔼 → ℝ := fun x =>
    groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
  let k : 𝔼₂ → ℝ := fun z => (√((y i) ^ 2 + ‖z‖ ^ 2) ^ 3)⁻¹
  let a : ℝ := -(q * y i) / (2 * Real.pi)
  let v : 𝔼₂ := tangentCoordinates i y
  have hσ : σ ∘ groundedPlaneChart i = fun z => a * k (z - v) := by
    funext z
    have hdist : dist (groundedPlaneChart i z) y = √((y i) ^ 2 + ‖z - v‖ ^ 2) := by
      change dist (groundedPlaneChart i z) y = √((y i) ^ 2 + ‖z - tangentCoordinates i y‖ ^ 2)
      rw [← chart_dist_sq i z y, Real.sqrt_sq dist_nonneg]
    change groundedImageSurfaceCharge (groundedPlanePotential i q y) (groundedPlaneChart i z)
      (EuclideanSpace.single i 1) = a * k (z - v)
    rw [grounded_plane_image_surface_charge i q (chart_normal_coord i z) hy, hdist]
    dsimp [a, k]
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
  have hchart : MeasurableEmbedding (groundedPlaneChart i) :=
    (grounded_plane_chart_geometry i).1.isClosedEmbedding.measurableEmbedding
  obtain ⟨hint, hval⟩ := plane_radial_integral hy
  change Integrable σ (Measure.map (groundedPlaneChart i) (volume : Measure 𝔼₂)) ∧
    (∫ x, σ x ∂Measure.map (groundedPlaneChart i) (volume : Measure 𝔼₂)) = -q
  constructor
  · rw [hchart.integrable_map_iff, hσ]
    exact (hint.comp_sub_right v).const_mul a
  · rw [hchart.integral_map σ]
    change (∫ z : 𝔼₂, (σ ∘ groundedPlaneChart i) z) = -q
    rw [hσ, integral_const_mul, integral_sub_right_eq_self k v]
    change a * (∫ z : 𝔼₂, (√((y i) ^ 2 + ‖z‖ ^ 2) ^ 3)⁻¹) = -q
    rw [hval]
    dsimp [a]
    field_simp [hy.ne', Real.pi_ne_zero]
    <;> ring

end Coelestis.Electromagnetism
