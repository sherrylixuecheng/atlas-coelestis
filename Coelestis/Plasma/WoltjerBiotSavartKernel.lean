import Coelestis.Electromagnetism.BiotSavart
import Coelestis.Electromagnetism.LienardPower
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Physlib.SpaceAndTime.Space.Integrals.Basic

/-!
# PL-12 · The singular part of the bounded-domain Biot–Savart kernel

At unit permeability the kernel is dominated by the inverse square of
distance times the source-vector norm and `1/(4π)`. Its scalar
majorant has mass `4πr` in a radius-`r` ball, by the 3-dimensional
radial integration formula. Swapping source and target while reversing
the displacement preserves the kernel's bilinear pairing.

These are inputs to the bounded-domain operator bound, diagonal cutoff,
and symmetry argument. Reference: Cantarella, DeTurck and Gluck,
J. Math. Phys. 42, 876–905 (2001), §VII, doi:10.1063/1.1329659.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Metric Set Space
open scoped RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Vector" => (EuclideanSpace ℝ (Fin 3))

/-- A norm majorant for the integral kernel, including its totalized value at zero. -/
theorem woltjer_biotSavart_kernel_norm_le (v : Vector) (z : Point) :
    ‖Coelestis.Electromagnetism.biotSavartKernel 1 v z‖ ≤
      (1 / (4 * Real.pi)) * ‖v‖ * (‖z‖ ^ 2)⁻¹ := by
  let w := Space.basis.repr z
  have hw : w.ofLp = z.val := by
    funext i
    exact Space.basis_repr_apply z i
  have hCross : ‖(WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp) : Vector)‖ ≤ ‖v‖ * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [Coelestis.Electromagnetism.norm_cross_sq, mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  have hWNorm : ‖w‖ = ‖z‖ := Space.basis.repr.norm_map z
  by_cases hz : z = 0
  · simp [hz, Coelestis.Electromagnetism.biotSavartKernel]
  have hpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hScale : 0 ≤ (1 / (4 * Real.pi)) * (‖z‖ ^ 3)⁻¹ := by positivity
  rw [Coelestis.Electromagnetism.biotSavartKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hScale, ← hw]
  calc
    _ ≤ ((1 / (4 * Real.pi)) * (‖z‖ ^ 3)⁻¹) * (‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left hCross hScale
    _ = _ := by
      rw [hWNorm]
      field_simp [hpos, Real.pi_ne_zero] <;> ring

private theorem inverse_square_ball_mass_zero (r : ℝ) (hr : 0 ≤ r) :
    (∫ z in ball (0 : Point) r, (‖z‖ ^ 2)⁻¹) = 4 * Real.pi * r := by
  let f : ℝ → ℝ := (Iio r).indicator (fun t => (t ^ 2)⁻¹)
  have hRad : (∫ z in ball (0 : Point) r, (‖z‖ ^ 2)⁻¹) = ∫ z : Point, f ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : ‖z‖ < r <;> simp [f, hz, mem_ball_zero_iff]
  have hOne : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = r := by
    have hIntegrand (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        t ^ 2 * f t = (Iio r).indicator (fun _ => (1 : ℝ)) t := by
      by_cases htr : t < r
      · have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
        simp [f, htr, ht0]
      · simp [f, htr]
    rw [setIntegral_congr_fun measurableSet_Ioi hIntegrand,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
      Real.volume_real_Ioo_of_le hr]
    simp
  rw [hRad, integral_fun_norm_addHaar (volume : Measure Point) f, Space.finrank_eq_dim]
  simp only [Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hOne,
    Space.volume_metricBall_three_real]
  ring

/-- The inverse-square singularity has exactly linear mass in a three-dimensional ball. -/
theorem woltjer_inverse_square_ball_mass (x : Point) (r : ℝ) (hr : 0 ≤ r) :
    (∫ z in ball x r, (‖x - z‖ ^ 2)⁻¹) = 4 * Real.pi * r := by
  let e : Point ≃ₜ Point := Homeomorph.addRight (-x)
  have hPres : MeasurePreserving (e : Point → Point) volume volume :=
    measurePreserving_add_right (volume : Measure Point) (-x)
  have hPre : e ⁻¹' ball (0 : Point) r = ball x r := by
    ext z
    change z + -x ∈ ball (0 : Point) r ↔ z ∈ ball x r
    rw [mem_ball_zero_iff, mem_ball, Space.dist_eq_norm, sub_eq_add_neg]
  calc
    _ = ∫ z in e ⁻¹' ball (0 : Point) r, (‖e z‖ ^ 2)⁻¹ := by
      rw [hPre]
      apply setIntegral_congr_fun measurableSet_ball
      intro z _
      change (‖x - z‖ ^ 2)⁻¹ = (‖z + -x‖ ^ 2)⁻¹
      rw [norm_sub_rev, sub_eq_add_neg]
    _ = ∫ z in ball (0 : Point) r, (‖z‖ ^ 2)⁻¹ := by
      exact hPres.setIntegral_preimage_emb e.measurableEmbedding
        (fun z : Point => (‖z‖ ^ 2)⁻¹) (ball (0 : Point) r)
    _ = _ := inverse_square_ball_mass_zero r hr

/-- The normalized inverse-square majorant has uniform row mass at most
`r` on any part of a radius-`r` ball. The same bound holds for columns
because the norm of the displacement is symmetric. -/
theorem woltjer_biotSavart_cutoff_mass (x : Point) (r : ℝ) (hr : 0 ≤ r)
    (Ω : Set Point) :
    IntegrableOn (fun z => (1 / (4 * Real.pi)) * (‖x - z‖ ^ 2)⁻¹) (Ω ∩ ball x r) ∧
      (∫ z in Ω ∩ ball x r, (1 / (4 * Real.pi)) * (‖x - z‖ ^ 2)⁻¹) ≤ r := by
  let e : Point ≃ₜ Point := Homeomorph.addRight (-x)
  have hPres : MeasurePreserving (e : Point → Point) volume volume :=
    measurePreserving_add_right (volume : Measure Point) (-x)
  have hPre : e ⁻¹' ball (0 : Point) r = ball x r := by
    ext z
    change z + -x ∈ ball (0 : Point) r ↔ z ∈ ball x r
    rw [mem_ball_zero_iff, mem_ball, Space.dist_eq_norm, sub_eq_add_neg]
  let w : Point → ℝ := fun z => (‖z‖ ^ 2)⁻¹
  have hLocal : LocallyIntegrable w (volume : Measure Point) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2) ?_ ?_ ?_ ?_
    · rw [Space.finrank_eq_dim]
      norm_num
    · rw [Space.finrank_eq_dim]
      norm_num
    · filter_upwards with z
      simp [w, Real.rpow_neg (norm_nonneg z), Real.rpow_two]
    · exact ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  have hCentered : IntegrableOn w (ball (0 : Point) r) :=
    (hLocal.integrableOn_isCompact (isCompact_closedBall (0 : Point) r)).mono_set ball_subset_closedBall
  have hTranslated := (hPres.integrableOn_comp_preimage e.measurableEmbedding).2 hCentered
  rw [hPre] at hTranslated
  have hInt : IntegrableOn (fun z => (‖x - z‖ ^ 2)⁻¹) (ball x r) := by
    refine hTranslated.congr_fun (fun z _ => ?_) measurableSet_ball
    change (‖z + -x‖ ^ 2)⁻¹ = (‖x - z‖ ^ 2)⁻¹
    rw [← sub_eq_add_neg, norm_sub_rev]
  have hBound := setIntegral_mono_set hInt
    (Filter.Eventually.of_forall fun z => inv_nonneg.mpr (sq_nonneg ‖x - z‖))
    (Filter.Eventually.of_forall fun z (hz : z ∈ Ω ∩ ball x r) => hz.2)
  refine ⟨(hInt.mono_set inter_subset_right).const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ (1 / (4 * Real.pi)) * (4 * Real.pi * r) := by
      rw [← woltjer_inverse_square_ball_mass x r hr]
      exact mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = r := by field_simp [Real.pi_ne_zero]

/-- Source-target reciprocity for the Biot–Savart kernel. -/
theorem woltjer_biotSavart_kernel_reciprocity (u v : Vector) (z : Point) :
    ⟪u, Coelestis.Electromagnetism.biotSavartKernel 1 v z⟫ =
      ⟪Coelestis.Electromagnetism.biotSavartKernel 1 u (-z), v⟫ := by
  simp only [Coelestis.Electromagnetism.biotSavartKernel, norm_neg,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply] <;> ring

end Coelestis.Plasma
