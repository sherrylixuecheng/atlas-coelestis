import Coelestis.Elasticity.EshelbyEllipsoidExteriorCoordinate
import LiebThirring.Electrostatics.FaceMeasureDecay
import LiebThirring.Analysis.FundamentalSolutionIntegrability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# EA-14 · Continuity of the ellipsoid's Coulomb volume potential

The closed Euclidean ellipsoid with positive semiaxes is compact. The
Coulomb kernel integrated over its volume restriction near any point is
bounded by the full-space ball integral, whose radial integral is quadratic
in the radius. The part outside the unit ball is bounded by the total mass.
These estimates give continuity and a uniform finite bound for the potential.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric Set WithLp
open scoped ENNReal

namespace Coelestis.Elasticity

/-- The closed ellipsoid in Euclidean coordinates. -/
def eshelbyEllipsoidRegion (a : Fin 3 → ℝ) : Set Position :=
  {x | eshelbyConfocalLevel a (ofLp x) 0 ≤ 1}

/-- Positive semiaxes give a compact ellipsoid. -/
theorem isCompact_eshelby_ellipsoid_region (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    IsCompact (eshelbyEllipsoidRegion a) := by
  have hLevel : Continuous fun x : Position => eshelbyConfocalLevel a (ofLp x) 0 := by
    unfold eshelbyConfocalLevel
    refine continuous_finsetSum _ fun i _ => ?_
    have hi : Continuous (fun x : Position => ofLp x i) :=
      (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (hi.pow 2).div_const _
  refine isCompact_of_isClosed_isBounded (isClosed_le hLevel continuous_const) ?_
  refine (isBounded_closedBall (x := 0) (r := Real.sqrt (∑ i, a i ^ 2))).subset ?_
  intro x hx
  change (∑ i, (ofLp x i) ^ 2 / (a i ^ 2 + 0)) ≤ 1 at hx
  have hCoord (i : Fin 3) : (ofLp x i) ^ 2 ≤ a i ^ 2 := by
    have hTerm := (Finset.single_le_sum (f := fun j => (ofLp x j) ^ 2 / (a j ^ 2 + 0))
      (fun j _ => div_nonneg (sq_nonneg _) (by positivity)) (Finset.mem_univ i)).trans hx
    rw [add_zero] at hTerm
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos (ha i))).mp hTerm
  have hNorm : ‖x‖ ^ 2 ≤ ∑ i, a i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_le_sum fun i _ => hCoord i
  rw [mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le hNorm

private theorem integral_inv_norm_ball (x : Position) (r : ℝ) (hr : 0 < r) :
    (∫ y in ball x r, ‖y - x‖⁻¹) =
      3 * (volume : Measure Position).real (ball 0 1) * r ^ 2 / 2 := by
  have hPre : (fun y : Position => y - x) ⁻¹' ball 0 r = ball x r := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
  rw [← hPre, (measurePreserving_sub_right (volume : Measure Position) x).setIntegral_preimage_emb
    (Homeomorph.subRight x).measurableEmbedding (fun y => ‖y‖⁻¹)]
  rw [← integral_indicator measurableSet_ball]
  let f : ℝ → ℝ := (Iio r).indicator fun t => t⁻¹
  have hRadial (y : Position) : (ball 0 r).indicator (fun z : Position => ‖z‖⁻¹) y = f ‖y‖ := by
    by_cases hy : ‖y‖ < r <;> simp [f, mem_ball, dist_zero_right, hy]
  simp_rw [hRadial]
  rw [integral_fun_norm_addHaar]
  simp only [Position, finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  have hRadialIntegral : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = r ^ 2 / 2 := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), (Iio r).indicator id t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        by_cases htr : t ∈ Iio r
        · simp only [f, indicator_of_mem htr, id_eq]
          field_simp [(mem_Ioi.mp ht).ne']
        · simp [f, indicator_of_notMem htr]
      _ = ∫ t in Ioo (0 : ℝ) r, t := by
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          inter_comm, Ioi_inter_Iio]
        simp only [id_eq]
      _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_id]
        simp
  rw [hRadialIntegral]
  ring

/-- The local Coulomb integral of the ellipsoid's volume is bounded by the radial ball integral. -/
theorem eshelby_ellipsoid_coulomb_near_field (a : Fin 3 → ℝ)
    (x : Position) (r : ℝ) (hr : 0 < r) :
    (∫⁻ y in ball x r, coulombKernel x y ∂volume.restrict (eshelbyEllipsoidRegion a)) ≤
      ENNReal.ofReal (3 * (volume : Measure Position).real (ball 0 1) * r ^ 2 / 2) := by
  calc
    _ ≤ ∫⁻ y in ball x r, coulombKernel x y ∂(volume : Measure Position) :=
      lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl
    _ = ENNReal.ofReal (∫ y in ball x r, ‖y - x‖⁻¹) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_norm_sub_ball x r)
        (Filter.Eventually.of_forall fun y => inv_nonneg.mpr (norm_nonneg (y - x)))]
      apply lintegral_congr_ae
      filter_upwards [(volume.restrict (ball x r)).ae_ne x] with y hy
      change (ENNReal.ofReal ‖x - y‖)⁻¹ = ENNReal.ofReal (‖y - x‖⁻¹)
      rw [norm_sub_rev x y, ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))]
    _ = _ := congrArg ENNReal.ofReal (integral_inv_norm_ball x r hr)

/-- The ellipsoid volume potential is continuous and has a uniform finite upper bound. -/
theorem eshelby_ellipsoid_coulomb_volume_regular (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    let β := volume.restrict (eshelbyEllipsoidRegion a)
    Continuous (fun x => (coulombPotential β x).toReal) ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x, coulombPotential β x ≤ C := by
  let β := volume.restrict (eshelbyEllipsoidRegion a)
  let D : ℝ := 3 * (volume : Measure Position).real (ball 0 1) / 2
  let C : ℝ := D + β.real univ
  have : IsFiniteMeasure β :=
    isFiniteMeasure_restrict.mpr (isCompact_eshelby_ellipsoid_region a ha).measure_ne_top
  have hD : 0 ≤ D := by unfold D; positivity
  have hMass : 0 ≤ β.real univ := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := add_nonneg hD hMass
  have hNear (x : Position) (r : ℝ) (hr : 0 < r) :
      (∫⁻ y in ball x r, coulombKernel x y ∂β) ≤ ENNReal.ofReal (D * r ^ 2) := by
    convert eshelby_ellipsoid_coulomb_near_field a x r hr using 2
    unfold D
    ring
  have hBound (x : Position) : coulombPotential β x ≤ ENNReal.ofReal C := by
    unfold C
    rw [ENNReal.ofReal_add hD hMass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top β _)]
    unfold coulombPotential
    rw [← lintegral_add_compl _ (s := ball x 1) measurableSet_ball]
    apply add_le_add
    · simpa only [one_pow, mul_one] using hNear x 1 zero_lt_one
    · simpa only [div_one, ENNReal.ofReal_one, one_mul] using
        lintegral_coulombKernel_compl_ball_le β x zero_lt_one
  have hLocal (x : Position) (r : ℝ) (hr : 0 < r) :
      (∫⁻ y in ball x r, coulombKernel x y ∂β) ≤ ENNReal.ofReal (C * r) := by
    by_cases hSmall : r ≤ 1
    · refine (hNear x r hr).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        D * r ^ 2 ≤ D * r := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hSmall) hD
        _ ≤ C * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hMass) hr.le
    · calc
        _ ≤ coulombPotential β x := lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ENNReal.ofReal C := hBound x
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC (le_of_not_ge hSmall))
  exact ⟨continuous_toReal_coulombPotential_of_local_bound β C hC hLocal,
    ENNReal.ofReal C, ENNReal.ofReal_ne_top, hBound⟩

end Coelestis.Elasticity
