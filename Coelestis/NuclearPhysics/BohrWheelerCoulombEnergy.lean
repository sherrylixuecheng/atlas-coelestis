import Coelestis.AMOPhysics.HeliumElectronRepulsion

/-!
# NP-16 · Coulomb self-energy of the uniformly charged sphere

NP-16 (`NuclearPhysics.BohrWheelerQuadrupole`) takes the quadratic energy change of a liquid
drop in one quadrupole mode, `(2/5 E_S − 1/5 E_C) α²`, as input; `BohrWheelerSurfaceArea` derives
the surface coefficient `2/5`. This module derives the reference value of the Coulomb half,
the self-energy `E_C` of the undeformed drop, from Newton's shell theorem (AM-56,
`newton_shell_theorem`).

**Setting.** Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure, Gaussian units and unit
charge density; a density `ρ` multiplies every energy by `ρ²`. For a measurable region `D`,
`coulombSelfEnergy D = ½ ∫_D ∫_D 1/|x − y| dy dx` (iterated Bochner integral). The drop of
radius `R > 0` is `Metric.ball 0 R`.

* `uniformBall_potential_inside`: for `|x| < R`, `∫_{|y|<R} dy/|x − y| = 2π(R² − |x|²/3)`;
* `uniformBall_potential_outside`: for `|x| ≥ R`, it is `(4πR³/3)/|x|` (the charge acts as a
  point charge at the centre);
* `coulombSelfEnergy_ball`: `E_C = 16π²R⁵/15`;
* `coulombSelfEnergy_ball_charge`: in terms of the charge `Q = 4πR³/3`, `E_C = (3/5) Q²/R`.

**Proof sketch.** The indicator of the ball is a radial profile, so the shell theorem gives the
potential as `4π ∫₀^R r²/max(|x|, r) dr`; inside, split at `r = |x|`. The energy is a radial
integral of the inside potential, `½ · 4π ∫₀^R r² · 2π(R² − r²/3) dr`.

**Not covered.** The second-order Coulomb coefficient `−(1/5) E_C` of the volume-preserving
quadrupole deformation (stated in `BohrWheelerCoulombCoefficient`, proof owed); the joint
product-measure form of the double integral; diffuse surfaces, exchange and finite-size
corrections.

Catalogue: NP-16 (Coulomb half, reference energy). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Set Real Coelestis.AMOPhysics
open scoped ENNReal

/-- Coulomb self-energy `½ ∫_D ∫_D 1/|x − y| dy dx` of a region `D` of unit charge density
(Gaussian units). -/
noncomputable def coulombSelfEnergy (D : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  1 / 2 * ∫ x in D, ∫ y in D, 1 / ‖x - y‖

private theorem cse_polar (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * π * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  rw [integral_fun_norm_addHaar volume f]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hdim, hball]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-- The ball potential as a radial integral. -/
private theorem cse_potential (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ =
      4 * π * ∫ r in Ioo 0 R, r ^ 2 / max ‖x‖ r := by
  set s := ‖x‖ with hs
  set f : ℝ → ℝ := (Iio R).indicator fun _ => 1 with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => by
    simp only [hf]; exact indicator_nonneg (fun _ _ => zero_le_one) r
  have hfm : Measurable f := measurable_const.indicator measurableSet_Iio
  have hind : ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ = ∫ y, f ‖y‖ / ‖x - y‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    funext y
    by_cases hy : ‖y‖ < R
    · have hy' : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := mem_ball_zero_iff.2 hy
      simp [hf, hy, hy']
    · have hy' : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
        fun h => hy (mem_ball_zero_iff.1 h)
      simp [hf, hy, hy']
  rw [hind, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => div_nonneg (hf0 _) (norm_nonneg _))
    (Measurable.aestronglyMeasurable (by fun_prop)), newton_shell_theorem f hfm hf0 x]
  have hl : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * f r / max s r) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ 2 / max s r) := by
    have heq : (fun r => ENNReal.ofReal (r ^ 2 * f r / max s r)) =
        (Iio R).indicator fun r => ENNReal.ofReal (r ^ 2 / max s r) := by
      funext r
      by_cases hr : r < R
      · simp [hf, hr]
      · simp [hf, hr]
    rw [heq, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi]
  have hint : IntegrableOn (fun r : ℝ => r ^ 2 / max s r) (Ioo 0 R) := by
    refine Integrable.mono' (integrableOn_const (C := R) (hs := measure_Ioo_lt_top.ne))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    have hmax : r ≤ max s r := le_max_right s r
    have hmpos : 0 < max s r := lt_of_lt_of_le hr0 hmax
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hmpos]
    nlinarith [hr.2]
  have hnn : 0 ≤ ∫ r in Ioo 0 R, r ^ 2 / max s r :=
    setIntegral_nonneg measurableSet_Ioo fun r hr => by
      have := le_max_right s r; have := hr.1; positivity
  rw [hl, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => by
      have := le_max_right s r; have := hr.1; positivity)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hnn]

/-- **Potential inside a uniformly charged ball.** For `R > 0` and `|x| < R`,
`∫_{|y|<R} dy / |x − y| = 2π (R² − |x|²/3)`. -/
theorem uniformBall_potential_inside (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ < R) :
    ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ = 2 * π * (R ^ 2 - ‖x‖ ^ 2 / 3) := by
  rw [cse_potential R hR x]
  set s := ‖x‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg x
  have hint : IntegrableOn (fun r : ℝ => r ^ 2 / max s r) (Ioo 0 R) := by
    refine Integrable.mono' (integrableOn_const (C := R) (hs := measure_Ioo_lt_top.ne))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    have hmax : r ≤ max s r := le_max_right s r
    have hmpos : 0 < max s r := lt_of_lt_of_le hr0 hmax
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hmpos]
    nlinarith [hr.2]
  rw [← Ioc_union_Ioo_eq_Ioo hs0 hx] at hint ⊢
  rw [setIntegral_union (Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1])
    measurableSet_Ioo (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)]
  have h1 : ∫ r in Ioc 0 s, r ^ 2 / max s r = s ^ 2 / 3 := by
    have hc : ∫ r in Ioc 0 s, r ^ 2 / max s r = ∫ r in Ioc 0 s, r ^ 2 / s :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [max_eq_left hr.2]
    rw [hc, integral_div, ← intervalIntegral.integral_of_le hs0, integral_pow]
    rcases eq_or_ne s 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  have h2 : ∫ r in Ioo s R, r ^ 2 / max s r = (R ^ 2 - s ^ 2) / 2 := by
    have hc : ∫ r in Ioo s R, r ^ 2 / max s r = ∫ r in Ioo s R, r :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr => by
        have hr0 : 0 < r := lt_of_le_of_lt hs0 hr.1
        rw [max_eq_right hr.1.le]
        field_simp
    rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le, integral_id]
  rw [h1, h2]
  ring

/-- **Potential outside a uniformly charged ball.** For `R > 0` and `|x| ≥ R`,
`∫_{|y|<R} dy / |x − y| = (4πR³/3) / |x|`. -/
theorem uniformBall_potential_outside (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3))
    (hx : R ≤ ‖x‖) :
    ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ = 4 * π * R ^ 3 / 3 / ‖x‖ := by
  rw [cse_potential R hR x]
  set s := ‖x‖ with hs
  have hs0 : 0 < s := lt_of_lt_of_le hR hx
  have hc : ∫ r in Ioo 0 R, r ^ 2 / max s r = ∫ r in Ioo 0 R, r ^ 2 / s :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [max_eq_left (hr.2.le.trans hx)]
  rw [hc, integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_pow]
  field_simp
  ring

/-- **Coulomb self-energy of the uniformly charged sphere.** For `R > 0`,
`½ ∫_{|x|<R} ∫_{|y|<R} dy dx / |x − y| = 16π²R⁵/15`. -/
theorem coulombSelfEnergy_ball (R : ℝ) (hR : 0 < R) :
    coulombSelfEnergy (Metric.ball 0 R) = 16 * π ^ 2 / 15 * R ^ 5 := by
  unfold coulombSelfEnergy
  have hin : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, 2 * π * (R ^ 2 - ‖x‖ ^ 2 / 3) :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx =>
      uniformBall_potential_inside R hR x (mem_ball_zero_iff.1 hx)
  set g : ℝ → ℝ := (Iio R).indicator fun r => 2 * π * (R ^ 2 - r ^ 2 / 3) with hg
  have hrad : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      2 * π * (R ^ 2 - ‖x‖ ^ 2 / 3) = ∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    funext x
    by_cases hx : ‖x‖ < R
    · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := mem_ball_zero_iff.2 hx
      simp [hg, hx, hx']
    · have hx' : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
        fun h => hx (mem_ball_zero_iff.1 h)
      simp [hg, hx, hx']
  rw [hin, hrad, cse_polar g]
  have hcut : ∫ y in Ioi (0 : ℝ), y ^ 2 * g y =
      ∫ y in Ioi (0 : ℝ), (Iio R).indicator (fun r => r ^ 2 * (2 * π * (R ^ 2 - r ^ 2 / 3))) y := by
    congr 1
    funext y
    by_cases hy : y < R
    · simp [hg, hy]
    · simp [hg, hy]
  rw [hcut, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hderiv : ∀ r ∈ uIcc 0 R, HasDerivAt
      (fun t : ℝ => 2 * π * (R ^ 2 * t ^ 3 / 3 - t ^ 5 / 15))
      (r ^ 2 * (2 * π * (R ^ 2 - r ^ 2 / 3))) r := by
    intro r _
    have h3 := (hasDerivAt_pow 3 r).const_mul (R ^ 2 / 3)
    have h5 := (hasDerivAt_pow 5 r).div_const 15
    have := (h3.sub h5).const_mul (2 * π)
    convert this using 1
    · funext t; simp only [Pi.sub_apply]; ring
    · push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r : ℝ => r ^ 2 * (2 * π * (R ^ 2 - r ^ 2 / 3))).intervalIntegrable
      _ _)]
  ring

/-- **The liquid-drop Coulomb energy `(3/5) Q²/R`.** With total charge `Q = 4πR³/3` (unit
density), `coulombSelfEnergy (ball 0 R) = (3/5) Q²/R`. -/
theorem coulombSelfEnergy_ball_charge (R : ℝ) (hR : 0 < R) :
    coulombSelfEnergy (Metric.ball 0 R) = 3 / 5 * (4 * π / 3 * R ^ 3) ^ 2 / R := by
  rw [coulombSelfEnergy_ball R hR]
  field_simp
  ring

end Coelestis.NuclearPhysics
