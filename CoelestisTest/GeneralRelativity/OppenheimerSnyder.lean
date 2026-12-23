import Coelestis.GeneralRelativity.OppenheimerSnyder

/-!
# Tests for GR-26 · Oppenheimer–Snyder collapse

Test configuration: `aₘ = 2`, boundary at isotropic radius `r_c = 1`.

* **Known answers.** `sin χ₀ = 4/5`, `cos χ₀ = 3/5` (a 3-4-5 triangle), `M = (aₘ/2) sin³χ₀ = 64/125`,
  `R₀ = 8/5 > 2M = 128/125`, `τ_c = π`, and the closed form `(π/2)√(R₀³/(2M)) = (π/2)√4 = π`;
  at `η = π/2` the cycloid gives `a = 1`; the initial density is `ρ(0) = 3/(32π)`.
* **Non-vacuity of the exterior hypotheses.** On `J = (0, τ_H)` (before the horizon crossing) the
  integral `T(τ) = ∫_{τ_H/2}^τ cos χ₀ / (1 − 2M/R)` is a Schwarzschild time function, so every
  hypothesis of the exterior and junction theorems holds together; the junction conditions are then
  instantiated for it.
* **Negative test.** An exterior Schwarzschild mass `M′ = 2M` cannot be matched at `τ = 0`: no time
  function satisfies both the normalization and the `θθ` junction condition.
-/

open Real Filter Topology Lightlike Lightlike.Cosmology

noncomputable section

namespace Coelestis.GeneralRelativity.Test.OppenheimerSnyder

open Coelestis.GeneralRelativity

private theorem sinChi_one : osSinChi 1 = 4 / 5 := by norm_num [osSinChi]

private theorem cosChi_one : osCosChi 1 = 3 / 5 := by norm_num [osCosChi]

private theorem mass_known : osMass 2 1 = 64 / 125 := by norm_num [osMass, osSinChi]

private theorem radius0_known : osRadius 2 1 0 = 8 / 5 := by
  rw [osRadius, (os_initial_rest (by norm_num : (0 : ℝ) < 2)).1, sinChi_one]; norm_num

private theorem sphere_spatial_metric_known (i j : Fin 3) :
    flrwMetric (osScale 2) 1 ![0, 1, 0, 0] i.succ j.succ =
      (64 / 25 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hx : spatialNormSq (![0, 1, 0, 0] : Fin 4 → ℝ) = (1 : ℝ) ^ 2 := by
    norm_num [spatialNormSq, Fin.sum_univ_succ]
  rw [os_sphere_areal (by norm_num : (1 : ℝ) ≠ 0) hx i j]
  norm_num [radius0_known]

private theorem starts_outside_horizon : 2 * osMass 2 1 < osRadius 2 1 0 := by
  rw [mass_known, radius0_known]; norm_num

private theorem collapseTime_known : osCollapseTime 2 = π := by unfold osCollapseTime; ring

private theorem collapseTime_closedForm :
    π / 2 * √(osRadius 2 1 0 ^ 3 / (2 * osMass 2 1)) = π := by
  rw [mass_known, radius0_known]
  have : ((8 : ℝ) / 5) ^ 3 / (2 * (64 / 125)) = 2 ^ 2 := by norm_num
  rw [this, sqrt_sq (by norm_num)]; ring

private theorem cycloid_quarter : osScale 2 (2 / 2 * (π / 2 + sin (π / 2))) = 1 := by
  rw [(os_cycloid (by norm_num : (2 : ℝ) ≠ 0) (π / 2)).2]; simp

private theorem density_initial : osDensity 2 0 = 3 / (32 * π) := by
  rw [osDensity, (os_initial_rest (by norm_num : (0 : ℝ) < 2)).1]; ring

/-- The exterior hypotheses hold together: a horizon-free open set of proper times and a
Schwarzschild time function on it. -/
private theorem exterior_hypotheses_satisfiable :
    ∃ (J : Set ℝ) (T : ℝ → ℝ), J.Nonempty ∧ IsOpen J ∧ J ⊆ osInterval 2 ∧
      (∀ τ ∈ J, osRadius 2 1 τ ≠ 2 * osMass 2 1) ∧
      ∀ τ ∈ J, HasDerivAt T (osCosChi 1 / (1 - 2 * osMass 2 1 / osRadius 2 1 τ)) τ := by
  obtain ⟨τH, hτH, -, hbefore, -⟩ :=
    os_horizon_crossing (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)
  have hτc : osCollapseTime 2 = π := collapseTime_known
  rw [hτc] at hτH
  set J := Set.Ioo 0 τH
  have hJI : J ⊆ osInterval 2 := fun τ hτ =>
    ⟨by linarith [hτ.1, pi_pos], by have := hτ.2; have := hτH.2; linarith⟩
  have hgt : ∀ τ ∈ J, 2 * osMass 2 1 < osRadius 2 1 τ := fun τ hτ => hbefore τ ⟨hτ.1.le, hτ.2⟩
  set f : ℝ → ℝ := fun τ => osCosChi 1 / (1 - 2 * osMass 2 1 / osRadius 2 1 τ)
  have hM : 0 < osMass 2 1 := by rw [mass_known]; norm_num
  have hpos : ∀ τ ∈ J, 0 < osRadius 2 1 τ := fun τ hτ => by linarith [hgt τ hτ]
  have hden : ∀ τ ∈ J, 1 - 2 * osMass 2 1 / osRadius 2 1 τ ≠ 0 := fun τ hτ => by
    have := hpos τ hτ
    rw [one_sub_div this.ne']
    exact div_ne_zero (by linarith [hgt τ hτ]) this.ne'
  have hcont : ContinuousOn f J := by
    have hR := (osRadius_continuous 2 1).continuousOn (s := J)
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_const.div hR ?_)) hden
    exact fun τ hτ => (hpos τ hτ).ne'
  have hJo : IsOpen J := isOpen_Ioo
  have hmid : τH / 2 ∈ J := ⟨by linarith [hτH.1], by linarith [hτH.1]⟩
  refine ⟨J, fun τ => ∫ s in (τH / 2)..τ, f s, ⟨_, hmid⟩, hJo, hJI,
    fun τ hτ => (hgt τ hτ).ne', fun τ hτ => ?_⟩
  have hsub : Set.uIcc (τH / 2) τ ⊆ J := Set.ordConnected_Ioo.uIcc_subset hmid hτ
  exact intervalIntegral.integral_hasDerivAt_right ((hcont.mono hsub).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter hJo τ hτ) (hcont.continuousAt (hJo.mem_nhds hτ))

/-- The junction conditions instantiated for the witness above. -/
private theorem junction_witness :
    ∃ (J : Set ℝ) (T : ℝ → ℝ), J.Nonempty ∧ ∀ τ ∈ J,
      inducedMetric (flrwMetric (osScale 2) 1) (osInPoint 1 τ) (osInFrame 1) =
        inducedMetric (schMetric (osMass 2 1)) (osExteriorCurve T (osRadius 2 1) τ)
          (osExFrame T (osRadius 2 1) τ) ∧
      secondForm (flrwMetric (osScale 2) 1) (osInPoint 1 τ) (osInNormal 2 1 τ) (osInFrame 1)
          (osInAcc 1) =
        secondForm (schMetric (osMass 2 1)) (osExteriorCurve T (osRadius 2 1) τ)
          (osExNormal T (osRadius 2 1) τ) (osExFrame T (osRadius 2 1) τ)
          (osExAcc T (osRadius 2 1) τ) := by
  obtain ⟨J, T, hne, hJ, hJI, hJH, hT⟩ := exterior_hypotheses_satisfiable
  exact ⟨J, T, hne, fun τ hτ =>
    ⟨(os_first_junction (by norm_num) (by norm_num) hJ hJI hJH hT hτ).1,
      (os_second_junction (by norm_num) (by norm_num) hJ hJI hJH hT hτ).1⟩⟩

/-- Negative test: an exterior mass `M′ = 2M` admits no matching time function at `τ = 0`. -/
private theorem wrong_mass_not_matched (T : ℝ → ℝ) :
    ¬ (metricPair (schMetric (2 * osMass 2 1)) (osExteriorCurve T (osRadius 2 1) 0)
        (osExFrame T (osRadius 2 1) 0 0) (osExFrame T (osRadius 2 1) 0 0) = -1 ∧
      secondForm (schMetric (2 * osMass 2 1)) (osExteriorCurve T (osRadius 2 1) 0)
          (osExNormal T (osRadius 2 1) 0) (osExFrame T (osRadius 2 1) 0)
          (osExAcc T (osRadius 2 1) 0) 1 1 =
        secondForm (flrwMetric (osScale 2) 1) (osInPoint 1 0) (osInNormal 2 1 0) (osInFrame 1)
          (osInAcc 1) 1 1) := by
  rintro ⟨hnorm, hK⟩
  have h0 : (0 : ℝ) ∈ osInterval 2 := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hH : osRadius 2 1 0 ≠ 2 * (2 * osMass 2 1) := by
    rw [radius0_known, mass_known]; norm_num
  have := (os_mass_forced (by norm_num) (by norm_num) h0 hH hnorm hK).1
  rw [mass_known] at this; norm_num at this

end Coelestis.GeneralRelativity.Test.OppenheimerSnyder
