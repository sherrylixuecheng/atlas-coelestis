import CoelestisStatements.ParticlePhysics.FroissartAnalyticLeadingCoefficient

/-! A nonzero constant analytic amplitude gives a pure s-wave with known
normalization and satisfies both high-energy analytic hypotheses. -/

set_option autoImplicit false
open Filter Metric Set
open Coelestis.AdvancedQuantum
open scoped Topology

namespace Coelestis.ParticlePhysics

private theorem constant_projection (l : ℕ) :
    froissartLegendreProjection (fun _ => (1 : ℝ)) l = if l = 0 then 1 else 0 := by
  have hP₀ (x : ℝ) : legendreP 0 x = 1 := by
    rw [← legendrePoly_eval]
    simp [legendrePoly]
  by_cases hl : l = 0
  · subst l
    norm_num [froissartLegendreProjection, hP₀, intervalIntegral.integral_const]
  · simp only [froissartLegendreProjection, ite_eq_right hl, one_mul]
    have hEq : (fun x : ℝ => legendreP l x) = fun x => legendreP l x * legendreP 0 x := by
      simp [hP₀]
    rw [hEq, integral_legendreP_mul_legendreP_of_lt (Nat.pos_of_ne_zero hl), zero_div]

private theorem constant_unit (l : ℕ) :
    froissartLegendreProjection (fun _ => (1 : ℝ)) l ∈ Icc 0 1 := by
  by_cases hl : l = 0 <;> simp [constant_projection, hl]

private theorem radius_of_large_energy {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (1 / Real.sqrt s) ≤ Real.exp 1 := by
  have hSqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  exact Real.exp_le_exp.mpr ((div_le_iff₀ (by linarith : 0 < Real.sqrt s)).mpr (by simpa using hSqrt))

example : froissartReducedSum 4 (froissartLegendreProjection (fun _ => 1)) = 1 / 4 := by
  unfold froissartReducedSum
  rw [tsum_eq_single 0 (fun l hl => by simp [constant_projection, hl])]
  norm_num [constant_projection]

example : ∀ᶠ s in atTop,
    froissartReducedSum s (froissartLegendreProjection (fun _ => 1)) / Real.log s ^ 2 ≤ 1 := by
  have h := froissart_analytic_polynomial_eventual_log_normalized_upper (fun _ _ => 1)
    (fun _ => Real.exp 1) (N := 0) (κ := 1) (ε := 1 / 2) (by norm_num) one_pos (by norm_num) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      refine ⟨radius_of_large_energy hs, fun _ _ => analyticAt_const, ?_, ?_⟩
      · simp
      · simpa using constant_unit)
  norm_num at h
  exact eventually_atTop.mpr h

example : ∀ᶠ s in atTop,
    froissartReducedSum s (froissartLegendreProjection (fun _ => 1)) / Real.log s ^ 2 ≤ 4 := by
  have h := froissart_analytic_eventual_log_normalized_upper (fun _ _ => 1)
    (fun _ => Real.exp 1) (fun _ => 1) (N := 1) (κ := 1) (ε := 1)
    one_pos.le one_pos one_pos (by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
      refine ⟨radius_of_large_energy (by linarith), one_pos.le, fun _ _ => analyticAt_const,
        by simp, ?_, by simpa using constant_unit⟩
      have hExp : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hInv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hExp
      have hPrefactor : 2 / (1 - (Real.exp 1)⁻¹) ≤ 4 := by
        apply (div_le_iff₀ (by linarith : 0 < 1 - (Real.exp 1)⁻¹)).mpr
        linarith
      simpa [Real.exp_log (by linarith : 0 < s)] using hPrefactor.trans hs)
  norm_num at h
  exact eventually_atTop.mpr h

end Coelestis.ParticlePhysics
