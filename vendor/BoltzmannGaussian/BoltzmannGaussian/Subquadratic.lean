import BoltzmannGaussian.CriticalScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Subquadratic losses versus quadratic Gaussian exponents

The results here are abstract real-variable asymptotics. They formalize the scale
separation used in Paper A; they do not formalize the Boltzmann loss-frequency estimate.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- A real power strictly below two is negligible after division by the quadratic power. -/
theorem subquadraticRatioTendsto {p : ℝ} (hp : p < 2) :
    Tendsto (fun x : ℝ => x ^ p / x ^ (2 : ℝ)) atTop (𝓝 0) := by
  have hpos : 0 < 2 - p := sub_pos.mpr hp
  refine (tendsto_rpow_neg_atTop hpos).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx]
  congr 2
  ring

/-- A fixed constant is negligible after quadratic normalization. -/
theorem constantOverQuadraticTendsto (c : ℝ) :
    Tendsto (fun x : ℝ => c / x ^ (2 : ℝ)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))

/-- The normalized logarithm of a Gaussian with a subquadratic loss has the original
quadratic exponent. -/
theorem normalizedGaussianLowerExponent {a b c p : ℝ} (hp : p < 2) :
    Tendsto
      (fun x : ℝ => (c - a * x ^ (2 : ℝ) - b * x ^ p) / x ^ (2 : ℝ))
      atTop (𝓝 (-a)) := by
  have hc := constantOverQuadraticTendsto c
  have hp0 := (subquadraticRatioTendsto hp).const_mul b
  have hmain : Tendsto (fun _x : ℝ => a) atTop (𝓝 a) := tendsto_const_nhds
  have h := (hc.sub hmain).sub hp0
  simpa using h.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Real.rpow_two]
    have hx2 : x ^ (2 : ℕ) ≠ 0 := by positivity
    field_simp [hx2])

/-- The same conclusion with a positive prefactor written as `log C`. -/
theorem normalizedGaussianWithPrefactor {a b C p : ℝ} (hp : p < 2) :
    Tendsto
      (fun x : ℝ => (Real.log C - a * x ^ (2 : ℝ) - b * x ^ p) / x ^ (2 : ℝ))
      atTop (𝓝 (-a)) :=
  normalizedGaussianLowerExponent hp

/-- A logarithmic prefactor is negligible after quadratic normalization. -/
theorem logOverQuadraticTendsto :
    Tendsto (fun x : ℝ => Real.log x / x ^ (2 : ℝ)) atTop (𝓝 0) := by
  simpa using
    (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 2 by norm_num)).tendsto_div_nhds_zero

/-- Polynomial prefactors, represented by `logCoeff * log x`, do not change the
quadratic Gaussian exponent in the presence of a subquadratic loss. -/
theorem normalizedGaussianWithLogPrefactor
    {a b logCoeff constant p : ℝ} (hp : p < 2) :
    Tendsto
      (fun x : ℝ =>
        (constant - a * x ^ (2 : ℝ) - b * x ^ p - logCoeff * Real.log x) /
          x ^ (2 : ℝ))
      atTop (𝓝 (-a)) := by
  have hbase := normalizedGaussianLowerExponent
    (a := a) (b := b) (c := constant) hp
  have hlog := logOverQuadraticTendsto.const_mul logCoeff
  have h := hbase.sub hlog
  have heq :
      (fun x : ℝ =>
        (constant - a * x ^ (2 : ℝ) - b * x ^ p) / x ^ (2 : ℝ) -
          logCoeff * (Real.log x / x ^ (2 : ℝ))) =ᶠ[atTop]
      (fun x : ℝ =>
        (constant - a * x ^ (2 : ℝ) - b * x ^ p - logCoeff * Real.log x) /
          x ^ (2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2 : x ^ (2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
    field_simp [hx2]
  simpa using h.congr' heq

end BoltzmannGaussian
