import BoltzmannGaussian.CriticalLinear
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Japanese-bracket critical asymptotics

This file closes the real-variable alignment between Paper A's loss term
`⟨v⟩^p = (1 + |v|^2)^(p/2)` and the linear critical comparison. Boltzmann
loss estimates and characteristic lower bounds remain external inputs.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- The Japanese bracket is asymptotic to the positive radius. -/
theorem japaneseBracketOverLinearTendsto :
    Tendsto (fun x : ℝ => Real.sqrt (1 + ‖x‖ ^ 2) / x) atTop (𝓝 1) := by
  have hone : Tendsto (fun _x : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have hu : Tendsto (fun x : ℝ => 1 + 1 / x) atTop (𝓝 1) := by
    simpa using hone.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply (le_div_iff₀ hx).2
    rw [one_mul]
    calc
      x = ‖x‖ := by simp [abs_of_pos hx]
      _ = Real.sqrt (‖x‖ ^ 2) := by rw [Real.sqrt_sq_eq_abs]; simp
      _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply (div_le_iff₀ hx).2
    calc
      Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ := sqrt_one_add_norm_sq_le x
      _ = (1 + 1 / x) * x := by field_simp; simp [abs_of_pos hx]; ring

/-- The Japanese bracket itself tends to positive infinity. -/
theorem japaneseBracketTendstoAtTop :
    Tendsto (fun x : ℝ => Real.sqrt (1 + ‖x‖ ^ 2)) atTop atTop := by
  have hmul := japaneseBracketOverLinearTendsto.pos_mul_atTop one_pos tendsto_id
  have heq :
      (fun x : ℝ => (Real.sqrt (1 + ‖x‖ ^ 2) / x) * id x) =ᶠ[atTop]
      (fun x : ℝ => Real.sqrt (1 + ‖x‖ ^ 2)) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- The logarithm of the Japanese bracket is negligible at the linear scale. -/
theorem logJapaneseBracketOverLinearTendsto :
    Tendsto
      (fun x : ℝ => Real.log (Real.sqrt (1 + ‖x‖ ^ 2)) / x)
      atTop (𝓝 0) := by
  have hquot := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    japaneseBracketTendstoAtTop
  have hmul : Tendsto
      (fun x : ℝ =>
        (Real.log (Real.sqrt (1 + ‖x‖ ^ 2)) /
          Real.sqrt (1 + ‖x‖ ^ 2)) *
        (Real.sqrt (1 + ‖x‖ ^ 2) / x))
      atTop (𝓝 0) := by
    simpa [id] using hquot.mul japaneseBracketOverLinearTendsto
  apply hmul.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  have hb : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  field_simp [hx, hb]

/-- The logarithm of the Japanese bracket is negligible at the quadratic scale. -/
theorem logJapaneseBracketOverQuadraticTendsto :
    Tendsto
      (fun x : ℝ => Real.log (Real.sqrt (1 + ‖x‖ ^ 2)) / x ^ (2 : ℝ))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have hmul := logJapaneseBracketOverLinearTendsto.mul hinv
  have hmul0 : Tendsto
      (fun x : ℝ =>
        (Real.log (Real.sqrt (1 + ‖x‖ ^ 2)) / x) * (1 / x))
      atTop (𝓝 0) := by simpa using hmul
  apply hmul0.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_two]
  field_simp [hx]

/-- Every Japanese-bracket power `p < 1` is negligible after linear
normalization. -/
theorem japaneseBracketPowerOverLinearTendsto {p : ℝ} (hp : p < 1) :
    Tendsto (fun x : ℝ => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p / x) atTop (𝓝 0) := by
  have hpow : Tendsto
      (fun x : ℝ => (Real.sqrt (1 + ‖x‖ ^ 2) / x) ^ p) atTop (𝓝 1) := by
    simpa using japaneseBracketOverLinearTendsto.rpow_const (Or.inl one_ne_zero)
  have hsub : Tendsto (fun x : ℝ => x ^ p / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using sublinearRatioTendsto hp
  have hmul : Tendsto
      (fun x : ℝ => (Real.sqrt (1 + ‖x‖ ^ 2) / x) ^ p * (x ^ p / x))
      atTop (𝓝 0) := by
    simpa using hpow.mul hsub
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.div_rpow (Real.sqrt_nonneg _) hx.le]
  field_simp [ne_of_gt hx]

/-- Every Japanese-bracket power `p < 2` is negligible after quadratic
normalization. -/
theorem japaneseBracketPowerOverQuadraticTendsto {p : ℝ} (hp : p < 2) :
    Tendsto
      (fun x : ℝ => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p / x ^ (2 : ℝ))
      atTop (𝓝 0) := by
  have hpow : Tendsto
      (fun x : ℝ => (Real.sqrt (1 + ‖x‖ ^ 2) / x) ^ p) atTop (𝓝 1) := by
    simpa using japaneseBracketOverLinearTendsto.rpow_const (Or.inl one_ne_zero)
  have hsub := subquadraticRatioTendsto hp
  have hmul : Tendsto
      (fun x : ℝ =>
        (Real.sqrt (1 + ‖x‖ ^ 2) / x) ^ p * (x ^ p / x ^ (2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using hpow.mul hsub
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.div_rpow (Real.sqrt_nonneg _) hx.le]
  field_simp [ne_of_gt hx]

/-- Full normalized Paper A comparison with a sublinear Japanese-bracket loss
and a logarithmic polynomial prefactor. -/
theorem normalizedCriticalJapaneseBracketGapWithLog
    {gap loss logCoeff constant p : ℝ} (hp : p < 1) :
    Tendsto
      (fun x : ℝ =>
        (gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
          logCoeff * Real.log x - constant) / x)
      atTop (𝓝 gap) := by
  have hmain : Tendsto (fun _x : ℝ => gap) atTop (𝓝 gap) := tendsto_const_nhds
  have hloss := (japaneseBracketPowerOverLinearTendsto hp).const_mul loss
  have hlog := logOverLinearTendsto.const_mul logCoeff
  have hconstant : Tendsto (fun x : ℝ => constant / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using constantOverLinearTendsto constant
  have h := ((hmain.sub hloss).sub hlog).sub hconstant
  have heq :
      (fun x : ℝ => gap - loss * ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ p / x) -
        logCoeff * (Real.log x / x) - constant / x) =ᶠ[atTop]
      (fun x : ℝ =>
        (gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
          logCoeff * Real.log x - constant) / x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  simpa using h.congr' heq

/-- A generic `o(x)` lower-order perturbation does not change the normalized
sublinear Japanese-bracket comparison. -/
theorem normalizedCriticalJapaneseBracketGapWithLowerOrder
    {gap loss p : ℝ} {lowerOrder : ℝ → ℝ} (hp : p < 1)
    (hlower : Tendsto (fun x => lowerOrder x / x) atTop (𝓝 0)) :
    Tendsto
      (fun x : ℝ =>
        (gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p + lowerOrder x) / x)
      atTop (𝓝 gap) := by
  have hmain : Tendsto (fun _x : ℝ => gap) atTop (𝓝 gap) := tendsto_const_nhds
  have hloss := (japaneseBracketPowerOverLinearTendsto hp).const_mul loss
  have h := (hmain.sub hloss).add hlower
  have heq :
      (fun x : ℝ => gap - loss * ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ p / x) +
        lowerOrder x / x) =ᶠ[atTop]
      (fun x : ℝ =>
        (gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p + lowerOrder x) / x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  simpa using h.congr' heq

/-- At `p = 1`, the Japanese-bracket loss leaves exactly the residual
coefficient `gap - lossRate * time`. -/
theorem normalizedCriticalJapaneseBracketLinearLoss
    {gap lossRate time logCoeff constant : ℝ} :
    Tendsto
      (fun x : ℝ =>
        (gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) -
          logCoeff * Real.log x - constant) / x)
      atTop (𝓝 (gap - lossRate * time)) := by
  have hmain : Tendsto (fun _x : ℝ => gap) atTop (𝓝 gap) := tendsto_const_nhds
  have hloss := japaneseBracketOverLinearTendsto.const_mul (lossRate * time)
  have hlog := logOverLinearTendsto.const_mul logCoeff
  have hconstant : Tendsto (fun x : ℝ => constant / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using constantOverLinearTendsto constant
  have h := ((hmain.sub hloss).sub hlog).sub hconstant
  have heq :
      (fun x : ℝ => gap - lossRate * time *
          (Real.sqrt (1 + ‖x‖ ^ 2) / x) - logCoeff * (Real.log x / x) -
          constant / x) =ᶠ[atTop]
      (fun x : ℝ =>
        (gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) -
          logCoeff * Real.log x - constant) / x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  simpa using h.congr' heq

/-- A generic `o(x)` lower-order perturbation also preserves the exact
linear-loss residual coefficient. -/
theorem normalizedCriticalJapaneseBracketLinearLossWithLowerOrder
    {gap lossRate time : ℝ} {lowerOrder : ℝ → ℝ}
    (hlower : Tendsto (fun x => lowerOrder x / x) atTop (𝓝 0)) :
    Tendsto
      (fun x : ℝ =>
        (gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) + lowerOrder x) / x)
      atTop (𝓝 (gap - lossRate * time)) := by
  have hmain : Tendsto (fun _x : ℝ => gap) atTop (𝓝 gap) := tendsto_const_nhds
  have hloss := japaneseBracketOverLinearTendsto.const_mul (lossRate * time)
  have h := (hmain.sub hloss).add hlower
  have heq :
      (fun x : ℝ => gap - lossRate * time *
          (Real.sqrt (1 + ‖x‖ ^ 2) / x) + lowerOrder x / x) =ᶠ[atTop]
      (fun x : ℝ =>
        (gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) + lowerOrder x) / x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  simpa using h.congr' heq

/-- The complete Japanese-bracket comparison diverges for `p < 1` and a
positive directional coefficient. -/
theorem criticalJapaneseBracketGapTendstoAtTop
    {gap loss logCoeff constant p : ℝ} (hgap : 0 < gap) (hp : p < 1) :
    Tendsto
      (fun x : ℝ => gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
        logCoeff * Real.log x - constant)
      atTop atTop := by
  have hnorm := normalizedCriticalJapaneseBracketGapWithLog
    (gap := gap) (loss := loss) (logCoeff := logCoeff) (constant := constant) hp
  have hmul := hnorm.pos_mul_atTop hgap tendsto_id
  have heq :
      (fun x : ℝ =>
        ((gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
          logCoeff * Real.log x - constant) / x) * id x) =ᶠ[atTop]
      (fun x : ℝ => gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
        logCoeff * Real.log x - constant) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- The generic lower-order version also diverges for `p < 1`. -/
theorem criticalJapaneseBracketGapWithLowerOrderTendstoAtTop
    {gap loss p : ℝ} {lowerOrder : ℝ → ℝ}
    (hgap : 0 < gap) (hp : p < 1)
    (hlower : Tendsto (fun x => lowerOrder x / x) atTop (𝓝 0)) :
    Tendsto
      (fun x : ℝ =>
        gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p + lowerOrder x)
      atTop atTop := by
  have hnorm := normalizedCriticalJapaneseBracketGapWithLowerOrder
    (gap := gap) (loss := loss) hp hlower
  have hmul := hnorm.pos_mul_atTop hgap tendsto_id
  have heq :
      (fun x : ℝ =>
        ((gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p + lowerOrder x) / x) *
          id x) =ᶠ[atTop]
      (fun x : ℝ =>
        gap * x - loss * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p + lowerOrder x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- The complete `p = 1` Japanese-bracket comparison diverges under the
manuscript's strict small-time residual condition. -/
theorem criticalJapaneseBracketLinearLossTendstoAtTop
    {gap lossRate time logCoeff constant : ℝ}
    (hresidual : 0 < gap - lossRate * time) :
    Tendsto
      (fun x : ℝ => gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) -
        logCoeff * Real.log x - constant)
      atTop atTop := by
  have hnorm := normalizedCriticalJapaneseBracketLinearLoss
    (gap := gap) (lossRate := lossRate) (time := time)
    (logCoeff := logCoeff) (constant := constant)
  have hmul := hnorm.pos_mul_atTop hresidual tendsto_id
  have heq :
      (fun x : ℝ =>
        ((gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) -
          logCoeff * Real.log x - constant) / x) * id x) =ᶠ[atTop]
      (fun x : ℝ => gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) -
        logCoeff * Real.log x - constant) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- The generic lower-order version also diverges at `p = 1` whenever the
residual coefficient is positive. -/
theorem criticalJapaneseBracketLinearLossWithLowerOrderTendstoAtTop
    {gap lossRate time : ℝ} {lowerOrder : ℝ → ℝ}
    (hresidual : 0 < gap - lossRate * time)
    (hlower : Tendsto (fun x => lowerOrder x / x) atTop (𝓝 0)) :
    Tendsto
      (fun x : ℝ =>
        gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) + lowerOrder x)
      atTop atTop := by
  have hnorm := normalizedCriticalJapaneseBracketLinearLossWithLowerOrder
    (gap := gap) (lossRate := lossRate) (time := time) hlower
  have hmul := hnorm.pos_mul_atTop hresidual tendsto_id
  have heq :
      (fun x : ℝ =>
        ((gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) + lowerOrder x) / x) *
          id x) =ᶠ[atTop]
      (fun x : ℝ =>
        gap * x - lossRate * time * Real.sqrt (1 + ‖x‖ ^ 2) + lowerOrder x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- Quadratic Gaussian normalization with an actual Japanese-bracket loss and
Japanese-bracket logarithmic prefactor. -/
theorem normalizedGaussianJapaneseBracketWithLog
    {a b logCoeff constant p : ℝ} (hp : p < 2) :
    Tendsto
      (fun x : ℝ =>
        (constant - a * x ^ (2 : ℝ) -
          b * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
          logCoeff * Real.log (Real.sqrt (1 + ‖x‖ ^ 2))) / x ^ (2 : ℝ))
      atTop (𝓝 (-a)) := by
  have hc := constantOverQuadraticTendsto constant
  have hmain : Tendsto (fun _x : ℝ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hloss := (japaneseBracketPowerOverQuadraticTendsto hp).const_mul b
  have hlog := logJapaneseBracketOverQuadraticTendsto.const_mul logCoeff
  have h := ((hc.sub hmain).sub hloss).sub hlog
  have heq :
      (fun x : ℝ => constant / x ^ (2 : ℝ) - a -
        b * ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ p / x ^ (2 : ℝ)) -
        logCoeff * (Real.log (Real.sqrt (1 + ‖x‖ ^ 2)) / x ^ (2 : ℝ))) =ᶠ[atTop]
      (fun x : ℝ =>
        (constant - a * x ^ (2 : ℝ) -
          b * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ p -
          logCoeff * Real.log (Real.sqrt (1 + ‖x‖ ^ 2))) / x ^ (2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2 : x ^ (2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
    field_simp [hx2]
  simpa using h.congr' heq

end BoltzmannGaussian
