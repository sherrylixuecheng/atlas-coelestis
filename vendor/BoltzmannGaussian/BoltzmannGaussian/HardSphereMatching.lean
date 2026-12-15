import BoltzmannGaussian.MeasureLower

/-!
# Abstract bounds used by Track X

These statements formalize the order and norm bookkeeping after the analytic kernel
estimates have been supplied. They do not derive hypotheses (H1)--(H3) from the
Boltzmann collision kernel.
-/

namespace BoltzmannGaussian

/-- With collision time `1 / ν`, the displacement is `ε r / ν`. -/
theorem hardSphereDisplacementIdentity {ε r ν : ℝ} (hν : ν ≠ 0) :
    ε * (1 / ν) * r = ε * r / ν := by
  field_simp

/-- Under hard-sphere comparability `c₀ r ≤ ν ≤ c₁ r`, one collision-time displacement
is trapped between constant multiples of `ε`. -/
theorem hardSphereMatchingBounds {ε r ν c₀ c₁ : ℝ}
    (hε : 0 ≤ ε) (_hr : 0 < r) (hν : 0 < ν) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlower : c₀ * r ≤ ν) (hupper : ν ≤ c₁ * r) :
    ε / c₁ ≤ ε * r / ν ∧ ε * r / ν ≤ ε / c₀ := by
  constructor
  · rw [div_le_div_iff₀ hc₁ hν]
    have h := mul_le_mul_of_nonneg_left hupper hε
    nlinarith
  · rw [div_le_div_iff₀ hν hc₀]
    have h := mul_le_mul_of_nonneg_left hlower hε
    nlinarith

/-- A compact positive fast-time interval gives a uniform lower bound on the loss
factor when the collision frequency is bounded above. -/
theorem maxwellCompactTimeLossBound {θ Θ ν C : ℝ}
    (hθ : 0 ≤ θ) (hθΘ : θ ≤ Θ) (hν : 0 ≤ ν) (hνC : ν ≤ C) :
    Real.exp (-Θ * C) ≤ Real.exp (-θ * ν) := by
  apply Real.exp_le_exp.mpr
  have hmul : θ * ν ≤ Θ * C := mul_le_mul hθΘ hνC hν (hθ.trans hθΘ)
  linarith

/-- Two separately controlled signed Duhamel corrections cannot cancel more than
half of a transport signal. -/
theorem twoCorrectionLowerBound {E : Type*} [SeminormedAddCommGroup E]
    {transport correction₁ correction₂ : E} {signal : ℝ}
    (_hsignal : 0 ≤ signal)
    (htransport : signal ≤ ‖transport‖)
    (hcorrection₁ : ‖correction₁‖ ≤ signal / 4)
    (hcorrection₂ : ‖correction₂‖ ≤ signal / 4) :
    signal / 2 ≤ ‖transport + correction₁ + correction₂‖ := by
  have htri₁ : ‖transport‖ ≤ ‖transport + correction₁‖ + ‖correction₁‖ := by
    calc
      ‖transport‖ = ‖(transport + correction₁) + (-correction₁)‖ := by
        congr 1
        abel
      _ ≤ ‖transport + correction₁‖ + ‖-correction₁‖ := norm_add_le _ _
      _ = ‖transport + correction₁‖ + ‖correction₁‖ := by simp
  have htri₂ : ‖transport + correction₁‖ ≤
      ‖transport + correction₁ + correction₂‖ + ‖correction₂‖ := by
    calc
      ‖transport + correction₁‖ =
          ‖(transport + correction₁ + correction₂) + (-correction₂)‖ := by
        congr 1
        abel
      _ ≤ ‖transport + correction₁ + correction₂‖ + ‖-correction₂‖ := norm_add_le _ _
      _ = ‖transport + correction₁ + correction₂‖ + ‖correction₂‖ := by simp
  linarith

end BoltzmannGaussian
