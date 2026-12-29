import CoelestisStatements.Electromagnetism.AbrahamLorentz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forced Abraham–Lorentz motion without runaway and preacceleration (EL-27)

In the nonrelativistic point-charge model with positive mass, vacuum permittivity, and
light speed, and nonzero charge, prescribe a continuous external force that vanishes
from a finite time `T` onwards. The terminal solution of the forced acceleration
equation is the exponentially weighted integral of the future force up to `T`.
It is a `C³` trajectory's acceleration and is unique among eventually bounded
accelerations. A nonzero pulse supported on `[0,1]` yields a nonzero acceleration
before the pulse. The calculation uses the nonrelativistic model as supplied.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Electromagnetism

/-- The terminal acceleration in the forced equation `m a = F + K a'`. -/
noncomputable def abrahamLorentzTerminalAcceleration (K m T : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.exp ((m / K) * t) / K) •
    ∫ s in t..T, Real.exp (-((m / K) * s)) • F s

/-- A continuous scalar pulse, strictly positive inside its support `[0,1]`. -/
noncomputable def abrahamLorentzPulse (t : ℝ) : ℝ := max 0 (t * (1 - t))

/-- Existence of the terminal response, its exact forced
Abraham–Lorentz equation, and uniqueness among eventually bounded accelerations. -/
theorem abrahamLorentz_forced_no_runaway
    {q ε₀ c m : ℝ} (hCharge : q ≠ 0) (hPermittivity : 0 < ε₀)
    (hLightSpeed : 0 < c) (hMass : 0 < m)
    (T : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 3)) (hContinuous : Continuous F)
    (hCutoff : ∀ t ≥ T, F t = 0) :
    let a := abrahamLorentzTerminalAcceleration (radiationReactionCoeff q ε₀ c) m T F
    (∀ t ≥ T, a t = 0) ∧
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 3 x ∧ deriv (deriv x) = a ∧
        ∀ t, m • deriv (deriv x) t = F t + radiationReactionForce q ε₀ c x t) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin 3), Differentiable ℝ b →
        (∀ t, m • b t = F t + radiationReactionCoeff q ε₀ c • deriv b t) →
        (∃ B M : ℝ, ∀ t ≥ B, ‖b t‖ ≤ M) → b = a) := by
  sorry

/-- For the continuous pulse in any fixed nonzero direction, the applied force
vanishes at every negative time but the terminal acceleration is already nonzero
and points along the pulse direction. -/
theorem abrahamLorentz_preacceleration_pulse
    {K m : ℝ} (hCoeff : 0 < K) (hMass : 0 < m)
    (e : EuclideanSpace ℝ (Fin 3)) (hDirection : e ≠ 0) {t : ℝ} (hBefore : t < 0) :
    abrahamLorentzPulse t • e = 0 ∧
      ∃ A : ℝ, 0 < A ∧
        abrahamLorentzTerminalAcceleration K m 1 (fun s => abrahamLorentzPulse s • e) t = A • e ∧
        abrahamLorentzTerminalAcceleration K m 1 (fun s => abrahamLorentzPulse s • e) t ≠ 0 := by
  sorry

end Coelestis.Electromagnetism
