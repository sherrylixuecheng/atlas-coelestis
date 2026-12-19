import Lightlike.Spacetime.Minkowski
import Mathlib.Tactic

/-!
# Coordinate-speed bounds for proper time (SR-18)

Use units with light speed one. A continuously differentiable flat-spacetime worldline is
parameterized by an inertial observer's coordinate time. Integrating the pointwise clock rate
bounds yields proper-time bounds from the minimum and maximum squared spatial speeds.
For constant speed this gives time dilation, even if the spatial direction varies.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike
open scoped ContDiff

/-- Bounds on squared spatial speed give bounds on elapsed proper time. -/
theorem proper_time_speed_bounds {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b sMin sMax : ℝ}
    (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSpeed : ∀ t ∈ Icc a b, sMin ≤ spatialSq (deriv γ t) ∧ spatialSq (deriv γ t) ≤ sMax) :
    (b - a) * Real.sqrt (1 - sMax) ≤ properTime γ a b ∧
      properTime γ a b ≤ (b - a) * Real.sqrt (1 - sMin) := by
  have hCont : Continuous (fun t => tau (deriv γ t)) :=
    continuous_tau.comp (hγ.continuous_deriv le_rfl)
  have hRate (t : ℝ) (ht : t ∈ Icc a b) :
      tau (deriv γ t) = Real.sqrt (1 - spatialSq (deriv γ t)) := by
    rw [tau, mSq_eq, hTime t ht]
    congr 1
    ring
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      ((continuous_const (y := Real.sqrt (1 - sMax))).intervalIntegrable a b)
      (hCont.intervalIntegrable a b) (fun t ht => by
        rw [hRate t ht]
        exact Real.sqrt_le_sqrt (sub_le_sub_left (hSpeed t ht).2 1))
    simpa [properTime, smul_eq_mul] using h
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (hCont.intervalIntegrable a b)
      ((continuous_const (y := Real.sqrt (1 - sMin))).intervalIntegrable a b) (fun t ht => by
        rw [hRate t ht]
        exact Real.sqrt_le_sqrt (sub_le_sub_left (hSpeed t ht).1 1))
    simpa [properTime, smul_eq_mul] using h

/-- The usual time-dilation factor applies to every coordinate-time curve of constant speed. -/
theorem proper_time_constant_speed {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b speedSq : ℝ}
    (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSpeed : ∀ t ∈ Icc a b, spatialSq (deriv γ t) = speedSq) :
    properTime γ a b = (b - a) / (Real.sqrt (1 - speedSq))⁻¹ := by
  have h := proper_time_speed_bounds γ (sMin := speedSq) (sMax := speedSq) hab hγ hTime
    (fun t ht => by rw [hSpeed t ht]; exact ⟨le_rfl, le_rfl⟩)
  rw [div_inv_eq_mul]
  exact le_antisymm h.2 h.1

end Coelestis.SpecialRelativity
