import Coelestis.Thermodynamics.CoolingBandwidth

/-! TH-35 restricted finite-Gibbs resource/time assembly.

Human route: this is the finite-resource form of the third-law cooling bound;
the Lean theorem keeps the bandwidth and Gibbs-population hypotheses explicit.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem cooling_resource_time_floor
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t) :
    (Δ / T - β * Δ) / (β * rate) ≤ t := by
  exact cooling_time_lower_bound E P hβ hΔ hE hP hT hG hr hAccess

end Coelestis.Thermodynamics
