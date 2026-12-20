import Coelestis.Thermodynamics.CoolingResourceAssembly

set_option autoImplicit false
namespace Coelestis.Thermodynamics

example {ι : Type*} [Fintype ι] [Nonempty ι]
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t) :
    (Δ / T - β * Δ) / (β * rate) ≤ t :=
  cooling_resource_time_floor E P hβ hΔ hE hP hT hG hr hAccess

end Coelestis.Thermodynamics
