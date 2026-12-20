import CoelestisStatements.Thermodynamics.CoolingBandwidth

/-! TH-35 restricted resource-law assembly.

For a finite Gibbs target with a bounded bath-energy window and linear access,
the finite spectral bound yields an explicit lower bound on the protocol time.
This is conditional on the supplied transition and final-Gibbs hypotheses.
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
  sorry

end Coelestis.Thermodynamics
