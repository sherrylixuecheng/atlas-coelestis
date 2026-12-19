import CoelestisStatements.Thermodynamics.ThirdLawCooling

/-!
# TH-23 · Cooling with finite accessible bath bandwidth

Compare the smallest and largest joint Gibbs weights before a doubly stochastic
map. Pair each excited output row with one ground row. This bounds the output
odds without a bath partition function. For the time corollary the accessible
bath energy span is assumed to grow at most linearly with elapsed time.
This is a finite-system result, not a derivation of the rate assumption.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Gibbs inverse temperature times the gap cannot exceed the initial log weight range. -/
theorem cooling_gap_over_temperature_le
    {β Δ lo hi T : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P)
    (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / T ≤ β * (Δ + (hi - lo)) := by
  sorry

/-- Conditional minimum time for a specified final Gibbs temperature. -/
theorem cooling_time_lower_bound
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t) :
    (Δ / T - β * Δ) / (β * rate) ≤ t := by
  sorry

end Coelestis.Thermodynamics
