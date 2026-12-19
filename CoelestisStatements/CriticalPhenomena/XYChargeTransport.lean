import CoelestisStatements.CriticalPhenomena.XYPeriodicDerivative

/-!
# CP-22 · Exact Fourier recursion in the finite planar rotator

The derivative of a periodic sine times the Gibbs density integrates
to zero. A sine product splits into the two nearest charge shifts.
All bonds are retained in the same Gibbs law during the recursion.
-/

section

set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Coelestis.CriticalPhenomena.XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

theorem phase_shift (q d : V → ℤ) (x : V → ℝ) :
    Real.cos (phase (q-d) x) - Real.cos (phase (q+d) x) =
      2 * Real.sin (phase q x) * Real.sin (phase d x) := by
  sorry

theorem moment_shift (s : Finset E) (D : E → V → ℤ) (β : ℝ) (q : V → ℤ) (i : V) :
    (q i : ℝ) * moment s D β q =
      β / 2 * ∑ e ∈ s, (D e i : ℝ) * (moment s D β (q-D e) - moment s D β (q+D e)) := by
  sorry

end Coelestis.CriticalPhenomena.XYFourier

end
end

/-!
# CP-22 · High-temperature decay by integer charge transport

Test a charge against an integer height changing by at most one on
each bond. Every step of the exact moment recursion reduces the absolute
pairing by at most one. The incident charge budget controls branching,
uniformly in volume. This gives exponential decay for β times the budget
strictly below one, without identifying the critical temperature.
-/

set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Coelestis.CriticalPhenomena.XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

def pairing (t : V → ℤ) (q : V → ℤ) : ℤ := ∑ i, q i * t i

theorem moment_decay (s : Finset E) (D : E → V → ℤ) (β B : ℝ) (hb : 0 ≤ β)
    (hB : 0 ≤ B) (deg : ∀ i, (∑ e ∈ s, |(D e i : ℝ)|) ≤ B)
    (t : V → ℤ) (step : ∀ e ∈ s, |pairing t (D e)| ≤ 1)
    (n : ℕ) (q : V → ℤ) (far : (n:ℤ) ≤ |pairing t q|) :
    |moment s D β q| ≤ (β * B)^n * ∫ x, weight s D β x ∂turns V := by
  sorry

end Coelestis.CriticalPhenomena.XYFourier
