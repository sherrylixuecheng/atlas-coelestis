import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Onsager symmetry for finite reversible dynamics (TH-29)

For a finite-state transition matrix satisfying detailed balance with the equilibrium
weights, the weighted powers obey detailed balance at each lag. Swapping the finite
state indices gives reciprocity for the equilibrium current correlations. A common
lag weight and summability then give symmetry of the integrated discrete response.
This is the ordinary reversible case with no field reversal or odd variables.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Matrix Finset

/-- Detailed balance at one step implies detailed balance at every discrete lag. -/
theorem reversible_transition_pow_balance {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ)
    (hBalance : ∀ i j, π i * P i j = π j * P j i) (lag : ℕ) :
    ∀ i j, π i * (P ^ lag) i j = π j * (P ^ lag) j i := by
  sorry

/-- Integrated lag correlations of two observables are reciprocal under detailed balance. -/
theorem reversible_onsager_correlation_sum {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π f g : S → ℝ) (weight : ℕ → ℝ)
    (hBalance : ∀ i j, π i * P i j = π j * P j i)
    (hSum : Summable (fun n => weight n * ∑ i, ∑ j, (π i * (P ^ n) i j) * (f i * g j))) :
    Summable (fun n => weight n * ∑ i, ∑ j, (π i * (P ^ n) i j) * (g i * f j)) ∧
      (∑' n, weight n * ∑ i, ∑ j, (π i * (P ^ n) i j) * (f i * g j)) =
        ∑' n, weight n * ∑ i, ∑ j, (π i * (P ^ n) i j) * (g i * f j) := by
  sorry

end Coelestis.Thermodynamics
