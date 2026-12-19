import Mathlib

/-!
# NE-16 · Exact finite-path moments for a corrected network current

The recursive path expectation sums all paths of n transitions
using an initial law and transition weights. For a stationary
law and a corrected increment with zero conditional drift,
the expectation of accumulated current is zero and its second
moment is n times the stationary one-step second moment.
A continuous-time statement additionally needs the Poisson clock
and a comparison with the original uncorrected current.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.Nonequilibrium

noncomputable def networkPathExpectation {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ) :
    ℕ → (V → ℝ → ℝ) → ℝ
  | 0, f => ∑ i, π i * f i 0
  | n + 1, f => networkPathExpectation P π d n
      (fun i s => ∑ j, P i j * f j (s + d i j))

private theorem networkPathExpectation_add {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (n : ℕ) (f g : V → ℝ → ℝ) :
    networkPathExpectation P π d n (fun i s => f i s + g i s) =
      networkPathExpectation P π d n f + networkPathExpectation P π d n g := by
  sorry

theorem network_path_stationary_marginal {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hstat : ∀ j, (∑ i, π i * P i j) = π j) (n : ℕ) (f : V → ℝ) :
    networkPathExpectation P π d n (fun i _ => f i) = ∑ i, π i * f i := by
  sorry

theorem network_path_corrected_moments {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hrow : ∀ i, (∑ j, P i j) = 1)
    (hstat : ∀ j, (∑ i, π i * P i j) = π j)
    (hcenter : ∀ i, (∑ j, P i j * d i j) = 0) (n : ℕ) :
    networkPathExpectation P π d n (fun _ s => s) = 0 ∧
    networkPathExpectation P π d n (fun _ s => s ^ 2) =
      (n : ℝ) * ∑ i, π i * ∑ j, P i j * d i j ^ 2 := by
  sorry

end Coelestis.Nonequilibrium
