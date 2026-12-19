import Mathlib
import CoelestisStatements.CriticalPhenomena.GHSLocalMoment

/-!
# CP-20 · From one-site positivity to an interacting four-replica system

Functions preserving all nonnegative mixed moments form a cone closed
under products. Euler's exponential limit handles arbitrarily strong
couplings, without a formal power-series interchange.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

def ghsLocalPower (f : GHSCell → ℝ) : Prop :=
  ∃ i j k l : ℕ, ∀ q, f q = ghsT q ^ i * ghsU q ^ j * ghsV q ^ k * ghsW q ^ l

def ghsPositive (f : (V → GHSCell) → ℝ) : Prop :=
  ∀ g : V → GHSCell → ℝ, (∀ i, ghsLocalPower (g i)) →
    0 ≤ ∑ q, f q * ∏ i, g i (q i)

def ghsPreserves (p : (V → GHSCell) → ℝ) : Prop :=
  ∀ f, ghsPositive f → ghsPositive (fun q => p q * f q)

/-- The independent counting measure has nonnegative mixed moments. -/
theorem ghs_positive_one : ghsPositive (fun _ : V → GHSCell => 1) := by
  sorry

/-- Multiplication by a one-site monomial increments the test powers. -/
theorem ghs_site (i : V) (p : GHSCell → ℝ) (hp : ghsLocalPower p) :
    ghsPreserves (fun q => p (q i)) := by
  sorry

/-- Nonnegative constants preserve all moments. -/
theorem ghs_const (c : ℝ) (hc : 0 ≤ c) : ghsPreserves (fun _ : V → GHSCell => c) := by
  sorry

/-- Addition preserves the cone. -/
theorem ghs_add {p r : (V → GHSCell) → ℝ} (hp : ghsPreserves p) (hr : ghsPreserves r) :
    ghsPreserves (fun q => p q + r q) := by
  sorry

/-- Composition of multipliers. -/
theorem ghs_mul {p r : (V → GHSCell) → ℝ} (hp : ghsPreserves p) (hr : ghsPreserves r) :
    ghsPreserves (fun q => p q * r q) := by
  sorry

/-- Sums over arbitrary finite edge and site sets. -/
theorem ghs_sum {I : Type*} [Fintype I] (p : I → (V → GHSCell) → ℝ)
    (hp : ∀ i, ghsPreserves (p i)) : ghsPreserves (fun q => ∑ i, p i q) := by
  sorry

/-- Exponentiation by the Euler limit on each of the finitely many configurations. -/
theorem ghs_exp {p : (V → GHSCell) → ℝ} (hp : ghsPreserves p) :
    ghsPreserves (fun q => Real.exp (p q)) := by
  sorry

/-- Test the constant monomial. -/
theorem ghs_sum_nonneg {p : (V → GHSCell) → ℝ} (hp : ghsPreserves p) :
    0 ≤ ∑ q, p q := by
  sorry

end Coelestis.CriticalPhenomena
