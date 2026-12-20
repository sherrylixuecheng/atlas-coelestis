import Mathlib

/-!
# QF-25 · Positive-energy weight of a two-component Dirac mode

The two-level Hamiltonian has diagonal entries p and −p and off-diagonal
entries M, both real. For nonzero energy its positive-band projector is
(1 + H / √(p² + M²)) / 2. At positive late-time kinetic momentum the
instantaneous positive-energy weight approaches the upper-component
occupation, with a uniform error bound for a unit spinor. This identifies
the outgoing occupation measured in the energy basis. The incoming
scattering solution and its connection amplitude remain separate.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Expectation of the positive-energy spectral projector in the two-component spinor. -/
noncomputable def schwingerPositiveEnergyWeight (p M : ℝ) (u v : ℂ) : ℝ :=
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  ((1 + p / E) * Complex.normSq u + (1 - p / E) * Complex.normSq v) / 2 +
    (M / E) * (starRingEnd ℂ u * v).re

/-- The energy-basis and upper-component probabilities have uniformly vanishing difference. -/
theorem schwinger_positive_energy_weight_error (p M : ℝ) (hp : 0 < p) (u v : ℂ)
    (hNorm : Complex.normSq u + Complex.normSq v = 1) :
    |schwingerPositiveEnergyWeight p M u v - Complex.normSq u| ≤ 2 * |M| / p := by
  sorry

/-- A limit of the upper-component probability is also the outgoing positive-energy limit. -/
theorem schwinger_positive_energy_weight_tendsto (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) (n : ℝ)
    (hUpper : Tendsto (fun t => Complex.normSq (u t)) atTop (𝓝 n)) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atTop (𝓝 n) := by
  sorry

end Coelestis.QuantumFieldTheory
