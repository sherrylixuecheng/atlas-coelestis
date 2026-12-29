import CoelestisStatements.QuantumFieldTheory.SchwingerDiracScattering
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedEdgeBands

/-!
# Far noncrossing modes in a switched Schwinger pulse (QF-25)

The positive-energy weight q of a normalized Dirac solution is
measured in the instantaneous energy basis. Its derivative is due
entirely to the changing energy basis. If a prepared negative-energy
mode remains on one side of the avoided crossing, a comparison using
the endpoint momenta bounds its final positive-energy weight.
When the closest endpoint momentum is at least twice the transverse
mass, the no-pair probability has a uniform positive lower bound. In a
periodic box the resulting inverse-square estimates sum to a bound
independent of the number of retained far noncrossing modes.
The analysis concerns one transverse channel and a homogeneous
constant-sweep pulse, with preparation and measurement at its endpoints.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- A uniform instantaneous-energy change bound for a normalized
constant-sweep Dirac mode. -/
theorem schwinger_energy_weight_deriv_bound (b k M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    DifferentiableAt ℝ q t ∧ 0 ≤ q t ∧
      |deriv q t| ≤ (b * M / ((k + b * t) ^ 2 + M ^ 2)) * Real.sqrt (q t) := by
  sorry

/-- The energy weight of any normalized Dirac solution changes by at most
the inverse-momentum variation on an interval without a crossing. -/
theorem schwinger_noncrossing_weight_drift (b k M s t : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t)
    (hSide : 0 < k + b * s ∨ k + b * t < 0)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) :
    |schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) -
      schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s)| ≤
      M / (k + b * s) - M / (k + b * t) := by
  sorry

/-- For a mode prepared at zero positive-energy weight, an interval
without a crossing bounds the final weight by the squared inverse
momentum variation. The sign hypotheses require one endpoint on
the positive side or the other endpoint on the negative side. -/
theorem schwinger_noncrossing_energy_weight_bound (b k M s t : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t)
    (hSide : 0 < k + b * s ∨ k + b * t < 0)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) ≤
      (M / (k + b * s) - M / (k + b * t)) ^ 2 := by
  sorry

/-- Far noncrossing modes have positive no-pair weight and a logarithmic
loss bounded by inverse squared distance from the crossing. -/
theorem schwinger_noncrossing_log_loss_bound (b k M s t d : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hd : 2 * M ≤ d)
    (hSide : d ≤ k + b * s ∨ k + b * t ≤ -d)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
    3 / 4 ≤ 1 - q ∧ 0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ 2 * (M / d) ^ 2 := by
  sorry

/-- A finite set of successively spaced longitudinal modes in either far
noncrossing tail has a normalized logarithmic loss bounded independently
of the number of retained modes. In a periodic box the spacing is 2π/L.
The bound vanishes as both duration and longitudinal spacetime volume grow. -/
theorem schwinger_noncrossing_box_log_loss_bound (b M L T d : ℝ) (N : ℕ)
    (hb : 0 < b) (hM : 0 < M) (hL : 0 < L) (hT : 0 < T) (hd : 2 * M ≤ d)
    (k : ℕ → ℝ) (u v : ℕ → ℝ → ℂ)
    (hSide : (∀ j < N, d + 2 * Real.pi / L * (j : ℝ) ≤ k j) ∨
      (∀ j < N, k j + b * T ≤ -(d + 2 * Real.pi / L * (j : ℝ))))
    (hMode : ∀ j < N, IsSchwingerDiracMode b (k j) M (u j) (v j))
    (hNorm : ∀ j < N, ∀ x, Complex.normSq (u j x) + Complex.normSq (v j x) = 1)
    (hPrepare : ∀ j < N, schwingerPositiveEnergyWeight (k j) M (u j 0) (v j 0) = 0) :
    let q := fun j => schwingerPositiveEnergyWeight (k j + b * T) M (u j T) (v j T)
    0 ≤ (∑ j ∈ Finset.range N, -Real.log (1 - q j)) / (L * T) ∧
    (∑ j ∈ Finset.range N, -Real.log (1 - q j)) / (L * T) ≤
      2 * M ^ 2 * (1 / (d ^ 2 * (L * T)) + 1 / (2 * Real.pi * d * T)) := by
  sorry

end Coelestis.QuantumFieldTheory
