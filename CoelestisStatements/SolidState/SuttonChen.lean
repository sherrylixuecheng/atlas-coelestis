import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# SS-27 · Equilibrium dilation of a fixed Sutton–Chen shell

A nonempty finite index type represents the fixed neighbors of one site. Their radii are
positive, as are the energy scale `ε`, length scale `a` and embedding coefficient `c`.
The real exponents satisfy `n > m > 0`. The pair contribution includes the per-site factor
`1/2`. Factoring out the uniform dilation gives a difference of two powers with positive
coefficients. The derivative changes sign exactly once, giving a strict global minimum
among positive dilations. The shell membership is fixed throughout.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.SolidState

/-- Inverse-power sum over the fixed shell after dilation by `s`. -/
noncomputable def suttonChenShellSum {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (a p s : ℝ) : ℝ :=
  ∑ i, (a / (s * r i)) ^ p

/-- Per-site Sutton–Chen energy, with half the pair sum and the square-root embedding term. -/
noncomputable def suttonChenEnergy {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε a c n m s : ℝ) : ℝ :=
  ε / 2 * suttonChenShellSum r a n s - ε * c * Real.sqrt (suttonChenShellSum r a m s)

/-- Coefficient of the repulsive power in the reduced energy. -/
noncomputable def suttonChenPairCoeff {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε a n : ℝ) : ℝ :=
  ε / 2 * suttonChenShellSum r a n 1

/-- Coefficient of the attractive power in the reduced energy. -/
noncomputable def suttonChenEmbeddingCoeff {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε a c m : ℝ) : ℝ :=
  ε * c * Real.sqrt (suttonChenShellSum r a m 1)

/-- A positive dilation pulls one power from each shell sum and half a power from its square root. -/
theorem suttonChen_energy_dilation {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {ε a c n m s : ℝ} (hr : ∀ i, 0 < r i)
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    0 < suttonChenPairCoeff r ε a n ∧
    0 < suttonChenEmbeddingCoeff r ε a c m ∧
    suttonChenEnergy r ε a c n m s =
      suttonChenPairCoeff r ε a n * s ^ (-n) -
        suttonChenEmbeddingCoeff r ε a c m * s ^ (-(m / 2)) := by
  sorry

/-- The unique positive equilibrium dilation obeys the power identity and minimizes the energy
strictly over all other positive dilations. -/
theorem suttonChen_equilibrium_dilation {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {ε a c n m : ℝ} (hr : ∀ i, 0 < r i)
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) (hmn : m < n) :
    ∃! s₀ : ℝ, 0 < s₀ ∧
      s₀ ^ (n - m / 2) =
        2 * n * suttonChenPairCoeff r ε a n / (m * suttonChenEmbeddingCoeff r ε a c m) ∧
      ∀ s : ℝ, 0 < s → s ≠ s₀ →
        suttonChenEnergy r ε a c n m s₀ < suttonChenEnergy r ε a c n m s := by
  sorry

end Coelestis.SolidState
