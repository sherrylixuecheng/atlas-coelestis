import CoelestisStatements.CriticalPhenomena.IsingPhysicalLeakage

/-!
CP-06. Mean squared column norm of the physical Toeplitz sections.
Each Fourier lag m occurs (N - |m|)₊ times. Parseval and dominated
convergence then give vanishing mean leakage. This trace limit alone
does not control the logarithm of the determinant.
-/

set_option autoImplicit false
open AddCircle Finset Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalBulkMass : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_lag_sum (b : ℤ → ℝ) (N : ℕ) :
    (∑ j ∈ Ico (0 : ℤ) N, ∑ i ∈ Ico (0 : ℤ) N, b (i-j)) =
      ∑' m : ℤ, ((N - m.natAbs : ℕ) : ℝ) * b m := by
  sorry

theorem ising_physical_bulk_mass {k : ℝ} (hk : |k| < 1) :
    Tendsto (fun N : ℕ =>
      (∑ j ∈ Ico (0 : ℤ) N, ∑ i ∈ Ico (0 : ℤ) N,
        ‖unitPeriodFourierCoeff (isingPhysicalSymbol k) (i-j)‖ ^ 2) / N) atTop (𝓝 1) := by
  sorry

end Coelestis.CriticalPhenomena
