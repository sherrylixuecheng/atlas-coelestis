import CoelestisStatements.CriticalPhenomena.IsingPhysicalLeakage
import CoelestisStatements.CriticalPhenomena.IsingPhysicalDeterminant

/-!
CP-06. Uniform strict bound for finite sections of the ordered Ising symbol.
A nonzero coupling makes the symbol nonconstant. Some nonzero frequency
therefore leaks past an extreme index of every nonempty finite section.
This bound does not identify the infinite-distance limit.
-/

set_option autoImplicit false
open AddCircle Matrix
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalStrictBound : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_physical_nonzero_mode {k : ℝ} (hk : |k| < 1) (hne : k ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ unitPeriodFourierCoeff (isingPhysicalSymbol k) n ≠ 0 := by
  sorry

theorem ising_physical_uniform_bound {k : ℝ} (hk : |k| < 1) (hne : k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset ℤ, S.Nonempty →
      0 < (isingPhysicalSection k S).det.re ∧
      ‖(isingPhysicalSection k S).det‖ ^ 2 ≤ Real.exp (-δ) := by
  sorry

end Coelestis.CriticalPhenomena
