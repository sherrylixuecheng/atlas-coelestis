import CoelestisStatements.CriticalPhenomena.IsingPhysicalSection

/-!
# CP-06 · Determinant cost of Fourier mass outside a finite section

Parseval gives unit mass to every column before the frequency cutoff.
The trace of the compressed Gram matrix measures how much remains.
Applying x ≤ exp(x−1) to each Gram eigenvalue yields a determinant
bound from any single omitted Fourier mode, uniformly in the window.
-/

set_option autoImplicit false
open AddCircle MeasureTheory Matrix Filter
open scoped ComplexConjugate ComplexOrder Matrix
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalLeakage : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_physical_parseval {k : ℝ} (hk : |k| < 1) :
    HasSum (fun n : ℤ => ‖unitPeriodFourierCoeff (isingPhysicalSymbol k) n‖ ^ 2) (1 : ℝ) := by
  sorry

theorem ising_gram_det_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A.det‖ ^ 2 ≤ Real.exp (∑ j, ((∑ i, ‖A i j‖ ^ 2) - 1)) := by
  sorry

theorem ising_column_mass (k : ℝ) (S : Finset ℤ) (j : ↥S)
    (U : Finset ℤ) (hU : ∀ i : ↥S, i.val - j.val ∈ U) :
    (∑ i, ‖isingPhysicalSection k S i j‖ ^ 2) ≤
      ∑ n ∈ U, ‖unitPeriodFourierCoeff (isingPhysicalSymbol k) n‖ ^ 2 := by
  sorry

theorem ising_physical_leakage {k : ℝ} (hk : |k| < 1) (S : Finset ℤ)
    (j : ↥S) (n : ℤ) (hout : n + j.val ∉ S) :
    ‖(isingPhysicalSection k S).det‖ ^ 2 ≤
      Real.exp (-(‖unitPeriodFourierCoeff (isingPhysicalSymbol k) n‖ ^ 2)) := by
  sorry

end Coelestis.CriticalPhenomena
