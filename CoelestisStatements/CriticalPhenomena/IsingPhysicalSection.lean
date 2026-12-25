import CoelestisStatements.CriticalPhenomena.IsingOrderedCompression

/-!
# CP-06 · The actual finite Ising Toeplitz determinant

Work with the physical square root, on any finite set of frequencies.
Identify the matrix action with Fourier compression and use the strict
accretivity result to exclude singularity. Reflection makes the entries
real even though the matrix need not be symmetric.
-/

set_option autoImplicit false
open AddCircle MeasureTheory Matrix
open scoped ComplexConjugate Matrix
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalSection : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

noncomputable def isingPhysicalSymbol (k : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  Complex.exp (isingDiagonalLogSymbol k x)

noncomputable def isingPhysicalSection (k : ℝ) (S : Finset ℤ) : Matrix (↥S) (↥S) ℂ :=
  Matrix.of fun i j => unitPeriodFourierCoeff (isingPhysicalSymbol k) (i.val - j.val)

theorem ising_physical_shift (k : ℝ) (i j : ℤ) :
    unitPeriodFourierCoeff (fun x => isingPhysicalSymbol k x * AddCircle.fourier j x) i =
      unitPeriodFourierCoeff (isingPhysicalSymbol k) (i-j) := by
  sorry

theorem ising_physical_action {k : ℝ} (hk : |k| < 1) (S : Finset ℤ)
    (c : ℤ → ℂ) (i : ↥S) :
    (isingPhysicalSection k S *ᵥ (fun j => c j.val)) i =
      unitPeriodFourierCoeff (fun x => isingPhysicalSymbol k x *
        (∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ)) x) i.val := by
  sorry

theorem ising_physical_det_ne_zero {k : ℝ} (hk : |k| < 1) (S : Finset ℤ) :
    (isingPhysicalSection k S).det ≠ 0 := by
  sorry

theorem ising_physical_coeff_real {k : ℝ} (hk : |k| < 1) (n : ℤ) :
    conj (unitPeriodFourierCoeff (isingPhysicalSymbol k) n) =
      unitPeriodFourierCoeff (isingPhysicalSymbol k) n := by
  sorry

theorem ising_physical_det_real {k : ℝ} (hk : |k| < 1) (S : Finset ℤ) :
    (isingPhysicalSection k S).det.im = 0 := by
  sorry

theorem ising_physical_section_zero (S : Finset ℤ) :
    isingPhysicalSection 0 S = 1 := by
  sorry

end Coelestis.CriticalPhenomena
