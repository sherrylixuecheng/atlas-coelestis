import CoelestisStatements.CriticalPhenomena.IsingPhysicalSection

/-!
# CP-06 · Positive determinants on all finite ordered-phase Fourier windows

Interpolate the coupling from zero, keeping the actual physical branch.
Unit modulus gives a constant integrable envelope. The real determinant
cannot change sign along the path because every compression is injective.
This does not infer the limiting constant by squaring a compression.
-/

set_option autoImplicit false
open AddCircle MeasureTheory Matrix Set Filter
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalDeterminant : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_physical_coeff_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (p : T → ℝ) (hp : Continuous p) (h : ∀ t, |p t| < 1) (n : ℤ) :
    Continuous (fun t => unitPeriodFourierCoeff (isingPhysicalSymbol (p t)) n) := by
  sorry

theorem ising_physical_det_positive {k : ℝ} (hk : |k| < 1) (S : Finset ℤ) :
    0 < (isingPhysicalSection k S).det.re := by
  sorry

end Coelestis.CriticalPhenomena
