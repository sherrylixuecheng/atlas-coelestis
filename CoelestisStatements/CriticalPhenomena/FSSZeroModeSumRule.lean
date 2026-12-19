import Mathlib

/-!
# CP-18 · Finite-volume infrared sum rule

For a spin field of fixed total squared norm, Parseval fixes the sum
of the expected mode weights. Subtract the infrared bounds on the
nonconstant modes to bound the constant mode. With the constant mode
normalized by the lattice size the result directly bounds the squared
magnetization in each finite volume. Derivation of the infrared bounds
from reflection positivity and passage to infinite-volume Gibbs states
are separate steps.
-/

open MeasureTheory
open scoped InnerProductSpace
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- Finite-volume zero-mode second moment from Parseval and the
nonzero-mode infrared bounds. `N` is the fixed total squared spin norm. -/
theorem fss_zero_mode_from_ir_bounds {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : OrthonormalBasis ι ℝ E) (zeroMode : ι) (spin : Ω → E)
    (N βinv : ℝ) (gap : ι → ℝ)
    (hspin : ∀ ω, ‖spin ω‖ ^ 2 = N)
    (hint : ∀ i, Integrable (fun ω => ‖⟪b i, spin ω⟫_ℝ‖ ^ 2) μ)
    (hir : ∀ i ≠ zeroMode,
      (∫ ω, ‖⟪b i, spin ω⟫_ℝ‖ ^ 2 ∂μ) ≤ βinv / gap i) :
    N - (∑ i ∈ Finset.univ.erase zeroMode, βinv / gap i) ≤
      ∫ ω, ‖⟪b zeroMode, spin ω⟫_ℝ‖ ^ 2 ∂μ := by
  sorry

end Coelestis.CriticalPhenomena
