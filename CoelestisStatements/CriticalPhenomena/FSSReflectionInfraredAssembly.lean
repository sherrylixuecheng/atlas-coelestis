import CoelestisStatements.CriticalPhenomena.FSSZeroModeSumRule
import CoelestisStatements.CriticalPhenomena.FSSReflectionCauchySchwarz

/-! CP-18 finite reflection-positive infrared assembly.

The finite graph has a finite mode set and a finite coupling set. Nonnegative
couplings make the reflected exponential kernel positive semidefinite. Given
Parseval and infrared bounds for every nonzero mode, the zero-mode second
moment obeys the stated finite-volume sum rule. This excludes general O(N)
long-range order and all thermodynamic-limit assertions.
-/
set_option autoImplicit false
open MeasureTheory
open Matrix
open scoped BigOperators InnerProductSpace Matrix
namespace Coelestis.CriticalPhenomena

theorem fss_reflection_infrared_assembly
    {Ω ι E κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : OrthonormalBasis ι ℝ E) (zeroMode : ι) (spin : Ω → E)
    (N βinv : ℝ) (gap : ι → ℝ)
    (S : Finset κ) (J : κ → ℝ) (u : κ → ι → ℝ)
    (hJ : ∀ k ∈ S, 0 ≤ J k)
    (hspin : ∀ ω, ‖spin ω‖ ^ 2 = N)
    (hint : ∀ i, Integrable (fun ω => ‖⟪b i, spin ω⟫_ℝ‖ ^ 2) μ)
    (hir : ∀ i ≠ zeroMode,
      (∫ ω, ‖⟪b i, spin ω⟫_ℝ‖ ^ 2 ∂μ) ≤ βinv / gap i) :
    (N - (∑ i ∈ Finset.univ.erase zeroMode, βinv / gap i) ≤
      ∫ ω, ‖⟪b zeroMode, spin ω⟫_ℝ‖ ^ 2 ∂μ) ∧
    (∀ a : ι → ℝ, 0 ≤ a ⬝ᵥ ((Matrix.of fun i j =>
      Real.exp (∑ k ∈ S, J k * (u k i * u k j))) *ᵥ a)) := by
  sorry

end Coelestis.CriticalPhenomena
