import Coelestis.CriticalPhenomena.FSSZeroModeSumRule
import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz

/-! CP-18 finite reflection-positive infrared assembly.

This is a finite-mode theorem.  A finite reflection kernel with nonnegative
couplings supplies the positivity certificate, while the nonzero-mode
infrared estimates and Parseval give the zero-mode bound.  No O(N) continuum,
thermodynamic limit, or spontaneous-magnetization claim is included.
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
  constructor
  · exact fss_zero_mode_from_ir_bounds b zeroMode spin N βinv gap hspin hint hir
  · intro a
    exact fss_reflection_quadratic_nonneg S J hJ u a

end Coelestis.CriticalPhenomena
