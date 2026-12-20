import Coelestis.SoftMatter.ReptationScalingAssembly

/-!
# PS-11 child · Prescribed fixed-tube renewal model (proof)

The theorem is deliberately conditional on the exit-mean equation, the
Rouse-scaled holding-time prescription, and the centered covariance data.
-/
set_option autoImplicit false
namespace Coelestis.SoftMatter
open MeasureTheory
open scoped RealInnerProductSpace

/-- Exact cubic exit time and inverse-square renewal diffusivity under the prescribed model. -/
theorem fixed_tube_renewal_model
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (u : ℕ → ℝ)
    (hExit : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u)
    (r : Fin N → Ω → E)
    (hInt : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hCorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    u N = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 ∧
      (∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ) / (6 * u N) =
        (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2 := by
  exact reptation_cubic_and_inverse_square N hN a b ζ θ ha hζ hθ u hExit r hInt hCorr

end Coelestis.SoftMatter
