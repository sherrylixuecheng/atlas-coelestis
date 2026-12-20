import CoelestisStatements.SoftMatter.ReptationScalingAssembly

/-!
# PS-11 child · Prescribed fixed-tube renewal model (statement)

This is the finite, assumption-based renewal model only.  The tube has `2*N`
unit steps to its absorbing ends, the supplied exit-mean equation uses the
Rouse-scaled holding time, and independent centered renewal increments have
the supplied covariance.  Under these explicit inputs the model gives an
exact `N^3` exit-time factor and an `N^(-2)` renewal diffusivity factor.
No continuum polymer derivation, constraint release, contour-length
fluctuations or experimental exponent is asserted here.
-/
set_option autoImplicit false
namespace Coelestis.SoftMatter
open MeasureTheory
open scoped RealInnerProductSpace

/-- Exact powers in the prescribed fixed-tube renewal model for PS-11. -/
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
  sorry

end Coelestis.SoftMatter
