import CoelestisStatements.SoftMatter.FixedTubeAbsorption
import CoelestisStatements.SoftMatter.FreelyJointedChain

/-!
# Fixed-tube renewal diffusivity from the exit-time equation (PS-11)

Start a symmetric nearest-neighbor walk in the middle of the fixed tube,
with Rouse-scaled holding time. Take the displacement at renewal to have
the distribution of the end-to-end vector of a chain with uncorrelated
fixed-second-moment bonds. The first-step equation gives a cubic exit
time, and the ideal-chain variance yields inverse-square diffusivity
under the prescribed renewal Einstein ratio. Identification of the renewal
displacement with this chain model and the long-time renewal law are inputs.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory
open scoped RealInnerProductSpace

/-- The first-exit recurrence and coil-scale displacement variance give the fixed-tube powers. -/
theorem reptation_exit_diffusivity {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (u : ℕ → ℝ) (hExit : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u)
    (r : Fin N → Ω → E) (hInt : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hCorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    u N = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 ∧
    (∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ) / (6 * u N) =
      (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2 := by
  sorry

end Coelestis.SoftMatter
