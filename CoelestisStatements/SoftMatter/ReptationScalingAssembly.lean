import CoelestisStatements.SoftMatter.ReptationExitTime
import Mathlib

/-! Statement assembled from the human proof route: de Gennes 1971, DOI 10.1063/1.1675789, with Doi–Edwards 1978. Remaining physical derivations are explicit assumptions. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter
open MeasureTheory
open scoped RealInnerProductSpace
variable {Ω E : Type*}

theorem reptation_cubic_and_inverse_square
    (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (u : ℕ → ℝ)
    (hExit : IsTubeExitMean (2 * N) (a ^ 2 * ζ * (N : ℝ) / (2 * θ)) u)
    (r : Fin N → Ω → E) [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω}
    (hInt : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hCorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    u N = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 ∧
      (∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ) / (6 * u N) =
        (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2 := by sorry

end Coelestis.SoftMatter
