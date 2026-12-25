import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space

/-!
# Products of `L²` functions on a product of finite measure spaces (PP-10)

Theory: for finite measure spaces `(α, μ)` and `(β, ν)`, the product `f ⊗ g : (a, b) ↦ f a * g b`
of two complex `L²` functions lies in `L²(μ × ν)`, the map `(f, g) ↦ f ⊗ g` is bilinear, the inner
product factorizes, `⟪f ⊗ g, f' ⊗ g'⟫ = ⟪f, f'⟫ ⟪g, g'⟫`, and the products are total: their linear
span is dense in `L²(μ × ν)`. Totality transfers from the factors: if `S` and `T` have dense spans
in `L²(μ)` and `L²(ν)`, then so do the products `f ⊗ g` with `f ∈ S`, `g ∈ T`. This is the
measure-theoretic step used to build a basis of `L²` on a product (e.g. a torus `T⁴ = T² × T²`)
from bases of the factors in the axial-anomaly development.

Setting and assumptions: arbitrary measurable spaces with finite measures `μ`, `ν`
(`IsFiniteMeasure`); scalars `ℂ`; exponent `2`. No countability or separability hypothesis.

Proof sketch: membership via `‖f a‖² ‖g b‖²` being integrable on the product
(`Integrable.mul_prod`); the inner product via `integral_prod_mul`. For density, an `h` orthogonal
to all products has `∫_{A × B} h = 0` on every measurable rectangle (the indicator of `A × B` is
`1_A ⊗ 1_B`); the measurable sets with `∫_s h = 0` form a Dynkin system (`h` is integrable since
the measures are finite), so by the π-λ theorem every set qualifies and `h = 0` a.e. Transfer uses
continuity of `f ↦ f ⊗ g` and `g ↦ f ⊗ g` (`‖f ⊗ g‖ = ‖f‖ ‖g‖`) and the image of a closure under
a continuous linear map.

Not covered: σ-finite (rather than finite) measures, other exponents `p`, the Hilbert tensor
product isomorphism `L²(μ) ⊗̂ L²(ν) ≅ L²(μ × ν)` as a unitary, and any physics.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyProductL2Space` and are imported here, so
both trees use one copy (names, statements and definitions unchanged): `memLp_lpTensor`,
`lpTensor`, `lpTensor_coeFn`, `inner_lpTensor`, `lpTensor_add_left`, `lpTensor_add_right`,
`lpTensor_smul_left`, `lpTensor_smul_right`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
-- The finite-measure instances are kept on every declaration so all share one setting.
set_option linter.unusedSectionVars false

open MeasureTheory

namespace Coelestis.ParticlePhysics

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The norm of a product is the product of the norms. -/
theorem norm_lpTensor (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ‖lpTensor f g‖ = ‖f‖ * ‖g‖ := by
  sorry

/-- **Products are total.** The span of all products `f ⊗ g` is dense in `L²(μ × ν)`. -/
theorem lpTensor_span_dense :
    (Submodule.span ℂ (Set.range fun fg : Lp ℂ 2 μ × Lp ℂ 2 ν => lpTensor fg.1 fg.2)).topologicalClosure = ⊤ := by
  sorry

/-- Totality transfers: if `S ⊆ L²(μ)` and `T ⊆ L²(ν)` have dense spans, so does
`{f ⊗ g : f ∈ S, g ∈ T}`. -/
theorem lpTensor_span_dense_of_dense {S : Set (Lp ℂ 2 μ)} {T : Set (Lp ℂ 2 ν)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hT : (Submodule.span ℂ T).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.image2 lpTensor S T)).topologicalClosure = ⊤ := by
  sorry

end Coelestis.ParticlePhysics
