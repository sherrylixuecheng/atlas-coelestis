import Mathlib
import CoelestisStatements.Electromagnetism.KirchhoffScreenFresnel

/-!
# EL-10 · The five far faces of the Kirchhoff box vanish under the Sommerfeld condition

Scalar, monochromatic diffraction in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`), real wavenumber `k`.
The screen is the plane `x₂ = c`; the diffracted field `u` lives in the half-space `x₂ ≥ c`.
EL-63 (`kirchhoff_box_screen_representation`) writes `u(x₀)` as the Kirchhoff screen integral
over the bottom face of a box plus the explicit contribution `kirchhoffScreenRemainder` of the
five other faces. This module takes the boxes `[-L, L] × [-L, L] × [c, L]`
(`halfSpaceBoxLower c L`, `halfSpaceBoxUpper L`) and shows that the five-face contribution tends
to `0` as `L → ∞`, so that `u(x₀)` is the limit of the screen integrals over the growing
rectangles `[-L, L]²`: Kirchhoff's integral for the half-space.

Setting and assumptions (all explicit hypotheses).
* `hDecay`: `|u(x)| ≤ M/|x|` for `|x| ≥ R₀` in the half-space.
* `hSommerfeld`: the Sommerfeld radiation condition in gradient (componentwise) form,
  `|∂ᵢu(x) - ik (xᵢ/|x|) u(x)| = o(1/|x|)` uniformly in the half-space.
  The gradient form is needed because the far faces of a box are not orthogonal to the radial
  direction; the purely radial condition `∂ᵣu - iku = o(1/r)` does not control `∂ₙu` on a box
  face pointwise.
* For the representation itself (as in EL-63): `u` is `C²` on `ℝ³` and solves `Δu + k²u = 0` at
  every point of the half-space.

Proof sketch. With `y = x - x₀`, `ρ = |y|`, `G = e^{ikρ}/(4πρ)` and
`∂ᵢG = (ik - 1/ρ) G yᵢ/ρ` (`kirchhoffPartial3_green_shift`),
`G∂ᵢu - u∂ᵢG = G(∂ᵢu - ik x̂ᵢ u) + ik G u (x̂ᵢ - ŷᵢ) + u G ŷᵢ/ρ`. For `|x| ≥ 2|x₀|` one has
`ρ ≥ |x|/2`, `|x̂ᵢ - ŷᵢ| ≤ 2|x₀|/|x|`, so the integrand is at most
`(ε + M(2|k||x₀| + 2)/|x|)/(2π|x|²)` (`norm_kirchhoffGreenFlux3_le_of_sommerfeld`). Every point
of the five far faces has `|x| ≥ L`, and each face has area at most `4L²`, so each face
contributes at most `2(ε + M(2|k||x₀|+2)/L)/π`. Neither integrability nor regularity is needed
for this bound.

Not covered: the derivation of the gradient form and of the `O(1/r)` bound from the radial
Sommerfeld condition alone (Wilcox–Atkinson expansion or a Rellich/power-balance argument as in
EL-45); integrability of the traces on the whole screen plane (the limit is taken along growing
rectangles, not as an improper integral); oblique incidence; Rayleigh–Sommerfeld forms.

Catalogue: EL-10 (draft toward the half-space Kirchhoff integral). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Lower corner `(-L, -L, c)` of the half-space box above the screen `x₂ = c`. -/
def halfSpaceBoxLower (c L : ℝ) : Fin 3 → ℝ := ![-L, -L, c]

/-- Upper corner `(L, L, L)` of the half-space box. -/
def halfSpaceBoxUpper (L : ℝ) : Fin 3 → ℝ := ![L, L, L]

/-- Coordinate derivative of the translated outgoing Green function:
`∂ᵢG(x - p) = (ik - 1/ρ) G(x - p) (x - p)ᵢ/ρ` with `ρ = |x - p|`. -/
theorem kirchhoffPartial3_green_shift (k : ℝ) (p x : E3) (hx : x ≠ p) (i : Fin 3) :
    kirchhoffPartial3 (fun y => kirchhoffGreen3 k (y - p)) i x =
      ((k : ℂ) * Complex.I - 1 / ((‖x - p‖ : ℝ) : ℂ)) * kirchhoffGreen3 k (x - p) *
        (((x - p) i / ‖x - p‖ : ℝ) : ℂ) := by
  sorry

/-- Coordinates of a unit-vector difference: `|xᵢ/|x| - yᵢ/|y|| ≤ 2|x - y|/|x|`. -/
theorem abs_unit_coord_sub_le (x y : E3) (i : Fin 3) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    |x i / ‖x‖ - y i / ‖y‖| ≤ 2 * ‖x - y‖ / ‖x‖ := by
  sorry

/-- The norm of the outgoing Green function: `|G(y)| = 1/(4π|y|)`. -/
theorem norm_kirchhoffGreen3 (k : ℝ) (y : E3) : ‖kirchhoffGreen3 k y‖ = 1 / (4 * π * ‖y‖) := by
  sorry

/-- **Pointwise bound on the Kirchhoff integrand far from the source point.** If
`|x| ≥ 2|p|`, `|u(x)| ≤ M/|x|` and `|∂ᵢu(x) - ik (xᵢ/|x|) u(x)| ≤ ε/|x|`, then
`|G(x-p)∂ᵢu(x) - u(x)∂ᵢG(x-p)| ≤ (ε + M(2|k||p| + 2)/|x|)/(2π|x|²)`. -/
theorem norm_kirchhoffGreenFlux3_le_of_sommerfeld (k : ℝ) (u : E3 → ℂ) (p x : E3) (i : Fin 3)
    {M ε : ℝ} (hx : 0 < ‖x‖) (hp : 2 * ‖p‖ ≤ ‖x‖) (hu : ‖u x‖ ≤ M / ‖x‖)
    (hgrad : ‖kirchhoffPartial3 u i x - (k : ℂ) * Complex.I * ((x i / ‖x‖ : ℝ) : ℂ) * u x‖ ≤
      ε / ‖x‖) :
    ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i x‖ ≤
      (ε + M * (2 * |k| * ‖p‖ + 2) / ‖x‖) / (2 * π * ‖x‖ ^ 2) := by
  sorry

/-- A face integral is bounded by a pointwise bound on the face times the face area. -/
theorem norm_kirchhoffBoxFace_le (k : ℝ) (u : E3 → ℂ) (p : E3) (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (i : Fin 3) (v : ℝ) (hv : v ∈ Icc (a i) (b i)) (C : ℝ)
    (hC : ∀ y : Fin 3 → ℝ, y ∈ Icc a b → y i = v →
      ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i (WithLp.toLp 2 y)‖ ≤ C) :
    ‖kirchhoffBoxFace k u p a b i v‖ ≤
      C * ∏ j : Fin 2, (b (i.succAbove j) - a (i.succAbove j)) := by
  sorry

/-- Every side of the half-space box `[-L, L]² × [c, L]` lies in `[0, 2L]` when `|c| ≤ L`. -/
theorem halfSpaceBox_side (c L : ℝ) (hcL : |c| ≤ L) (j : Fin 3) :
    0 ≤ halfSpaceBoxUpper L j - halfSpaceBoxLower c L j ∧
      halfSpaceBoxUpper L j - halfSpaceBoxLower c L j ≤ 2 * L := by
  sorry

/-- **The five far faces vanish.** Under the decay bound `|u| ≤ M/|x|` and the gradient
Sommerfeld condition in the half-space `x₂ ≥ c`, the contribution of the five faces other than
the screen face of the box `[-L, L]² × [c, L]` tends to `0` as `L → ∞`, for every observation
point `p`. -/
theorem kirchhoffScreenRemainder_tendsto_zero (k c : ℝ) (u : E3 → ℂ) (p : E3)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffScreenRemainder k u p (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
      atTop (𝓝 0) := by
  sorry

/-- **Kirchhoff's integral for the half-space.** Let `u` be `C²` on `ℝ³`, solve `Δu + k²u = 0`
in the half-space `x₂ ≥ c`, decay like `M/|x|` and satisfy the gradient Sommerfeld radiation
condition there. Then for every observation point `(x, c + z)`, `z > 0`, the Kirchhoff screen
integrals of the exact traces of `u` and `∂₂u` over the rectangles `[-L, L]²` of the screen
`x₂ = c` converge to `u(x, c + z)` as `L → ∞`. -/
theorem kirchhoff_halfspace_screen_tendsto (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffField k z (screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
        (fun r => u (screenPoint3 c r)) (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x)
      atTop (𝓝 (u (screenPoint3 (c + z) x))) := by
  sorry

end Coelestis.Electromagnetism
