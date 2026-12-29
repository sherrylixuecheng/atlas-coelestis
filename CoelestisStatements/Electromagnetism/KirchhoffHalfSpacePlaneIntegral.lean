import Mathlib
import CoelestisStatements.Electromagnetism.KirchhoffHalfSpaceSommerfeld

/-!
# EL-10 · Kirchhoff's half-space integral: vanishing fields and the integral over the whole screen

Scalar, monochromatic diffraction in `ℝ³`, real wavenumber `k`, screen `x₂ = c`, observation
point `p = (x, c + z)` with `z > 0`. `Electromagnetism.KirchhoffHalfSpaceSommerfeld` shows that
the Kirchhoff screen integrals over the rectangles `[-L, L]²` converge to `u(p)` when `u` is `C²`,
solves `Δu + k²u = 0` in the half-space `x₂ ≥ c`, decays like `M/|x|` (`hDecay`) and satisfies the
gradient Sommerfeld condition `|∂ᵢu - ik x̂ᵢ u| = o(1/|x|)` (`hSommerfeld`). This module removes
two restrictions of that result, one at a time.

1. **`hDecay` is weakened to `u → 0`.** The five far faces only need `u(x) → 0` uniformly as
   `|x| → ∞` in the half-space (`hVanish`), not the rate `M/|x|`:
   `kirchhoffScreenRemainder_tendsto_zero_of_vanishing` and
   `kirchhoff_halfspace_screen_tendsto_of_vanishing`. The old hypothesis implies the new one
   (`halfSpace_vanishing_of_decay`).
2. **The rectangle limit becomes an integral over the whole screen plane.** If the Kirchhoff
   integrand of the traces is Lebesgue integrable on the plane, `u(p)` equals the Kirchhoff
   integral over the whole plane (`kirchhoff_halfspace_plane_integral`). Integrability itself is
   derived (`integrable_kirchhoffIntegrand_of_rate`) from the `M/|x|` decay of the trace of `u`
   and the quantitative Sommerfeld rate `|∂₂u - ik x̂₂ u| ≤ C/|x|²` on the screen plane, the
   rate that the far-field expansion `u = e^{ikr}/r (F(x̂) + O(1/r))` of a radiating solution
   gives; `kirchhoff_halfspace_plane_integral_of_rate` combines both.

Proof sketch. (1) With `y = x - p`, `ρ = |y|`, the pointwise bound of the far-face integrand
`|G∂ᵢu - u∂ᵢG| ≤ (ε + δ(2|k||p| + 2))/(2π|x|²)` holds when `|u(x)| ≤ δ`
(`norm_kirchhoffGreenFlux3_le_of_vanishing`, from the `M/|x|` bound with `M = δ|x|`); each far
face of area at most `4L²` then contributes at most `2(ε + δK)/π`. (2) The rectangles increase
to the plane, so the monotone convergence of set integrals identifies the limit, and the limit is
unique. On the plane the integrand is `-4π` times the Green current `G∂₂u - u∂₂G` at the screen
point (`kirchhoffIntegrand_eq_flux`), hence `O(|x|⁻³)` under the rate hypotheses, and
`(1 + |r|)⁻³` is integrable on `ℝ²`.

Not covered: the derivation of the gradient Sommerfeld condition, of `u → 0` and of the
quantitative rates from the radial Sommerfeld condition alone (Wilcox–Atkinson expansion);
oblique incidence; Rayleigh–Sommerfeld forms.

Catalogue: EL-10 (draft toward the half-space Kirchhoff integral). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The decay bound `|u| ≤ M/|x|` in the half-space implies uniform vanishing at infinity. -/
theorem halfSpace_vanishing_of_decay (c : ℝ) (u : E3 → ℂ)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖) :
    ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ := by
  sorry

/-- **Pointwise bound on the Kirchhoff integrand for a vanishing field.** If `|x| ≥ 2|p|`,
`|u(x)| ≤ δ` and `|∂ᵢu(x) - ik (xᵢ/|x|) u(x)| ≤ ε/|x|`, then
`|G(x-p)∂ᵢu(x) - u(x)∂ᵢG(x-p)| ≤ (ε + δ(2|k||p| + 2))/(2π|x|²)`. -/
theorem norm_kirchhoffGreenFlux3_le_of_vanishing (k : ℝ) (u : E3 → ℂ) (p x : E3) (i : Fin 3)
    {δ ε : ℝ} (hx : 0 < ‖x‖) (hp : 2 * ‖p‖ ≤ ‖x‖) (hu : ‖u x‖ ≤ δ)
    (hgrad : ‖kirchhoffPartial3 u i x - (k : ℂ) * Complex.I * ((x i / ‖x‖ : ℝ) : ℂ) * u x‖ ≤
      ε / ‖x‖) :
    ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i x‖ ≤
      (ε + δ * (2 * |k| * ‖p‖ + 2)) / (2 * π * ‖x‖ ^ 2) := by
  sorry

/-- **The five far faces vanish for a field tending to zero.** If `u → 0` uniformly at infinity
in the half-space `x₂ ≥ c` and satisfies the gradient Sommerfeld condition there, the contribution
of the five faces other than the screen face of the box `[-L, L]² × [c, L]` tends to `0` as
`L → ∞`, for every observation point `p`. -/
theorem kirchhoffScreenRemainder_tendsto_zero_of_vanishing (k c : ℝ) (u : E3 → ℂ) (p : E3)
    (hVanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffScreenRemainder k u p (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
      atTop (𝓝 0) := by
  sorry

/-- **Kirchhoff's integral for the half-space, for a field tending to zero.** Let `u` be `C²` on
`ℝ³`, solve `Δu + k²u = 0` in the half-space `x₂ ≥ c`, tend to `0` uniformly at infinity there
and satisfy the gradient Sommerfeld radiation condition there. Then for every observation point
`(x, c + z)`, `z > 0`, the Kirchhoff screen integrals of the exact traces of `u` and `∂₂u` over
the rectangles `[-L, L]²` converge to `u(x, c + z)` as `L → ∞`. -/
theorem kirchhoff_halfspace_screen_tendsto_of_vanishing (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hVanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffField k z (screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
        (fun r => u (screenPoint3 c r)) (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x)
      atTop (𝓝 (u (screenPoint3 (c + z) x))) := by
  sorry

/-- A screen point `r` lies in the rectangle `[-L, L]²` exactly when both coordinates do. -/
theorem mem_screenRect_halfSpaceBox (c L : ℝ) (r : ScreenPlane) :
    r ∈ screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L) ↔ |r 0| ≤ L ∧ |r 1| ≤ L := by
  sorry

/-- **The rectangle integrals converge to the integral over the whole screen** when the
Kirchhoff integrand is Lebesgue integrable on the plane. -/
theorem tendsto_kirchhoffField_halfSpaceRect (k z c : ℝ) (U dU : ScreenPlane → ℂ)
    (x : ScreenPlane) (hInt : Integrable (kirchhoffIntegrand k z U dU x)) :
    Tendsto (fun L : ℝ =>
      kirchhoffField k z (screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L)) U dU x)
      atTop (𝓝 (kirchhoffField k z univ U dU x)) := by
  sorry

/-- **Kirchhoff's integral over the whole screen plane.** Under the hypotheses of
`kirchhoff_halfspace_screen_tendsto_of_vanishing`, if the Kirchhoff integrand of the traces is
integrable on the screen plane, then `u(x, c + z)` is the Kirchhoff integral of the traces of
`u` and `∂₂u` over the whole plane `x₂ = c`. -/
theorem kirchhoff_halfspace_plane_integral (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hVanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖)
    (hInt : Integrable (kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x)) :
    u (screenPoint3 (c + z) x) =
      kirchhoffField k z univ (fun r => u (screenPoint3 c r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x := by
  sorry

/-- On the screen plane the Kirchhoff integrand is `-4π` times the Green current
`G∂₂u - u∂₂G` at the screen point, with `G` centred at the observation point. -/
theorem kirchhoffIntegrand_eq_flux (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ) (x r : ScreenPlane) :
    kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x r =
      -(4 * π : ℂ) * kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - screenPoint3 (c + z) x))
        u 2 (screenPoint3 c r) := by
  sorry

/-- The screen point `(r, c)` is continuous in `r`. -/
theorem continuous_screenPoint3 (c : ℝ) : Continuous (screenPoint3 c) := by
  sorry

/-- A screen point is at least as far from the origin as its planar coordinate. -/
theorem norm_le_norm_screenPoint3 (c : ℝ) (r : ScreenPlane) : ‖r‖ ≤ ‖screenPoint3 c r‖ := by
  sorry

/-- **Integrability of the Kirchhoff integrand on the whole screen.** If `u` is `C¹`, its trace
on the screen plane decays like `M/|x|` and its normal derivative satisfies the quantitative
Sommerfeld rate `|∂₂u - ik x̂₂ u| ≤ C/|x|²` there, the Kirchhoff integrand of the traces is
`O(|r|⁻³)` and hence Lebesgue integrable on the plane. -/
theorem integrable_kirchhoffIntegrand_of_rate (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 1 u)
    (hDecay : ∃ M R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖u (screenPoint3 c r)‖ ≤ M / ‖screenPoint3 c r‖)
    (hRate : ∃ C R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖kirchhoffPartial3 u 2 (screenPoint3 c r) - (k : ℂ) * Complex.I *
          ((screenPoint3 c r 2 / ‖screenPoint3 c r‖ : ℝ) : ℂ) * u (screenPoint3 c r)‖ ≤
        C / ‖screenPoint3 c r‖ ^ 2) :
    Integrable (kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x) := by
  sorry

/-- **Kirchhoff's integral over the whole screen plane, with integrability derived.** Let `u` be
`C²` on `ℝ³`, solve `Δu + k²u = 0` in the half-space `x₂ ≥ c`, decay like `M/|x|` and satisfy the
gradient Sommerfeld condition there, and let its normal derivative satisfy the quantitative rate
`|∂₂u - ik x̂₂ u| ≤ C/|x|²` on the screen plane. Then `u(x, c + z)` is the Kirchhoff integral of
the traces of `u` and `∂₂u` over the whole plane `x₂ = c`. -/
theorem kirchhoff_halfspace_plane_integral_of_rate (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖)
    (hRate : ∃ C R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖kirchhoffPartial3 u 2 (screenPoint3 c r) - (k : ℂ) * Complex.I *
          ((screenPoint3 c r 2 / ‖screenPoint3 c r‖ : ℝ) : ℂ) * u (screenPoint3 c r)‖ ≤
        C / ‖screenPoint3 c r‖ ^ 2) :
    u (screenPoint3 (c + z) x) =
      kirchhoffField k z univ (fun r => u (screenPoint3 c r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x := by
  sorry

end Coelestis.Electromagnetism
