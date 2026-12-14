import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# DD-06 · Thin-film Gaussian and diffusion-couple error-function solutions of Fick's second law
(statement)

**Theory.** Two classical closed-form solutions of Fick's second law `∂c/∂t = D ∂²c/∂x²` with a
constant diffusion coefficient (Crank, *The Mathematics of Diffusion*, ch. 2–3):

1. *Thin film on a half-space.* An amount `M` per unit area deposited at the surface `x = 0` of
   the half-space `x ≥ 0` spreads as `c(t, x) = M/√(π D t) · exp(−x²/(4 D t))`. This profile solves
   the diffusion equation, has zero flux through the surface (`∂c/∂x(t, 0) = 0`), and keeps the
   amount `∫₀^∞ c(t, x) dx = M` for every `t > 0`. It is twice the whole-line point-source kernel
   (the reflection image of the source), which is why the prefactor is `1/√(π D t)` rather than
   `1/√(4 π D t)`.
2. *Diffusion couple.* Two semi-infinite bars with uniform concentrations `c₁` (for `x < 0`) and
   `c₂` (for `x > 0`) joined at `t = 0` give
   `c(t, x) = (c₁ + c₂)/2 + (c₂ − c₁)/2 · erf(x / (2√(D t)))`. This profile solves the diffusion
   equation, tends to `c₁` as `x → −∞` and to `c₂` as `x → +∞` at every `t > 0`, and recovers the
   initial step as `t → 0⁺`: it tends to `c₁` at every `x < 0` and to `c₂` at every `x > 0`.

**Setting.** One space dimension, `D > 0` and `t > 0` as explicit hypotheses. The PDE is stated
pointwise: the time derivative at `(t, x)` (`HasDerivAt` in `t`) equals `D` times the second
`x`-derivative (`deriv (deriv ·)` of the profile at time `t`), together with `C²` smoothness in `x`
so that the second derivative is a genuine one. The thin-film profile is defined on the whole
line; the half-space solution is its restriction to `x ≥ 0`, and the boundary condition is the
statement `HasDerivAt (c t) 0 0`.

**Error function.** Mathlib (at the pinned version) has no real error function, so this file
defines `erf z = (2/√π) ∫₀^z e^{−s²} ds` as an interval integral.

**Not covered here.** Uniqueness of these solutions (which needs growth conditions), the
initial condition in the sense of distributions for the thin film (convergence to `M δ`),
concentration-dependent `D` (Boltzmann–Matano analysis is DD-02), finite or layered geometries,
and the complementary-error-function surface-source solution.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/DefectsDiffusion/DiffusionSolutions.lean` under the same names.
-/

namespace Coelestis.DefectsDiffusion

open Real Set Filter Topology MeasureTheory

/-- The thin-film (instantaneous plane source at a free surface) profile
`c(t, x) = M / √(π D t) · exp(−x² / (4 D t))`. -/
noncomputable def thinFilmProfile (M D t x : ℝ) : ℝ :=
  M / Real.sqrt (π * D * t) * Real.exp (-x ^ 2 / (4 * D * t))

/-- The error function `erf z = (2/√π) ∫₀^z e^{−s²} ds`, defined here because Mathlib has no real
error function at the pinned version. -/
noncomputable def erf (z : ℝ) : ℝ :=
  2 / Real.sqrt π * ∫ s in (0 : ℝ)..z, Real.exp (-s ^ 2)

/-- The diffusion-couple profile
`c(t, x) = (c₁ + c₂)/2 + (c₂ − c₁)/2 · erf(x / (2√(D t)))`. -/
noncomputable def diffusionCoupleProfile (c₁ c₂ D t x : ℝ) : ℝ :=
  (c₁ + c₂) / 2 + (c₂ - c₁) / 2 * erf (x / (2 * Real.sqrt (D * t)))

/-- **Thin film, diffusion equation.** For `D > 0`, `t > 0` the thin-film profile is `C²` in `x`
and satisfies `∂c/∂t = D ∂²c/∂x²` at `(t, x)`. -/
theorem thinFilm_diffusion_equation {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (thinFilmProfile M D t) ∧
      HasDerivAt (fun s => thinFilmProfile M D s x)
        (D * deriv (deriv (thinFilmProfile M D t)) x) t := by
  sorry

/-- **Thin film, impermeable surface.** The concentration gradient vanishes at the surface:
`∂c/∂x (t, 0) = 0`, so no flux crosses `x = 0`. -/
theorem thinFilm_surface_noFlux {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (thinFilmProfile M D t) 0 0 := by
  sorry

/-- **Thin film, conserved amount.** The amount in the half-space is the deposited amount:
`∫₀^∞ c(t, x) dx = M`. -/
theorem thinFilm_integral_Ioi {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), thinFilmProfile M D t x = M := by
  sorry

/-- **Diffusion couple, diffusion equation.** For `D > 0`, `t > 0` the error-function profile is
`C²` in `x` and satisfies `∂c/∂t = D ∂²c/∂x²` at `(t, x)`. -/
theorem diffusionCouple_diffusion_equation {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (diffusionCoupleProfile c₁ c₂ D t) ∧
      HasDerivAt (fun s => diffusionCoupleProfile c₁ c₂ D s x)
        (D * deriv (deriv (diffusionCoupleProfile c₁ c₂ D t)) x) t := by
  sorry

/-- **Diffusion couple, far field on the left.** At every `t > 0`, `c(t, x) → c₁` as `x → −∞`. -/
theorem diffusionCouple_tendsto_atBot {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (diffusionCoupleProfile c₁ c₂ D t) atBot (𝓝 c₁) := by
  sorry

/-- **Diffusion couple, far field on the right.** At every `t > 0`, `c(t, x) → c₂` as
`x → +∞`. -/
theorem diffusionCouple_tendsto_atTop {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (diffusionCoupleProfile c₁ c₂ D t) atTop (𝓝 c₂) := by
  sorry

/-- **Diffusion couple, initial step on the left.** At every `x < 0`, `c(t, x) → c₁` as
`t → 0⁺`. -/
theorem diffusionCouple_tendsto_initial_neg {c₁ c₂ D x : ℝ} (hD : 0 < D) (hx : x < 0) :
    Tendsto (fun t => diffusionCoupleProfile c₁ c₂ D t x) (𝓝[>] 0) (𝓝 c₁) := by
  sorry

/-- **Diffusion couple, initial step on the right.** At every `x > 0`, `c(t, x) → c₂` as
`t → 0⁺`. -/
theorem diffusionCouple_tendsto_initial_pos {c₁ c₂ D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (fun t => diffusionCoupleProfile c₁ c₂ D t x) (𝓝[>] 0) (𝓝 c₂) := by
  sorry

end Coelestis.DefectsDiffusion
