import CoelestisStatements.DefectsDiffusion.Darken
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boltzmann similarity and the Boltzmann–Matano analysis (DD-02)

A diffusion couple: two pieces of an alloy with different compositions are joined at `x = 0` at
time `t = 0` and annealed. Along the diffusion direction the concentration `c(t, x)` obeys Fick's
second law with a concentration-dependent diffusion coefficient,
`∂c/∂t = ∂/∂x (D(c) ∂c/∂x)`, written here as `∂c/∂t = −∂J/∂x` with the Fick flux
`J = −D(c) ∂c/∂x` (DD-07 `intrinsicFlux`, evaluated with the position-dependent coefficient
`x ↦ D(c(t, x))`).

**Boltzmann similarity.** Look for solutions that depend on `x` and `t` only through
`η = x/√t`: `c(t, x) = f(x/√t)` (`similarityProfile f t x`). By the chain rule
`∂c/∂t = −(η/2) f′(η)/t` and `∂/∂x (D(c) ∂c/∂x) = (D(f) f′)′(η)/t`, so the partial differential
equation for `t > 0` is equivalent to the ordinary differential equation
`−(η/2) f′(η) = (D(f) f′)′(η)` (DD-02.1 `boltzmann_similarity_iff`).

**Boltzmann–Matano.** Integrate the ordinary differential equation from `−∞` to `η*`. If the flux
`D(f) f′` vanishes far into the left-hand end member (`η → −∞`) and `η f′` is integrable there,
then `D(f(η*)) f′(η*) = −½ ∫_{−∞}^{η*} η f′(η) dη` (DD-02.2 `matano_flux_eq`). In laboratory
variables at one annealing time `t > 0` this is the formula used to read `D(c)` off a measured
profile, `J(t, x*) = −D(c) ∂c/∂x |_{x*} = (1/(2t)) ∫_{−∞}^{x*} x ∂c/∂x dx`
(DD-02.3 `boltzmann_matano`); dividing by `−∂c/∂x` gives
`D(c*) = −(1/(2t)) (dx/dc)|_{c*} ∫_{c_L}^{c*} x dc` for a monotone profile.
If the flux also vanishes for `η → +∞` and `η f′` is integrable on the whole line, then
`∫_{−∞}^{∞} η f′(η) dη = 0` (DD-02.4 `matano_plane`): the origin `x = 0` of the similarity
variable is the Matano plane, defined by `∫_{c_L}^{c_R} x dc = 0`.

Assumptions (all explicit hypotheses): `f` differentiable; the similarity flux
`η ↦ D(f(η)) f′(η)` differentiable; for the Matano results, the flux tends to `0` at the
relevant end(s) and `η f′` (or `x ∂c/∂x`) is integrable on the half-line or line. `D` is any real
function of the concentration; no sign or continuity condition on `D` is needed. The end
concentrations `c_L`, `c_R` (limits of `f` at `∓∞`) enter only through the vanishing of the flux.

Not covered: existence or uniqueness of similarity solutions for a given `D(c)` and given end
concentrations; that the initial step profile forces the similarity form; the change of variables
from `∫ η f′(η) dη` to `∫ x dc` (which needs `f` monotone and is stated only in words); the
equal-area form of the Matano plane `∫_{−∞}^{x_M} (c − c_L) dx = ∫_{x_M}^{∞} (c_R − c) dx`;
volume changes and the Sauer–Freise / den Broeder variants; Kirkendall marker motion (DD-07);
more than one dimension and more than two components.

Proof sketch: chain rule for `f(x/√t)` in `x` and in `t`; the flux of the profile at time `t`
is `F(x/√t)/√t` with `F = D(f) f′`, so its `x`-derivative is `F′(x/√t)/t`. For the converse take
`t = 1`, `x = η`. The Matano formulas are the improper fundamental theorem of calculus
(Mathlib `integral_Iic_of_hasDerivAt_of_tendsto'`, `integral_of_hasDerivAt_of_tendsto`) applied
to `F` with `F′ = −(η/2) f′`, and in laboratory variables to the profile flux.

This file is a statement only: every proof is `sorry` (the proofs are in
`Coelestis/DefectsDiffusion/BoltzmannMatano.lean`).

Catalogue id: DD-02 (depends on CE-06, Fick's laws; reuses DD-07 `intrinsicFlux`).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Filter Topology MeasureTheory Set

/-- Boltzmann similarity profile `c(t, x) = f(x/√t)` built from a profile `f` of the similarity
variable `η = x/√t` (meaningful for `t > 0`). -/
noncomputable def similarityProfile (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (x / Real.sqrt t)

/-- DD-02.1 (Boltzmann similarity). For differentiable `f` with differentiable similarity flux
`η ↦ D(f(η)) f′(η)`, the profile `c(t, x) = f(x/√t)` satisfies the nonlinear diffusion equation
`∂c/∂t = −∂J/∂x`, `J = −D(c) ∂c/∂x`, at every `t > 0` and every `x` if and only if `f` satisfies
the Boltzmann ordinary differential equation `−(η/2) f′(η) = (D(f) f′)′(η)` for every `η`. -/
theorem boltzmann_similarity_iff {D f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η)) :
    (∀ t > 0, ∀ x, deriv (fun s => similarityProfile f s x) t =
        -deriv (intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t)) x) ↔
      ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η := by
  sorry

/-- DD-02.2 (Boltzmann–Matano, similarity variable). If `f` solves the Boltzmann equation, its
flux `D(f) f′` tends to `0` as `η → −∞` and `η f′(η)` is integrable on `(−∞, η*]`, then
`D(f(η*)) f′(η*) = −½ ∫_{−∞}^{η*} η f′(η) dη`. -/
theorem matano_flux_eq {D f : ℝ → ℝ}
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η))
    (hode : ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η)
    (hlim : Tendsto (fun η => D (f η) * deriv f η) atBot (𝓝 0)) (ηs : ℝ)
    (hint : IntegrableOn (fun η => η * deriv f η) (Iic ηs)) :
    D (f ηs) * deriv f ηs = -(1 / 2) * ∫ η in Iic ηs, η * deriv f η := by
  sorry

/-- DD-02.3 (Boltzmann–Matano, laboratory variables). Under the hypotheses of DD-02.2, at an
annealing time `t > 0` the Fick flux of the profile `c(t, x) = f(x/√t)` at `x*` is
`J(t, x*) = −D(c) ∂c/∂x = (1/(2t)) ∫_{−∞}^{x*} x ∂c/∂x dx`, provided `x ∂c/∂x` is integrable on
`(−∞, x*]`. -/
theorem boltzmann_matano {D f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η))
    (hode : ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η)
    (hlim : Tendsto (fun η => D (f η) * deriv f η) atBot (𝓝 0)) {t : ℝ} (ht : 0 < t) (xs : ℝ)
    (hint : IntegrableOn (fun x => x * deriv (similarityProfile f t) x) (Iic xs)) :
    intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t) xs =
      1 / (2 * t) * ∫ x in Iic xs, x * deriv (similarityProfile f t) x := by
  sorry

/-- DD-02.4 (Matano plane). If `f` solves the Boltzmann equation, its flux `D(f) f′` tends to `0`
at both ends and `η f′(η)` is integrable on the whole line, then `∫ η f′(η) dη = 0`: the origin of
the similarity variable is the Matano plane. -/
theorem matano_plane {D f : ℝ → ℝ}
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η))
    (hode : ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η)
    (hbot : Tendsto (fun η => D (f η) * deriv f η) atBot (𝓝 0))
    (htop : Tendsto (fun η => D (f η) * deriv f η) atTop (𝓝 0))
    (hint : Integrable (fun η => η * deriv f η)) :
    ∫ η, η * deriv f η = 0 := by
  sorry

end Coelestis.DefectsDiffusion
