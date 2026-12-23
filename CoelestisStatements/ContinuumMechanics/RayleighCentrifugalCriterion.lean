import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Rayleigh's circulation criterion for swirling flows (axisymmetric normal modes)

An inviscid, incompressible swirling flow with angular velocity `Ω(r)` fills the annular gap
`R₁ ≤ r ≤ R₂` (`0 < R₁`) between two coaxial cylinders. Axisymmetric normal-mode perturbations
`∝ e^{σt + ikz}` with axial wavenumber `k ≠ 0` have a radial-velocity amplitude `v(r)` obeying
the linearized Euler equations, which reduce to the radial eigenvalue problem
`D D_* v − k² v = (k²/σ²) Φ(r) v`, `D = d/dr`, `D_* = d/dr + 1/r`, written out as
`v'' + v'/r − v/r² − k² v = (k²/σ²) Φ v`,
with Rayleigh's discriminant `Φ(r) = r⁻³ d(r²Ω)²/dr` (`rayleighDiscriminant`) and the
impermeability conditions `v(R₁) = v(R₂) = 0`. Here `σ²` is a real parameter `σ2`.

Setting and assumptions, each an explicit hypothesis:
* `hR₁ : 0 < R₁`, `hR : R₁ ≤ R₂`: the annular gap.
* `hv`, `hv'`, `hv''c`: `v` is twice differentiable on `[R₁, R₂]` with continuous `v''`.
* `hInner`, `hOuter`: no radial flow through the cylinder walls.
* `hk : k ≠ 0`: a genuinely axially varying mode.
* `hMode`: the radial eigenvalue equation above, on `[R₁, R₂]`.
* `hRayleigh`: **Rayleigh's condition**, the squared circulation `(r²Ω)²` does not decrease
  outward, `d(r²Ω)²/dr ≥ 0` on `[R₁, R₂]`.
* `hNontrivial`: the mode is not zero, `∫_{R₁}^{R₂} r v² dr ≠ 0`.

Result: `rayleigh_centrifugal_stable`: under these hypotheses `σ² ≤ 0`, so no real axisymmetric
mode grows exponentially. Its contrapositive `rayleigh_growing_mode_trivial` says that a mode with
`σ² > 0` has `∫ r v² = 0`.

Version: sufficient condition for stability, inviscid flow, axisymmetric modes with real
eigenfunction `v` and real `σ²`, between two cylinders. The radial equation is taken as a
hypothesis (its derivation from the linearized Euler equations is in the standard texts and is
not reproduced here).

Proof sketch. Multiply the equation by `r v` and integrate. Since `d(r v)/dr = r D_* v`,
integration by parts with `v(R₁) = v(R₂) = 0` gives `∫ r v D(D_* v) = −∫ r (D_* v)² ≤ 0`. If
`σ² > 0`, the right side of the mode equation makes `r v D(D_* v) ≥ k² r v²` pointwise, so
`k² ∫ r v² ≤ 0`, forcing `∫ r v² = 0`.

Not covered: the converse (instability when `(r²Ω)²` decreases somewhere, which needs a
variational or WKB argument), complex eigenfunctions and complex `σ²` (for this self-adjoint
problem they reduce to the real case), non-axisymmetric modes, viscosity (Taylor–Couette
instability thresholds), and the derivation of the radial equation.

Sources (pending verification): Rayleigh, *Proc. R. Soc. Lond. A* 93, 148 (1917); Drazin & Reid,
*Hydrodynamic Stability*, §15; Chandrasekhar, *Hydrodynamic and Hydromagnetic Stability*, ch. VII.

Catalogue id: FL-61 (derived entry depending on FL-17). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set intervalIntegral

/-- Rayleigh's discriminant `Φ(r) = r⁻³ d(r²Ω)²/dr` for the angular velocity profile `Ω`. -/
noncomputable def rayleighDiscriminant (Ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun s => (s ^ 2 * Ω s) ^ 2) r / r ^ 3

/-- **A growing mode is trivial.** Under Rayleigh's condition, an axisymmetric mode with
`σ² > 0` satisfies `∫_{R₁}^{R₂} r v² dr = 0`. -/
theorem rayleigh_growing_mode_trivial (R₁ R₂ k σ2 : ℝ) (v v' v'' Ω : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hv : ∀ r ∈ Icc R₁ R₂, HasDerivAt v (v' r) r)
    (hv' : ∀ r ∈ Icc R₁ R₂, HasDerivAt v' (v'' r) r)
    (hv''c : ContinuousOn v'' (Icc R₁ R₂))
    (hInner : v R₁ = 0) (hOuter : v R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Icc R₁ R₂, v'' r + v' r / r - v r / r ^ 2 - k ^ 2 * v r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * v r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hGrowing : 0 < σ2) :
    ∫ r in R₁..R₂, r * v r ^ 2 = 0 := by
  sorry

/-- **Rayleigh's criterion (sufficient condition for stability).** If the squared circulation
`(r²Ω)²` does not decrease outward on `[R₁, R₂]`, every nontrivial real axisymmetric normal mode
has `σ² ≤ 0`: no mode grows exponentially. -/
theorem rayleigh_centrifugal_stable (R₁ R₂ k σ2 : ℝ) (v v' v'' Ω : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hv : ∀ r ∈ Icc R₁ R₂, HasDerivAt v (v' r) r)
    (hv' : ∀ r ∈ Icc R₁ R₂, HasDerivAt v' (v'' r) r)
    (hv''c : ContinuousOn v'' (Icc R₁ R₂))
    (hInner : v R₁ = 0) (hOuter : v R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Icc R₁ R₂, v'' r + v' r / r - v r / r ^ 2 - k ^ 2 * v r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * v r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * v r ^ 2 ≠ 0) :
    σ2 ≤ 0 := by
  sorry

end Coelestis.ContinuumMechanics
