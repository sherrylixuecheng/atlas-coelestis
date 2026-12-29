import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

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
eigenfunction `v` and real `σ²`, between two cylinders. In the first two theorems the radial
equation is a hypothesis; the appended section below derives it from the linearized axisymmetric
Euler equations (`rayleigh_mode_equation_of_linearized_euler`) and states the criterion for
normal modes of those equations (`rayleigh_linearized_euler_stable`).

Proof sketch. Multiply the equation by `r v` and integrate. Since `d(r v)/dr = r D_* v`,
integration by parts with `v(R₁) = v(R₂) = 0` gives `∫ r v D(D_* v) = −∫ r (D_* v)² ≤ 0`. If
`σ² > 0`, the right side of the mode equation makes `r v D(D_* v) ≥ k² r v²` pointwise, so
`k² ∫ r v² ≤ 0`, forcing `∫ r v² = 0`.

Not covered: the full converse (instability when `(r²Ω)²` decreases somewhere; the appended
section proves its first and last steps, not the existence of the eigenfunction), non-axisymmetric
modes, viscosity (Taylor–Couette instability thresholds). The derivation of the radial equation
and the complex-`σ` case (`Re σ = 0`) are in the appended sections.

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

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## The radial mode equation from the linearized Euler equations

The basic state is the swirling flow with azimuthal velocity `V(r) = r Ω(r)` in the gap; its
pressure balances the centrifugal force and drops out of the linearized equations. An
axisymmetric perturbation `(u_r, u_θ, u_z, p)(t, r, z)` (unit density) obeys the linearized
inviscid Euler equations

* radial momentum `∂ₜu_r − 2Ω u_θ = −∂ᵣp`,
* azimuthal momentum `∂ₜu_θ + r⁻¹ (d(r²Ω)/dr) u_r = 0` (the factor is `V' + V/r`),
* axial momentum `∂ₜu_z = −∂_z p`,
* incompressibility `r⁻¹ ∂ᵣ(r u_r) + ∂_z u_z = 0`,

for `R₁ < r < R₂` and all `t`, `z`. A normal mode with real `σ²` (parameter `σ2`) is written in
real form: `u_r = T(t) cos(kz) u(r)`, `u_θ = S(t) cos(kz) v_θ(r)`, `u_z = T(t) sin(kz) w(r)`,
`p = S(t) cos(kz) P(r)` with `T' = σ² S`, `S' = T`. For `σ² > 0` this is `T = e^{σt}`,
`S = e^{σt}/σ`; for `σ² = −ω² < 0` it is `T = cos ωt`, `S = sin ωt / ω`. `T(t₀) ≠ 0` and
`S(t₀) ≠ 0` at one time `t₀` say that the mode is not identically zero in time.

`rayleigh_mode_equation_of_linearized_euler` derives from these equations the radial equation
`D D_* u − k² u = (k²/σ²) Φ u` that `rayleigh_growing_mode_trivial` assumes as `hMode`, and
`rayleigh_linearized_euler_stable` combines the two: under Rayleigh's condition every nontrivial
axisymmetric normal mode of the linearized Euler equations with real `σ²` and impermeable walls
has `σ² ≤ 0`. -/

/-- **The radial mode equation from the linearized Euler equations.** For an axisymmetric normal
mode of the linearized inviscid Euler equations about the swirling flow `Ω(r)`, with real `σ² ≠ 0`
and `k ≠ 0`, the radial-velocity amplitude `u` satisfies
`u'' + u'/r − u/r² − k² u = (k²/σ²) Φ u` on the open gap, `Φ = r⁻³ d(r²Ω)²/dr`. -/
theorem rayleigh_mode_equation_of_linearized_euler (R₁ R₂ k σ2 t₀ : ℝ)
    (Ω T S u u' u'' vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ)
    (hR₁ : 0 < R₁) (hk : k ≠ 0) (hσ : σ2 ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u' (u'' r) r)
    (hT : ∀ t, HasDerivAt T (σ2 * S t) t) (hS : ∀ t, HasDerivAt S (T t) t)
    (hT₀ : T t₀ ≠ 0) (hS₀ : S t₀ ≠ 0)
    (hur : ∀ t r z, ur t r z = T t * Real.cos (k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = S t * Real.cos (k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = T t * Real.sin (k * z) * w r)
    (hp : ∀ t r z, p t r z = S t * Real.cos (k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => ur s r z) t - 2 * Ω r * uθ t r z = -deriv (fun s => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ω s) r / r * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0) :
    ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ2 * rayleighDiscriminant Ω r * u r := by
  sorry

/-- **Rayleigh's criterion for the linearized Euler equations.** Between coaxial cylinders with
impermeable walls, if the squared circulation `(r²Ω)²` does not decrease outward, every nontrivial
axisymmetric normal mode of the linearized inviscid Euler equations with real `σ²` has `σ² ≤ 0`:
no such mode grows exponentially. The radial mode equation is derived, not assumed. -/
theorem rayleigh_linearized_euler_stable (R₁ R₂ k σ2 t₀ : ℝ)
    (Ω T S u u' u'' vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (hk : k ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0)
    (hT : ∀ t, HasDerivAt T (σ2 * S t) t) (hS : ∀ t, HasDerivAt S (T t) t)
    (hT₀ : T t₀ ≠ 0) (hS₀ : S t₀ ≠ 0)
    (hur : ∀ t r z, ur t r z = T t * Real.cos (k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = S t * Real.cos (k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = T t * Real.sin (k * z) * w r)
    (hp : ∀ t r z, p t r z = S t * Real.cos (k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => ur s r z) t - 2 * Ω r * uθ t r z = -deriv (fun s => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ω s) r / r * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * u r ^ 2 ≠ 0) :
    σ2 ≤ 0 := by
  sorry

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## Complex normal modes: σ² is real and negative

Here the normal mode is complex, `(u_r, u_θ, u_z, p) = e^{σt} e^{ikz} (u, v_θ, w, P)(r)` with
complex growth rate `σ` and complex amplitudes; the physical perturbation is its real part. The
linearized axisymmetric Euler equations are the same as above (they are linear with real
coefficients). `rayleigh_complex_mode_equation_of_linearized_euler` derives the radial equation
`u'' + u'/r − u/r² − k² u = (k²/σ²) Φ u` for `σ ≠ 0`; `rayleigh_complex_mode_sq_real_neg` shows
that under Rayleigh's condition a nontrivial solution with impermeable walls forces `σ²` to be real
and negative; `rayleigh_complex_linearized_euler_stable` concludes `Re σ = 0`: no axisymmetric
normal mode, oscillatory or not, grows (or decays) exponentially.

Proof sketch for the middle step. Write `u = a + ib`, `λ = k²/σ² = α + iβ`, `X f = D D_* f`. The
real and imaginary parts of the equation give, pointwise, `r (a X a + b X b) − k² r |u|² = α Ψ`
and `r (b X a − a X b) = −β Ψ` with `Ψ = Φ r |u|² ≥ 0`. Integration by parts with
`a = b = 0` at the walls gives `∫ r g X f = −∫ r D_*g D_*f`, so the first integral is
`≤ −k² ∫ r |u|² < 0` and the second is `0`. If `β ≠ 0` the first integrand is a multiple of
the second, a contradiction; so `β = 0`, and then `α < 0` since `Ψ ≥ 0`. -/

/-- **Complex modes: σ² is real and negative.** Under Rayleigh's condition, a nontrivial complex
radial amplitude `u` with impermeable walls that solves the radial mode equation with complex
`σ` has `σ²` real and negative. -/
theorem rayleigh_complex_mode_sq_real_neg (R₁ R₂ k : ℝ) (σ : ℂ) (u u' u'' : ℝ → ℂ)
    (Ω : ℝ → ℝ) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0) (hk : k ≠ 0)
    (hMode : ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ ^ 2 * (rayleighDiscriminant Ω r : ℂ) * u r)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * Complex.normSq (u r) ≠ 0) :
    (σ ^ 2).im = 0 ∧ (σ ^ 2).re < 0 := by
  sorry

/-- **The radial mode equation for complex normal modes.** For a complex normal mode
`e^{σt} e^{ikz}` of the linearized axisymmetric inviscid Euler equations about `Ω(r)`, with
`σ ≠ 0` and `k ≠ 0`, the radial-velocity amplitude satisfies
`u'' + u'/r − u/r² − k² u = (k²/σ²) Φ u` on the open gap. -/
theorem rayleigh_complex_mode_equation_of_linearized_euler (R₁ R₂ k : ℝ) (σ : ℂ)
    (Ω : ℝ → ℝ) (u u' u'' vθ w P : ℝ → ℂ) (ur uθ uz p : ℝ → ℝ → ℝ → ℂ)
    (hR₁ : 0 < R₁) (hk : k ≠ 0) (hσ : σ ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u' (u'' r) r)
    (hur : ∀ t r z, ur t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * w r)
    (hp : ∀ t r z, p t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => ur s r z) t - 2 * (Ω r : ℂ) * uθ t r z =
        -deriv (fun s : ℝ => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uθ s r z) t +
        ((deriv (fun s => s ^ 2 * Ω s) r / r : ℝ) : ℂ) * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uz s r z) t = -deriv (fun s : ℝ => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => (s : ℂ) * ur t s z) r / r + deriv (fun s : ℝ => uz t r s) z = 0) :
    ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ ^ 2 * (rayleighDiscriminant Ω r : ℂ) * u r := by
  sorry

/-- **Rayleigh's criterion for complex normal modes of the linearized Euler equations.** Between
coaxial cylinders with impermeable walls, if `(r²Ω)²` does not decrease outward, every nontrivial
axisymmetric complex normal mode `e^{σt} e^{ikz}` of the linearized inviscid Euler equations has
`Re σ = 0`: no such mode grows exponentially. -/
theorem rayleigh_complex_linearized_euler_stable (R₁ R₂ k : ℝ) (σ : ℂ)
    (Ω : ℝ → ℝ) (u u' u'' vθ w P : ℝ → ℂ) (ur uθ uz p : ℝ → ℝ → ℝ → ℂ)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (hk : k ≠ 0)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Icc R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc R₁ R₂, HasDerivAt u' (u'' r) r)
    (hu''c : ContinuousOn u'' (Icc R₁ R₂))
    (hInner : u R₁ = 0) (hOuter : u R₂ = 0)
    (hur : ∀ t r z, ur t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * u r)
    (huθ : ∀ t r z, uθ t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * vθ r)
    (huz : ∀ t r z, uz t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * w r)
    (hp : ∀ t r z, p t r z = Complex.exp (σ * t) * Complex.exp (Complex.I * k * z) * P r)
    (hRadial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => ur s r z) t - 2 * (Ω r : ℂ) * uθ t r z =
        -deriv (fun s : ℝ => p t s z) r)
    (hAzimuthal : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uθ s r z) t +
        ((deriv (fun s => s ^ 2 * Ω s) r / r : ℝ) : ℂ) * ur t r z = 0)
    (hAxial : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => uz s r z) t = -deriv (fun s : ℝ => p t r s) z)
    (hContinuity : ∀ t z, ∀ r ∈ Ioo R₁ R₂,
      deriv (fun s : ℝ => (s : ℂ) * ur t s z) r / r + deriv (fun s : ℝ => uz t r s) z = 0)
    (hRayleigh : ∀ r ∈ Icc R₁ R₂, 0 ≤ deriv (fun s => (s ^ 2 * Ω s) ^ 2) r)
    (hNontrivial : ∫ r in R₁..R₂, r * Complex.normSq (u r) ≠ 0) :
    σ.re = 0 := by
  sorry

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## Toward necessity: two milestones

The converse of Rayleigh's criterion (Rayleigh 1917; Synge 1933) says that if `(r²Ω)²`
decreases somewhere in the gap, some axisymmetric normal mode grows exponentially. In the
variational proof the steps are:

1. (`rayleigh_unstable_test_function`) where `d(r²Ω)²/dr < 0` at an interior point and `Φ` is
   continuous, a smooth amplitude vanishing at both walls makes `∫ r Φ u² < 0`, so the indefinite
   weight `−Φ` is positive on an admissible function;
2. (not formalized) the Sturm–Liouville problem `−D D_* u + k² u = λ (−Φ) u`, `u(R₁) = u(R₂) = 0`,
   then has a positive principal eigenvalue `λ = k²/σ²` with a nontrivial `C²` eigenfunction
   (minimizer of the Rayleigh quotient `∫ r((D_* u)² + k² u²) / ∫ r(−Φ) u²`);
3. (`rayleigh_growing_mode_of_mode_equation`) a solution of the radial equation with real `σ > 0`
   gives a solution of the linearized Euler equations of the real normal-mode form used in
   `rayleigh_mode_equation_of_linearized_euler`, with time factors `T = e^{σt}`, `S = e^{σt}/σ`:
   an exponentially growing mode. -/

/-- **Necessity, step 1: a destabilizing test amplitude.** If `Φ` is continuous on the gap and
`d(r²Ω)²/dr < 0` at an interior point `r₀`, a smooth amplitude `u` vanishing at both walls has
`∫ r Φ u² < 0`. -/
theorem rayleigh_unstable_test_function (R₁ R₂ r₀ : ℝ) (Ω : ℝ → ℝ) (hR₁ : 0 < R₁)
    (hr₀ : r₀ ∈ Ioo R₁ R₂)
    (hΦc : ContinuousOn (rayleighDiscriminant Ω) (Icc R₁ R₂))
    (hDecr : deriv (fun s => (s ^ 2 * Ω s) ^ 2) r₀ < 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ u R₁ = 0 ∧ u R₂ = 0 ∧
      ∫ r in R₁..R₂, r * rayleighDiscriminant Ω r * u r ^ 2 < 0 := by
  sorry

/-- **Necessity, step 3: a growing mode of the radial equation is a growing solution of the
linearized Euler equations.** If `u` solves the radial equation with real `σ > 0` on the open
gap, the fields `u_r = e^{σt} cos(kz) u`, `u_θ = (e^{σt}/σ) cos(kz) v_θ`,
`u_z = e^{σt} sin(kz) w`, `p = (e^{σt}/σ) cos(kz) P` with `v_θ = −Z u`, `w = −D_* u / k`,
`P = −(σ²/k²) D_* u` solve the linearized axisymmetric inviscid Euler equations there. -/
theorem rayleigh_growing_mode_of_mode_equation (R₁ R₂ k σ : ℝ) (Ω u u' u'' : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hk : k ≠ 0) (hσ : 0 < σ)
    (hΩ : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ Ω r)
    (hu : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Ioo R₁ R₂, HasDerivAt u' (u'' r) r)
    (hMode : ∀ r ∈ Ioo R₁ R₂, u'' r + u' r / r - u r / r ^ 2 - k ^ 2 * u r =
      k ^ 2 / σ ^ 2 * rayleighDiscriminant Ω r * u r) :
    ∃ (vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ),
      (∀ t r z, ur t r z = Real.exp (σ * t) * Real.cos (k * z) * u r) ∧
      (∀ t r z, uθ t r z = Real.exp (σ * t) / σ * Real.cos (k * z) * vθ r) ∧
      (∀ t r z, uz t r z = Real.exp (σ * t) * Real.sin (k * z) * w r) ∧
      (∀ t r z, p t r z = Real.exp (σ * t) / σ * Real.cos (k * z) * P r) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => ur s r z) t - 2 * Ω r * uθ t r z = -deriv (fun s => p t s z) r) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ω s) r / r * ur t r z = 0) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z) ∧
      (∀ t z, ∀ r ∈ Ioo R₁ R₂,
        deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0) := by
  sorry

end Coelestis.ContinuumMechanics
