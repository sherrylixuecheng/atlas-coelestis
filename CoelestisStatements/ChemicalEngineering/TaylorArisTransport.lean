import CoelestisStatements.ChemicalEngineering.TaylorArisMoments
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Taylor–Aris dispersion: radial moment equations from the transport equation (CE-12)

This module derives Aris's radial moment equations, which `TaylorArisMoments` takes as the
inputs `TaylorArisRadialMoment`, from the advection–diffusion equation for the concentration.

Setting. A passive solute with molecular diffusivity `D` is carried by steady Poiseuille flow
`u(s) = U + U (1 - 2 s)` in a straight circular tube of radius `a`. The concentration is
`c(t, x, s)`, with axial coordinate `x ∈ ℝ` and squared normalized radius `s = (r / a)² ∈ [0, 1]`.
Since `(1/r) ∂_r (r ∂_r c) = (4 / a²) ∂ₛ (s ∂ₛ c)`, the transport equation
`∂ₜ c + u ∂ₓ c = D (Δ_r c + ∂ₓ² c)` reads, in these variables,
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` with `κ = 4 D / a²`; the theorems are stated in
this form (the change of variables `r ↦ s` itself is not formalized). The wall is impermeable,
`∂ₛ c = 0` at `s = 1`.

Assumptions, collected in `TaylorArisAxialSolution`, for `t > 0`:
* classical derivatives: `∂ₜ c`, `∂ₓ c`, `∂ₓ² c` for `s ∈ [0, 1]`, and `∂ₛ c` and the radial
  flux derivative `∂ₛ (s ∂ₛ c)` for `s ∈ (0, 1)`, with the transport equation there;
* `c` and `∂ₜ c` continuous in `(t, s)` on `(0, ∞) × [0, 1]` for each `x`, `∂ₛ c` continuous in
  `s` on `[0, 1]`, and `∂ₜ c`, `∂ₛ c`, `∂ₛ (s ∂ₛ c)` measurable in `x`;
* the no-flux wall condition `∂ₛ c(t, x, 1) = 0`;
* axial decay, locally uniform in time: for `0 < T₁` there is an integrable `g(x)` with
  `(1 + x²) |f(t, x, s)| ≤ g(x)` for `t ∈ [T₁, T₂]` and each of `f = c, ∂ₜ c, ∂ₓ c, ∂ₓ² c, ∂ₛ c`
  (on `s ∈ [0, 1]`) and `f = ∂ₛ (s ∂ₛ c)` (on `s ∈ (0, 1)`).
The decay bound justifies differentiation under the axial integral (dominated convergence) and
makes every boundary term at `x = ±∞` in the integrations by parts vanish (integrable functions
with integrable derivatives tend to zero at infinity).

Results, for the axial moments `c_p(t, s) = ∫ x^p c(t, x, s) dx`:
* `taylor_aris_zeroth_moment_equation`: `c₀` solves `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no wall flux.
* `taylor_aris_first_moment_equation`: if `c₀ ≡ 1` (uniform, normalized release), `c₁` solves
  `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u`.
* `taylor_aris_second_moment_equation`: if `c₀ ≡ 1`, `c₂` solves
  `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D`.
* `taylor_aris_variance_rate_of_transport`: if `c₀ ≡ 1`, the time derivative of the axial
  variance `∫₀¹ c₂ ds - (∫₀¹ c₁ ds)²` of the solute cloud tends to `2 (D + a² U² / (48 D))`.

Proof sketch. Multiply the transport equation by `x^p` and integrate over `x ∈ ℝ`. The time and
radial derivatives pass under the integral by dominated differentiation. Integration by parts on
the line gives `∫ x^p ∂ₓ c = -p c_{p-1}` and `∫ x^p ∂ₓ² c = p (p-1) c_{p-2}`. The last result
combines these with `taylor_aris_variance_rate_of_moment_equations` (CE-12.6).

Not covered: deriving `c₀ ≡ 1` from a uniform initial release (uniqueness for the zeroth-moment
equation up to `t = 0`), a nonuniform `c₀`, existence of solutions with the assumed regularity
and decay, and convergence of the full concentration profile.

Catalogue: CE-12 (derives the inputs of CE-12.4–CE-12.6 from the transport equation).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- A classical solution `c(t, x, s)` of the transport equation
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` for `t > 0`, `x ∈ ℝ`, `s ∈ [0, 1]`, with partial
derivatives `ct = ∂ₜ c`, `cx = ∂ₓ c`, `cxx = ∂ₓ² c`, `cs = ∂ₛ c` and radial flux derivative
`cf = ∂ₛ (s ∂ₛ c)`, no flux through the wall `s = 1`, and axial decay locally uniform in time. -/
structure TaylorArisAxialSolution (κ D : ℝ) (u : ℝ → ℝ) (c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ) :
    Prop where
  hasDerivAt_t : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun τ => c τ x s) (ct t x s) t
  hasDerivAt_x : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun y => c t y s) (cx t x s) x
  hasDerivAt_xx : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun y => cx t y s) (cxx t x s) x
  hasDerivAt_s : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun σ => c t x σ) (cs t x s) s
  hasDerivAt_flux : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun σ => σ * cs t x σ) (cf t x s) s
  cont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => c q.1 x q.2) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  cont_t : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => ct q.1 x q.2) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  cont_s : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ContinuousOn (fun σ => cs t x σ) (Icc (0 : ℝ) 1)
  meas_t : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, Measurable fun x => ct t x s
  meas_s : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, Measurable fun x => cs t x s
  meas_flux : ∀ t : ℝ, 0 < t → ∀ s ∈ Ioo (0 : ℝ) 1, Measurable fun x => cf t x s
  pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
    ct t x s + u s * cx t x s = κ * cf t x s + D * cxx t x s
  wall : ∀ t : ℝ, 0 < t → ∀ x : ℝ, cs t x 1 = 0
  envelope : ∀ T₁ T₂ : ℝ, 0 < T₁ → ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t ∈ Icc T₁ T₂, ∀ x : ℝ,
    (∀ s ∈ Icc (0 : ℝ) 1, (1 + x ^ 2) * (|c t x s| + |ct t x s| + |cx t x s| + |cxx t x s| +
      |cs t x s|) ≤ g x) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, (1 + x ^ 2) * |cf t x s| ≤ g x)

/-- **Zeroth radial moment equation.** For a classical solution of the transport equation with
axial decay and an impermeable wall, the cross-sectional profile `c₀(t, s) = ∫ c(t, x, s) dx` of
the amount of solute solves `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no wall flux (Aris's equation, p = 0). -/
theorem taylor_aris_zeroth_moment_equation {κ D : ℝ} {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) :
    TaylorArisRadialMoment κ (fun _ _ => 0) (fun t s => ∫ x, c t x s)
      (fun t s => ∫ x, ct t x s) (fun t s => ∫ x, cs t x s) := by
  sorry

/-- **First radial moment equation.** For a classical solution of the transport equation in
Poiseuille flow with axial decay, an impermeable wall and a cross-sectionally uniform normalized
zeroth moment (`∫ c dx = 1`), the first axial moment `c₁(t, s) = ∫ x c(t, x, s) dx` solves
`∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u(s)` with no wall flux (Aris's equation, p = 1). -/
theorem taylor_aris_first_moment_equation {κ D U : ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf)
    (hMass : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1) :
    TaylorArisRadialMoment κ (fun _ s => U + taylorArisShear U s)
      (fun t s => ∫ x, x * c t x s) (fun t s => ∫ x, x * ct t x s)
      (fun t s => ∫ x, x * cs t x s) := by
  sorry

/-- **Second radial moment equation.** Under the hypotheses of the first moment equation, the
second axial moment `c₂(t, s) = ∫ x² c(t, x, s) dx` solves
`∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u(s) c₁ + 2 D` with no wall flux (Aris's equation, p = 2). -/
theorem taylor_aris_second_moment_equation {κ D U : ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf)
    (hMass : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1) :
    TaylorArisRadialMoment κ
      (fun t s => 2 * (U + taylorArisShear U s) * (∫ x, x * c t x s) + 2 * D)
      (fun t s => ∫ x, x ^ 2 * c t x s) (fun t s => ∫ x, x ^ 2 * ct t x s)
      (fun t s => ∫ x, x ^ 2 * cs t x s) := by
  sorry

/-- **Taylor–Aris variance rate from the transport equation.** For a classical solution of the
transport equation in Poiseuille flow with axial decay, an impermeable wall and a uniform
normalized zeroth moment, the time derivative of the axial variance of the solute cloud,
`∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²`, tends to `2 (D + a² U² / (48 D))`. -/
theorem taylor_aris_variance_rate_of_transport {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hMass : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

end Coelestis.ChemicalEngineering
