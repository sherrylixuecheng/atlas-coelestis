import CoelestisStatements.RateTheory.InstantonRingPolymer

/-!
# The Im F rate with the barrier contribution taken from the action itself (RT-13)

Theory. In the Im F route to the semiclassical rate, the partition function `Z = Z₀ + Z_b`
gets an imaginary part from the barrier saddle `x_b` of the action: the integral through `x_b`
is taken along the contour rotated into the lower half plane, and only half of it is kept
(Langer; Callan–Coleman). `InstantonRateLaplace` evaluates this with the barrier contribution
**prescribed** as a closed Gaussian in free parameters `Sb` and `κ`. Here the barrier
contribution is the contour integral of the action `f` itself, so `Sb = f(x_b)` and
`κ = f''(x_b)` are derived from `f`.

Setting (all explicit hypotheses):
* `f : ℝ → ℝ` with derivative `f'` everywhere; a separated nondegenerate global minimum `x₀`
  (`f''(x₀) = f₂ > 0`, `e^{−(f − f(x₀))}` integrable), as in `imFreeEnergyRate_asymptotic`;
* a critical point `x_b` of `f` with `f''(x_b) = κ < 0` (the barrier);
* an entire continuation `F : ℂ → ℂ` of `f` (`F x = f x` on `ℝ`, `F` complex differentiable
  everywhere with derivative `F'`, `F'` complex differentiable at `x_b`);
* along the rotated line `z = x_b − i t`, `Re F` exceeds `f(x_b)` by a positive amount away
  from `t = 0`, and `e^{−(Re F − f(x_b))}` is integrable. `Im F` on the line is unrestricted,
  so the integrand oscillates; the line is not assumed to be a steepest-descent path.

Contents.
* `laplace_asymptotic_complex_phase`: Laplace's method for `∫ e^{−(R + iP)/ħ}` with a real part
  `R` having a separated nondegenerate minimum and an imaginary part `P` with `P' = P'' = 0`
  at that point: the ratio to `√(2πħ/R'')` tends to `1`.
* `contourBarrierContribution F x_b ħ = ½ ∫ e^{−F(x_b − i t)/ħ} (−i) dt`.
  `contourBarrierContribution_quadratic`: for the quadratic model
  `F(z) = Sb + κ(z − x_b)²/2` it is exactly the prescription `rotatedBarrierContribution Sb κ ħ`.
* `contourBarrierContribution_asymptotic`: `Z_b / (½ √(2πħ/|κ|) e^{−f(x_b)/ħ}) → −i`, where
  `κ = f''(x_b)` enters only through `f`. The curvature `−κ` along the line and the vanishing of
  the imaginary phase to second order are derived from the Cauchy–Riemann identification
  `F' = f'`, `F'' = f''` on `ℝ`.
* `contourImFreeEnergyRate_asymptotic`: `Γ = −2 arg(Z₀ + Z_b)` satisfies
  `Γ / (√(f₂/|κ|) e^{−(f(x_b) − f(x₀))/ħ}) → 1`. The barrier height `f(x_b) − f(x₀) > 0` is
  derived from the separation hypothesis.

Version: one real dimension, leading order. The factor `½` and the choice of the lower half
plane remain the Langer/Callan–Coleman prescription (written into the definition); for the
quadratic model they are derived by analytic continuation in `InstantonContourContinuation`.

Not covered: the `N`-dimensional (ring-polymer) version with `Z_b` taken from the action
(`ringPolymerImF_asymptotic` still uses the Gaussian prescription with free `Sb`, `H`); the
identification of `f(x_b)` with the bounce action `S₀` (that needs an exact saddle of the
ring-polymer action near the sampled bounce, which is not proved); the assembled
Callan–Coleman formula with the zero-mode factor and `det′`; error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set

namespace Coelestis.RateTheory

/-- **Laplace's method with a complex phase (one variable).** Let the phase be `R + iP` with
`R` having a separated nondegenerate global minimum at `x₀` (`R''(x₀) = r₂ > 0`) and `P`
stationary to second order there (`P'(x₀) = 0`, `P''(x₀) = 0`). Then
`∫ e^{−((R − R(x₀)) + i(P − P(x₀)))/ħ} dx / √(2πħ/r₂) → 1` as `ħ → 0⁺`. -/
theorem laplace_asymptotic_complex_phase (R R' P P' : ℝ → ℝ) (x₀ r₂ : ℝ)
    (hRDeriv : ∀ x, HasDerivAt R (R' x) x) (hR'Deriv : HasDerivAt R' r₂ x₀)
    (hCurv : 0 < r₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀))))
    (hPDeriv : ∀ x, HasDerivAt P (P' x) x) (hP'Deriv : HasDerivAt P' 0 x₀)
    (hPCrit : P' x₀ = 0) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt (2 * π * ħ / r₂) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **Barrier contribution of the action itself.** For an action `F` continued to complex
arguments, one half of `∫ e^{−F(z)/ħ} dz` along the line `z = x_b − i t` through the barrier
point, `dz = −i dt`. The half and the lower half plane are the Langer/Callan–Coleman
prescription; the integrand is the action, not its quadratic model. -/
noncomputable def contourBarrierContribution (F : ℂ → ℂ) (xb ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t : ℝ, Complex.exp (-F ((xb : ℂ) - Complex.I * t) / ħ) * (-Complex.I)

/-- The rate `Γ = (2/ħ) Im F = −2 arg(Z₀ + Z_b)` with the barrier contribution taken from the
continued action `F`. -/
noncomputable def contourImFreeEnergyRate (f : ℝ → ℝ) (F : ℂ → ℂ) (xb ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((wellPartition f ħ : ℂ) + contourBarrierContribution F xb ħ)

/-- For the quadratic model `F(z) = Sb + κ(z − x_b)²/2` the contour contribution is exactly the
Gaussian prescription `rotatedBarrierContribution Sb κ ħ`. -/
theorem contourBarrierContribution_quadratic (Sb κ xb ħ : ℝ) :
    contourBarrierContribution (fun z => (Sb : ℂ) + (κ : ℂ) * (z - xb) ^ 2 / 2) xb ħ =
      rotatedBarrierContribution Sb κ ħ := by
  sorry

/-- For the quadratic barrier model the contour rate is the rate of `InstantonRateLaplace`. -/
theorem contourImFreeEnergyRate_quadratic (f : ℝ → ℝ) (Sb κ xb ħ : ℝ) :
    contourImFreeEnergyRate f (fun z => (Sb : ℂ) + (κ : ℂ) * (z - xb) ^ 2 / 2) xb ħ =
      imFreeEnergyRate f Sb κ ħ := by
  sorry

/-- **Steepest-descent asymptotics of the barrier contribution of the action.** For a critical
point `x_b` of `f` with `f''(x_b) = κ < 0` and an entire continuation `F` of `f` whose real part
along `x_b − i t` has a separated minimum at `t = 0`,
`Z_b(ħ) / (½ √(2πħ/|κ|) e^{−f(x_b)/ħ}) → −i` as `ħ → 0⁺`. -/
theorem contourBarrierContribution_asymptotic (f f' : ℝ → ℝ) (F F' : ℂ → ℂ) (xb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Barrier : HasDerivAt f' κ xb)
    (hCritB : f' xb = 0) (hκ : κ < 0)
    (hExt : ∀ x : ℝ, F x = f x) (hFDeriv : ∀ z, HasDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (xb : ℂ))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ t : ℝ, δ ≤ |t| →
      f xb + η ≤ (F ((xb : ℂ) - Complex.I * t)).re)
    (hIntC : Integrable (fun t : ℝ =>
      Real.exp (-((F ((xb : ℂ) - Complex.I * t)).re - f xb)))) :
    Tendsto (fun ħ => contourBarrierContribution F xb ħ /
      ((1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-f xb / ħ) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.I)) := by
  sorry

/-- **Leading asymptotic of `Γ = (2/ħ) Im F` with the barrier contribution taken from the
action.** With the reactant well a separated nondegenerate minimum `x₀` of `f`
(`f''(x₀) = f₂ > 0`), a barrier critical point `x_b` with `f''(x_b) = κ < 0`, and the barrier
contribution the rotated-contour integral of the entire continuation `F` of `f`,
`Γ(ħ) / (√(f₂/|κ|) e^{−(f(x_b) − f(x₀))/ħ}) → 1` as `ħ → 0⁺`. Here `Sb = f(x_b)` and
`κ = f''(x_b)` are derived from `f`, and `f(x_b) > f(x₀)` follows from the separation. -/
theorem contourImFreeEnergyRate_asymptotic (f f' : ℝ → ℝ) (F F' : ℂ → ℂ) (x₀ f₂ xb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hf'Barrier : HasDerivAt f' κ xb) (hCritB : f' xb = 0) (hκ : κ < 0)
    (hExt : ∀ x : ℝ, F x = f x) (hFDeriv : ∀ z, HasDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (xb : ℂ))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ t : ℝ, δ ≤ |t| →
      f xb + η ≤ (F ((xb : ℂ) - Complex.I * t)).re)
    (hIntC : Integrable (fun t : ℝ =>
      Real.exp (-((F ((xb : ℂ) - Complex.I * t)).re - f xb)))) :
    Tendsto (fun ħ => contourImFreeEnergyRate f F xb ħ /
      (Real.sqrt (f₂ / (-κ)) * Real.exp (-(f xb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  sorry

end Coelestis.RateTheory
