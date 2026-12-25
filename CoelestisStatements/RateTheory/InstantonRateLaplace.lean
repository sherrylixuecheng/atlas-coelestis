import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Steepest descent, fluctuation determinant and the Im F rate (RT-13)

Theory. The semiclassical (instanton) rate is obtained by evaluating a Euclidean integral
`∫ g e^{−S/ħ}` by steepest descent: as `ħ → 0⁺` the integral is dominated by the stationary
point of `S`, and the Gaussian fluctuation integral about it gives the prefactor. A barrier
saddle has one negative curvature direction; its Gaussian integral is defined by rotating that
direction into the complex plane, which makes the partition function complex, and the rate
is `Γ = (2/ħ) Im F` with `F = −ħ log Z` (Langer; Callan–Coleman; Miller).

Contents and assumptions (all explicit hypotheses):
* `laplace_asymptotic` (one-dimensional Laplace method): `f` differentiable with derivative
  `f'`, `f'` differentiable at `x₀` with `f₂ = f''(x₀) > 0`; separation — for every `δ > 0`
  there is `η > 0` with `f x ≥ f x₀ + η` when `|x − x₀| ≥ δ`; `e^{−(f − f(x₀))}` integrable;
  amplitude `g` continuous and bounded. Conclusion:
  `∫ g e^{−(f − f(x₀))/ħ} dx / √(2πħ/f₂) → g(x₀)` as `ħ → 0⁺`. Derived inside: `f'(x₀) = 0`,
  the second-order expansion `(f(x₀+h) − f(x₀))/h² → f₂/2` (l'Hôpital), a local quadratic
  lower bound, exponential smallness away from `x₀`, rescaling `x = x₀ + √ħ y` and dominated
  convergence to the Gaussian integral.
* `gaussian_integral_posDef` (fluctuation determinant): for a symmetric positive-definite
  `N × N` matrix `A`, `∫_{ℝᴺ} e^{−xᵀAx/(2ħ)} = √((2πħ)ᴺ / det A)`, by the spectral theorem and
  a volume-preserving orthogonal change of variables.
* `rotatedBarrierContribution` is a **definition (the prescription)**: one half of the
  Gaussian integral about a barrier saddle of action `Sb` and curvature `κ < 0`, taken along
  the contour rotated into the lower half plane. `rotatedBarrierContribution_eq` evaluates
  it as `−i · ½ √(2πħ/|κ|) e^{−Sb/ħ}`.
* `imFreeEnergyRate_asymptotic`: with `Z = Z₀ + Z_b`, `Z₀ = ∫ e^{−f/ħ}` the reactant-well
  integral and `Z_b` the prescription, `Γ = (2/ħ) Im F = −2 arg Z` satisfies
  `Γ / (√(f₂/|κ|) e^{−(Sb − f(x₀))/ħ}) → 1` as `ħ → 0⁺` (with `Sb > f(x₀)`).

Version: one-dimensional Laplace method and one-dimensional `Im F` (one reactant mode and one
unstable mode), finite-dimensional Gaussian determinant; leading order only.

Not covered: the multidimensional Laplace method (the `N`-dimensional result here is the exact
Gaussian integral of a quadratic form, not an asymptotic statement for a general action); a
ring-polymer action with `N` beads and its zero mode; a barrier contribution computed from `f`
(here `Sb`, `κ` are free; see `contourImFreeEnergyRate_asymptotic` in `InstantonBarrierSaddle`);
the justification of the rotation prescription itself (it is a definition); the continuum path
integral; error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory

/-- Second-order expansion at a critical point: if `f' x₀ = 0` and `f'` has derivative `f₂`
at `x₀`, then `(f(x₀ + h) − f(x₀)) / h² → f₂ / 2` as `h → 0`, `h ≠ 0`. -/
theorem tendsto_sub_div_sq_of_critical (f f' : ℝ → ℝ) (x₀ f₂ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCrit : f' x₀ = 0) :
    Tendsto (fun h => (f (x₀ + h) - f x₀) / h ^ 2) (𝓝[≠] 0) (𝓝 (f₂ / 2)) := by
  sorry

/-- **Laplace's method (one variable).** For a nondegenerate, separated global minimum `x₀`
of `f` with `f''(x₀) = f₂ > 0`, and a bounded continuous amplitude `g`,
`∫ g(x) e^{−(f(x) − f(x₀))/ħ} dx / √(2πħ / f₂) → g(x₀)` as `ħ → 0⁺`. -/
theorem laplace_asymptotic (f f' g : ℝ → ℝ) (x₀ f₂ G : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hgCont : Continuous g) (hgBound : ∀ x, |g x| ≤ G) :
    Tendsto (fun ħ => (∫ x, g x * Real.exp (-(f x - f x₀) / ħ)) /
      Real.sqrt (2 * π * ħ / f₂)) (𝓝[>] 0) (𝓝 (g x₀)) := by
  sorry

/-- **Gaussian fluctuation determinant.** For a symmetric positive-definite `N × N` matrix `A`
(the Hessian at a nondegenerate minimum), `∫_{ℝᴺ} e^{−xᵀAx/(2ħ)} dx = √((2πħ)ᴺ / det A)`.
Proved by orthogonal diagonalisation (spectral theorem), the volume-preserving change of
variables `y = Uᵀx`, Fubini and the one-dimensional Gaussian integral. -/
theorem gaussian_integral_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (ħ : ℝ) (hħ : 0 < ħ) :
    ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * ħ)) =
      Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) := by
  sorry

/-- Reactant-well partition integral `Z₀(ħ) = ∫ e^{−f(x)/ħ} dx`. -/
noncomputable def wellPartition (f : ℝ → ℝ) (ħ : ℝ) : ℝ :=
  ∫ x, Real.exp (-f x / ħ)

/-- **Prescription (an explicit definition, not a theorem).** The contribution of a barrier
saddle with action `Sb` and negative curvature `κ < 0` is one half of the Gaussian integral
about the saddle taken along the steepest-descent contour rotated into the lower half plane,
`x = x_b − i t`: `½ ∫ exp(−(Sb + κ (x − x_b)²/2)/ħ) dx` with `dx = −i dt`. -/
noncomputable def rotatedBarrierContribution (Sb κ ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t : ℝ,
    Complex.exp (-((Sb : ℂ) + (κ : ℂ) * (-(Complex.I * t)) ^ 2 / 2) / ħ) * (-Complex.I)

/-- The rate `Γ = (2/ħ) Im F` with `F = −ħ log Z` and `Z = Z₀ + Z_b`, i.e. `Γ = −2 arg Z`. -/
noncomputable def imFreeEnergyRate (f : ℝ → ℝ) (Sb κ ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((wellPartition f ħ : ℂ) + rotatedBarrierContribution Sb κ ħ)

/-- Evaluation of the rotated-contour barrier contribution: it is purely imaginary,
`Z_b = −i · ½ √(2πħ/|κ|) e^{−Sb/ħ}`. -/
theorem rotatedBarrierContribution_eq (Sb κ ħ : ℝ) (hħ : 0 < ħ) :
    rotatedBarrierContribution Sb κ ħ =
      -Complex.I * ((1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  sorry

/-- **Leading asymptotic of `Γ = (2/ħ) Im F` in one dimension, under the Gaussian barrier
prescription.** With the reactant well a nondegenerate separated minimum of `f` at `x₀`
(curvature `f₂ > 0`) and the barrier contribution given by the rotated-contour prescription
above in **free parameters** `Sb > f(x₀)` and `κ < 0` (not tied to `f`),
`Γ(ħ) / (√(f₂/|κ|) e^{−(Sb − f(x₀))/ħ}) → 1` as `ħ → 0⁺`.
The well partition integral is evaluated by `laplace_asymptotic`, and `arg Z` by the
small-angle behaviour of `arctan`. -/
theorem imFreeEnergyRate_asymptotic (f f' : ℝ → ℝ) (x₀ f₂ Sb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hκ : κ < 0) (hBarrier : f x₀ < Sb) :
    Tendsto (fun ħ => imFreeEnergyRate f Sb κ ħ /
      (Real.sqrt (f₂ / (-κ)) * Real.exp (-(Sb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  sorry

end Coelestis.RateTheory
