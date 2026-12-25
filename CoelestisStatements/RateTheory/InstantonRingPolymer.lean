import CoelestisStatements.RateTheory.InstantonRateLaplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Multidimensional steepest descent and the ring-polymer Im F rate (RT-13)

Theory. A discretised (ring-polymer) imaginary-time path integral is an integral over `ℝᴺ`,
`Z = ∫ e^{−S_N(q)/ħ} dq`. Its semiclassical evaluation is the `N`-dimensional Laplace method:
about a nondegenerate minimum `x₀` with Hessian `A`,
`∫ g e^{−(S − S(x₀))/ħ} ~ g(x₀) √((2πħ)ᴺ / det A)`. At a barrier saddle with one negative
Hessian eigenvalue the Gaussian integral is defined by rotating that eigen-direction into the
complex plane (the Im F prescription), and the rate is `Γ = (2/ħ) Im F` with `F = −ħ log Z`.

Contents and assumptions (all explicit hypotheses):
* `taylor_second_order_pi`: if `f` has derivative `f'` everywhere, `f'(x₀) = 0` and `f'` has
  derivative `f''` at `x₀`, then `|f(x₀ + h) − f(x₀) − f''(h)(h)/2| ≤ ε ‖h‖²` for small `h`
  (proved by the mean value inequality along the segment).
* `posDef_dotProduct_lower`: a positive-definite matrix satisfies `hᵀAh ≥ c hᵀh`, `c > 0`.
* `laplace_asymptotic_pi` (`N`-dimensional Laplace method): `f` differentiable with derivative
  `f'`, `f'` differentiable at `x₀` with second derivative `f''`, `f''(h)(h) = hᵀAh` for a
  positive-definite `A`; separation (for every `δ > 0` an `η > 0` with `f ≥ f(x₀) + η` when
  `‖x − x₀‖ ≥ δ`); `e^{−(f − f(x₀))}` integrable; `g` continuous and bounded. Conclusion:
  `∫ g e^{−(f − f(x₀))/ħ} / √((2πħ)ᴺ / det A) → g(x₀)` as `ħ → 0⁺`.
* `rotatedSaddleIntegral` is a **definition (the prescription)**: one half of the Gaussian
  integral about a saddle with symmetric Hessian `H`, in the eigenbasis of `H`, with every
  negative-curvature eigen-coordinate rotated `y ↦ −i y`. `rotatedSaddleIntegral_eq` evaluates
  it, for `H` with exactly one negative eigenvalue and `det H ≠ 0`, as
  `−i · ½ √((2πħ)ᴺ / |det H|) e^{−Sb/ħ}`.
* `ringPolymerImF_asymptotic`: with `Z = Z₀ + Z_b`, `Z₀ = ∫_{ℝᴺ} e^{−f/ħ}` (reactant, by the
  Laplace method) and `Z_b` the prescription, `Γ = −2 arg Z` satisfies
  `Γ / (√(det A / |det H|) e^{−(Sb − f(x₀))/ħ}) → 1` as `ħ → 0⁺`. `ringPolymerAction` is the
  discretised Euclidean action of a ring of `N` beads, to which the theorem applies.

Version: finite `N`, leading order. The barrier Hessian is assumed nondegenerate with exactly
one negative eigenvalue.

Not covered: a barrier contribution computed from `f` itself (here `Sb` and `H` are free
parameters of the prescription; the one-dimensional version from the action is
`contourImFreeEnergyRate_asymptotic` in `InstantonBarrierSaddle`); the justification of the
rotation prescription (a definition here; derived for the quadratic model only in
`InstantonContourContinuation`); the
continuum limit `N → ∞` and the time-translation zero mode of the continuum instanton (for a
finite ring the corresponding mode is a small but nonzero eigenvalue, absorbed into `det H`);
verification of the hypotheses for a particular potential; error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory

/-- **Second-order Taylor bound.** If `f' x₀ = 0` and `f'` has derivative `f''` at `x₀`, then
`f(x₀ + h) − f(x₀) − f''(h)(h)/2 = o(‖h‖²)`. -/
theorem taylor_second_order_pi {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)) (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ))
    (x₀ : ι → ℝ) (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hCrit : f' x₀ = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |f (x₀ + h) - f x₀ - f'' h h / 2| ≤ ε * ‖h‖ ^ 2 := by
  sorry

/-- A positive-definite matrix is bounded below by a positive multiple of `hᵀh`. -/
theorem posDef_dotProduct_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ c > 0, ∀ h : ι → ℝ, c * (h ⬝ᵥ h) ≤ h ⬝ᵥ (A *ᵥ h) := by
  sorry

/-- **Laplace's method in `N` dimensions.** For a nondegenerate separated minimum `x₀` of `f`
with Hessian `A` (positive definite) and a bounded continuous amplitude `g`,
`∫ g e^{−(f − f(x₀))/ħ} / √((2πħ)ᴺ / det A) → g(x₀)` as `ħ → 0⁺`. -/
theorem laplace_asymptotic_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ) (G : ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hgCont : Continuous g) (hgBound : ∀ x, |g x| ≤ G) :
    Tendsto (fun ħ => (∫ x, g x * Real.exp (-(f x - f x₀) / ħ)) /
      Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det)) (𝓝[>] 0) (𝓝 (g x₀)) := by
  sorry

/-- Contour factor of one eigen-coordinate: a negative-curvature direction is rotated,
`y ↦ −i y`; a positive one is left on the real axis. -/
noncomputable def rotationFactor (κ : ℝ) : ℂ :=
  if κ < 0 then -Complex.I else 1

/-- **Prescription (an explicit definition, not a theorem).** One half of the Gaussian integral
about a saddle of action `Sb` with symmetric Hessian `H`, written in the eigenbasis of `H`
(eigenvalues `κᵢ`), with each eigen-coordinate `yᵢ` replaced by `rᵢ yᵢ` and `dyᵢ` by `rᵢ dyᵢ`,
`rᵢ = rotationFactor κᵢ`. -/
noncomputable def rotatedSaddleIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ y : ι → ℝ,
    Complex.exp (-((Sb : ℂ) + ∑ i, (hH.eigenvalues i : ℂ) *
      (rotationFactor (hH.eigenvalues i) * y i) ^ 2 / 2) / ħ) *
    ∏ i, rotationFactor (hH.eigenvalues i)

/-- Evaluation of the prescription: for a nondegenerate saddle with exactly one negative
eigenvalue, `Z_b = −i · ½ √((2πħ)ᴺ / |det H|) e^{−Sb/ħ}`. -/
theorem rotatedSaddleIntegral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) (hħ : 0 < ħ) (hDet : H.det ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1) :
    rotatedSaddleIntegral H hH Sb ħ = -Complex.I *
      ((1 / 2 * Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) *
        Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  sorry

/-- The well partition function of the `N`-bead polymer, `Z₀ = ∫_{ℝᴺ} e^{−f/ħ}`. -/
noncomputable def ringPolymerPartition {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (ħ : ℝ) : ℝ :=
  ∫ x, Real.exp (-f x / ħ)

/-- The rate `Γ = (2/ħ) Im F` with `F = −ħ log Z`, `Z = Z₀ + Z_b`, i.e. `Γ = −2 arg Z`, where the
barrier contribution `Z_b` is the eigenbasis prescription `rotatedSaddleIntegral`. -/
noncomputable def ringPolymerImFRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((ringPolymerPartition f ħ : ℂ) + rotatedSaddleIntegral H hH Sb ħ)

/-- **`N`-dimensional Im F rate under the Gaussian barrier prescription.** For a ring-polymer
action `f` with a nondegenerate minimum `x₀` (Hessian `A ≻ 0`), and with the barrier contribution
`Z_b` the Gaussian prescription `rotatedSaddleIntegral` in **free parameters** `Sb > f x₀` and a
symmetric `H` with exactly one negative eigenvalue and no zero eigenvalue,
`Γ ~ √(det A / |det H|) e^{−(Sb − f x₀)/ħ}` as `ħ → 0⁺`. `Sb` and `H` are not tied to `f`: the
imaginary part of `Z` comes from the prescription, not from a saddle of `f`. -/
theorem ringPolymerImF_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb : ℝ) (hDetH : H.det ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1)
    (hBarrier : f x₀ < Sb) :
    Tendsto (fun ħ => ringPolymerImFRate f H hH Sb ħ /
      (Real.sqrt (A.det / |H.det|) * Real.exp (-(Sb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- The discretised Euclidean action of an `N`-bead ring polymer with imaginary-time step `Δτ`,
`S(q) = Σₖ [m (q_{k+1} − q_k)² / (2Δτ) + Δτ V(q_k)]`, indices modulo `N`. This is the `f`
to which `laplace_asymptotic_pi` and `ringPolymerImF_asymptotic` are applied. -/
noncomputable def ringPolymerAction (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ)
    (q : Fin N → ℝ) : ℝ :=
  ∑ k, (m * (q (k + 1) - q k) ^ 2 / (2 * Δτ) + Δτ * V (q k))

/-- On a collapsed (constant) polymer the action is `N Δτ V(x)`, the classical Boltzmann
exponent `β V(x)` with `β = N Δτ`. -/
theorem ringPolymerAction_const (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    ringPolymerAction N m Δτ V (fun _ => x) = N * Δτ * V x := by
  sorry

end Coelestis.RateTheory
