import CoelestisStatements.RateTheory.InstantonBarrierSaddle

/-!
# The `N`-dimensional (ring-polymer) Im F rate with the barrier contribution from the action (RT-13)

Theory. `InstantonRingPolymer` evaluates the `N`-bead Im F rate with the barrier contribution
`Z_b` **prescribed** as a closed Gaussian in free parameters `Sb` and `H` (RT-13.18, RT-13.19).
`InstantonBarrierSaddle` takes `Z_b` from the action itself, but only in one dimension
(RT-13.69, RT-13.70). This module does the `N`-dimensional version: `Z_b` is the integral of
`e^{−F/ħ}` over the contour through the barrier saddle `x_b` on which every negative-curvature
eigen-direction of the Hessian is rotated `y ↦ −i y`, with one half kept. Here `F` is an entire
continuation of the action `f`, so `Sb = f(x_b)` and the Hessian `H` at `x_b` are derived from `f`.

Setting (all explicit hypotheses):
* `f : ℝᴺ → ℝ` with derivative `f'` everywhere; a separated nondegenerate global minimum `x₀`
  with positive-definite Hessian `A` and `e^{−(f − f(x₀))}` integrable, as in
  `ringPolymerImF_asymptotic`;
* a critical point `x_b` of `f` at which `f'` has derivative `f_b''` with
  `f_b''(h)(h) = hᵀ H h`;
* real orthonormal eigenvectors `v i` of `H` with eigenvalues `κ i ≠ 0`, exactly one of them
  negative (the eigenbasis is part of the data, so the contour is explicit);
* an entire continuation `F : ℂᴺ → ℂ` of `f` (`F x = f x` on `ℝᴺ`, complex differentiable
  everywhere with derivative `F'`, and `F'` complex differentiable at `x_b`);
* on the rotated contour `z(y) = x_b + Σᵢ rᵢ yᵢ vᵢ` (`rᵢ = −i` for `κᵢ < 0`, else `1`), `Re F`
  exceeds `f(x_b)` by a positive amount away from `y = 0`, and `e^{−(Re F − f(x_b))}` is
  integrable. `Im F` on the contour is unrestricted, so the integrand oscillates; the contour
  is not assumed to be a steepest-descent surface.

Contents.
* `laplace_asymptotic_pi_complex_phase_of_taylor` and `laplace_asymptotic_pi_complex_phase`:
  Laplace's method in `ℝᴺ` for `∫ e^{−(R + iP)/ħ}`, with `R` having a separated nondegenerate
  minimum (Hessian `A ≻ 0`) and `P` stationary to second order there: the ratio to
  `√((2πħ)ᴺ/det A)` tends to `1`. The first takes second-order Taylor bounds, the second
  derivative hypotheses (the `N`-dimensional analogue of RT-13.66).
* `saddleContourIntegral F x_b v κ ħ = ½ ∫_{ℝᴺ} e^{−F(z(y))/ħ} ∏ᵢ rᵢ dy`.
* `saddleContourIntegral_asymptotic`:
  `Z_b / (½ √((2πħ)ᴺ/|det H|) e^{−f(x_b)/ħ}) → −i`, the value of the prescription
  `rotatedSaddleIntegral_eq` (RT-13.18) with `Sb = f(x_b)` and `H` the Hessian of `f`. The
  Hessian of `Re F` along the contour (`diag |κᵢ|`) and the vanishing of the second-order
  imaginary phase are derived from the Cauchy–Riemann identification `F' = f'`, `F'' = f''`
  on `ℝᴺ`.
* `saddleContourImFRate_asymptotic`: `Γ = −2 arg(Z₀ + Z_b)` satisfies
  `Γ / (√(det A/|det H|) e^{−(f(x_b) − f(x₀))/ħ}) → 1`. The barrier height
  `f(x_b) − f(x₀) > 0` is derived (the two Hessians differ, so `x_b ≠ x₀`).

Version: finite `N`, leading order. The factor `½`, the rotation of the negative-curvature
direction into the lower half plane and the unit Jacobian of the orthonormal eigen-coordinates
are the Langer/Callan–Coleman prescription, written into `saddleContourIntegral` exactly as in
`rotatedSaddleIntegral`.

Not covered: a derivation of the `½` and of the lower-half-plane choice beyond the quadratic
model; the identification of `f(x_b)` with the continuum bounce action `S₀` and of `H` with the
fluctuation operator at the sampled bounce; the near-zero translation mode as `N → ∞`; an
`N`-dimensional error bound; field theory and the finite-temperature crossover.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory

/-- Real part of the rotated displacement: the eigen-coordinates of nonnegative curvature,
`Σ_{κᵢ ≥ 0} yᵢ vᵢ`. -/
noncomputable def saddleContourRe {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (κ : ι → ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  ∑ i, (if κ i < 0 then 0 else y i) • v i

/-- Imaginary part of the rotated displacement: the negative-curvature eigen-coordinates
rotated `yᵢ ↦ −i yᵢ`, `−Σ_{κᵢ < 0} yᵢ vᵢ`. -/
noncomputable def saddleContourIm {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (κ : ι → ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  ∑ i, (if κ i < 0 then -y i else 0) • v i

/-- The point `z(y) = x_b + Σᵢ rᵢ yᵢ vᵢ` of the rotated contour through the barrier saddle,
`rᵢ = rotationFactor κᵢ`. -/
noncomputable def saddleContourPoint {ι : Type*} [Fintype ι] (xb : ι → ℝ) (v : ι → ι → ℝ)
    (κ : ι → ℝ) (y : ι → ℝ) : ι → ℂ :=
  fun j => ((xb j + saddleContourRe v κ y j : ℝ) : ℂ) + Complex.I * (saddleContourIm v κ y j : ℂ)

/-- **Barrier contribution of the action in `N` dimensions.** One half of `∫ e^{−F(z)/ħ} dz`
over the rotated contour `z(y)`, with `dz = ∏ᵢ rᵢ dy` in the orthonormal eigen-coordinates.
The half and the rotation are the Langer/Callan–Coleman prescription, as in
`rotatedSaddleIntegral`; the integrand is the action, not its quadratic model. -/
noncomputable def saddleContourIntegral {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℂ)
    (xb : ι → ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ) (ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ y : ι → ℝ, Complex.exp (-F (saddleContourPoint xb v κ y) / ħ) *
    ∏ i, rotationFactor (κ i)

/-- The `N`-bead rate `Γ = (2/ħ) Im F = −2 arg(Z₀ + Z_b)` with the barrier contribution taken
from the continued action `F`. -/
noncomputable def saddleContourImFRate {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (F : (ι → ℂ) → ℂ) (xb : ι → ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ) (ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((ringPolymerPartition f ħ : ℂ) + saddleContourIntegral F xb v κ ħ)

/-- **Laplace's method with a complex phase in `ℝᴺ` (Taylor form).** Let `R` have a separated
global minimum at `x₀` with second-order expansion `R(x₀ + h) = R(x₀) + hᵀAh/2 + o(‖h‖²)`,
`A` positive definite, and let `P(x₀ + h) = P(x₀) + o(‖h‖²)`. Then
`∫ e^{−((R − R(x₀)) + i(P − P(x₀)))/ħ} / √((2πħ)ᴺ/det A) → 1` as `ħ → 0⁺`. -/
theorem laplace_asymptotic_pi_complex_phase_of_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R P : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (hRCont : Continuous R) (hPCont : Continuous P)
    (hRTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |R (x₀ + h) - R x₀ - h ⬝ᵥ (A *ᵥ h) / 2| ≤ ε * ‖h‖ ^ 2)
    (hPTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ → |P (x₀ + h) - P x₀| ≤ ε * ‖h‖ ^ 2)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀)))) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **Laplace's method with a complex phase in `ℝᴺ`.** Let `R` have derivative `R'`
everywhere, `R'` derivative `R''` at a separated global minimum `x₀` with
`R''(h)(h) = hᵀAh`, `A ≻ 0`, and `e^{−(R − R(x₀))}` integrable; let `P` have derivative `P'`
everywhere with `P'(x₀) = 0` and `P'` derivative `P''` at `x₀` with `P''(h)(h) = 0`. Then
`∫ e^{−((R − R(x₀)) + i(P − P(x₀)))/ħ} / √((2πħ)ᴺ/det A) → 1` as `ħ → 0⁺`. This is the
`N`-dimensional analogue of `laplace_asymptotic_complex_phase`. -/
theorem laplace_asymptotic_pi_complex_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R P : (ι → ℝ) → ℝ) (R' P' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (R'' P'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ)
    (hRDeriv : ∀ x, HasFDerivAt R (R' x) x) (hR'Deriv : HasFDerivAt R' R'' x₀)
    (hHess : ∀ h, R'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀))))
    (hPDeriv : ∀ x, HasFDerivAt P (P' x) x) (hP'Deriv : HasFDerivAt P' P'' x₀)
    (hPHess : ∀ h, P'' h h = 0) (hPCrit : P' x₀ = 0) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **Steepest-descent asymptotics of the `N`-dimensional barrier contribution of the action.**
For a critical point `x_b` of `f` whose Hessian `H` has an orthonormal eigenbasis `vᵢ` with
eigenvalues `κᵢ ≠ 0`, exactly one negative, and an entire continuation `F` of `f` whose real
part on the rotated contour has a separated minimum at `y = 0`,
`Z_b(ħ) / (½ √((2πħ)ᴺ/|det H|) e^{−f(x_b)/ħ}) → −i` as `ħ → 0⁺`. -/
theorem saddleContourIntegral_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (fb'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (xb : ι → ℝ)
    (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (F : (ι → ℂ) → ℂ) (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ))
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Barrier : HasFDerivAt f' fb'' xb)
    (hCritB : f' xb = 0) (hHessB : ∀ h, fb'' h h = h ⬝ᵥ (H *ᵥ h))
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i) (hκ : ∀ i, κ i ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => κ i < 0).card = 1)
    (hExt : ∀ x : ι → ℝ, F (fun j => (x j : ℂ)) = f x)
    (hFDeriv : ∀ z, HasFDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (fun j => (xb j : ℂ)))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ y : ι → ℝ, δ ≤ ‖y‖ →
      f xb + η ≤ (F (saddleContourPoint xb v κ y)).re)
    (hIntC : Integrable (fun y : ι → ℝ =>
      Real.exp (-((F (saddleContourPoint xb v κ y)).re - f xb)))) :
    Tendsto (fun ħ => saddleContourIntegral F xb v κ ħ /
      ((1 / 2 * Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) *
        Real.exp (-f xb / ħ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
  sorry

/-- **`N`-dimensional (ring-polymer) Im F rate with the barrier contribution from the
action.** With the reactant well a separated nondegenerate minimum `x₀` of `f` (Hessian
`A ≻ 0`), a barrier critical point `x_b` whose Hessian `H` has an orthonormal eigenbasis with
eigenvalues `κᵢ ≠ 0`, exactly one negative, and the barrier contribution the rotated-contour
integral of the entire continuation `F` of `f`,
`Γ(ħ) / (√(det A/|det H|) e^{−(f(x_b) − f(x₀))/ħ}) → 1` as `ħ → 0⁺`. Here `Sb = f(x_b)` and
`H` are derived from `f`, and `f(x_b) > f(x₀)` follows from the separation. -/
theorem saddleContourImFRate_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (fb'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (xb : ι → ℝ)
    (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (F : (ι → ℂ) → ℂ) (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ))
    (hf'Barrier : HasFDerivAt f' fb'' xb)
    (hCritB : f' xb = 0) (hHessB : ∀ h, fb'' h h = h ⬝ᵥ (H *ᵥ h))
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i) (hκ : ∀ i, κ i ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => κ i < 0).card = 1)
    (hExt : ∀ x : ι → ℝ, F (fun j => (x j : ℂ)) = f x)
    (hFDeriv : ∀ z, HasFDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (fun j => (xb j : ℂ)))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ y : ι → ℝ, δ ≤ ‖y‖ →
      f xb + η ≤ (F (saddleContourPoint xb v κ y)).re)
    (hIntC : Integrable (fun y : ι → ℝ =>
      Real.exp (-((F (saddleContourPoint xb v κ y)).re - f xb)))) :
    Tendsto (fun ħ => saddleContourImFRate f F xb v κ ħ /
      (Real.sqrt (A.det / |H.det|) * Real.exp (-(f xb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  sorry

end Coelestis.RateTheory
