import Coelestis.RateTheory.InstantonApproxZeroMode
import Coelestis.RateTheory.InstantonBarrierSaddle
import Coelestis.RateTheory.InstantonBounceAction
import Coelestis.RateTheory.InstantonBounceExistence
import Coelestis.RateTheory.InstantonContinuumLink
import Coelestis.RateTheory.InstantonContourContinuation
import Coelestis.RateTheory.InstantonDeterminant
import Coelestis.RateTheory.InstantonErrorRates
import Coelestis.RateTheory.InstantonJacobiExistence
import Coelestis.RateTheory.InstantonLaplaceError
import Coelestis.RateTheory.InstantonMonodromyDerivative
import Coelestis.RateTheory.InstantonPeriodicGY
import Coelestis.RateTheory.InstantonPeriodicGYLimit
import Coelestis.RateTheory.InstantonPrimedDeterminant
import Coelestis.RateTheory.InstantonPrimedLimit
import Coelestis.RateTheory.InstantonRateLaplace
import Coelestis.RateTheory.InstantonRingPolymer
import Coelestis.RateTheory.InstantonSaddleContour
import Coelestis.RateTheory.InstantonSampledZeroMode
import Coelestis.RateTheory.InstantonSecondOrderRate

/-!
# Semiclassical instanton rate theory: assembly (RT-13)

This module names the headline results of RT-13 in one place; each is proved in a component
module and re-exposed here unchanged.

* Bounce: action of a bounce path = WKB integral (`InstantonBounceAction`); existence of the
  bounce for a `C¹` barrier with simple turning points and its action (`InstantonBounceExistence`);
  uniqueness up to time translation (`InstantonContinuumLink`).
* Continuum link and zero mode (`InstantonContinuumLink`): the sampled ring-polymer action
  converges to the bounce action; the translation family has constant action; the bounce
  velocity is a nonzero Jacobi field.
* Steepest descent (`InstantonRateLaplace`, `InstantonRingPolymer`): Gaussian determinant;
  `N`-dimensional Laplace method; the Im F rate in one dimension and for an `N`-bead ring
  polymer under the Gaussian barrier prescription, whose `Sb`, `κ` and `H` are free parameters
  not tied to the action.
* Barrier from the action (`InstantonBarrierSaddle`): Laplace's method with a complex phase; the
  barrier contribution as the rotated-contour integral of the entire continuation of `f`
  itself, with `Sb = f(x_b)` and `κ = f''(x_b)` derived at a critical point `x_b`; the
  one-dimensional Im F rate with this contribution. The Gaussian prescription is its quadratic
  model.
* Fluctuation determinant and collective coordinate (`InstantonDeterminant`): discrete
  Gel'fand–Yaglom identity and its limit `y(L)/L`; the zero-mode norm `S₀/m` (continuum and
  sampled ring) and the collective-coordinate factor `2T √(S₀/(2πħ))`.
* Primed determinant (`InstantonPrimedDeterminant`): `det A = λ₀ · det' A`, the regularised
  limit `det(A + ε)/ε → det' A`, and the residual bound locating a near-zero eigenvalue.
* Periodic Gel'fand–Yaglom (`InstantonPeriodicGY`, `InstantonPeriodicGYLimit`): the cyclic
  fluctuation determinant as `tr(T_n ⋯ T_1) − 2` (discrete monodromy), its continuum limit
  `tr M(L) − 2`, and the primed determinant of a periodic matrix with an exact zero mode as the
  `ε`-limit of `(m/Δτ²)ⁿ (tr M_ε − 2)/ε`.
* Jacobi equation (`InstantonJacobiExistence`): global solutions for continuous `W`, so both
  Gel'fand–Yaglom limits hold with the solutions constructed.
* Continuum primed determinant (`InstantonMonodromyDerivative`, `InstantonPrimedLimit`):
  `tr M_ε(L)` is differentiable in `ε` with an explicit derivative; the bead limit and `ε → 0`
  commute, so normalised discrete primed determinants with exact zero modes converge to it.
* Sampled bounce (`InstantonSampledZeroMode`): its fluctuation matrix has a near-zero
  eigenvalue `λ → 0` with `det = λ · det'`.
* Prescription (`InstantonContourContinuation`): the half-line Gaussian continued analytically
  from `Re b > 0` to `b → κ < 0` through `Im b > 0` equals one half of the rotated full-line
  integral, `−(i/2) √(π/|κ|)`. This derives the factor `½` and the sign for the quadratic model
  of the barrier only, not for the partition function of a given potential.
* Rates (`InstantonErrorRates`, `InstantonSecondOrderRate`): first-order `O(Δτ)` bounds for the
  Störmer scheme and both Gel'fand–Yaglom limits under a Lipschitz `W`; second-order `O(Δτ²)`
  bounds for both limits when `W ∈ C²` (periodic `W` for the periodic limit).
* Approximate zero mode (`InstantonApproxZeroMode`): the exact-zero-mode hypothesis is replaced
  by a near-zero eigenvalue `λ_n → 0`, with `|(Δτ²/m)ⁿ det'_λ C_n − D_n| ≤ C |λ|`; for the
  sampled bounce this gives the continuum primed determinant directly.
* Laplace error (`InstantonLaplaceError`): one-dimensional Laplace integral with absolute error
  `C ħ^{3/2}`, i.e. relative error `O(ħ)`, for an action with bounded fourth derivative near a
  separated nondegenerate minimum.

Not covered:
* in `N` dimensions (ring polymer) the imaginary part of `Z` is still prescribed: `Z_b` is a
  closed Gaussian in free `Sb` and `H`, not computed from the action (the one-dimensional
  version from the action is `instanton_imF_rate_contour`);
* the factor `½` and the lower-half-plane choice for a non-quadratic action (a definition in
  `contourBarrierContribution`);
* no link `Sb = S₀` (barrier action equals bounce action) or `H` = Hessian at the sampled bounce:
  the sampled bounce is not shown to be (near) an exact saddle of the ring-polymer action, i.e.
  its approximate stationarity is unproved;
* no assembled Callan–Coleman rate `Γ ≈ 2T √(S₀/2πħ) |det/det′|^{1/2} e^{−S₀/ħ}` combining the
  zero-mode factor, `det′` and the Im F rate;
* the `N`-dimensional Laplace error bound and the error of the ring-polymer Im F rate; the full
  Faddeev–Popov change of variables in `ℝᴺ`; convergence of the ring-polymer Hessian spectrum.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory Real Matrix

namespace Coelestis.RateTheory

/-- Action of a given bounce path equals the WKB barrier integral. Re-exposes `bounce_action_eq_twice_wkb`. -/
theorem instanton_bounce_action_eq_twice_wkb (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₁ τ₂ : ℝ)
    (hm : 0 < m) (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₂, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E)
    (hReach : q τ₁ = b) (hReturn : q τ₂ = a)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    euclideanActionFrom m E V q τ₀ τ₂ = 2 * wkbBarrierIntegral m E V a b := by
  exact bounce_action_eq_twice_wkb m E a b V V' q q' q'' τ₀ τ₁ τ₂ hm hOrder₀₁ hOrder₁₂ hVDeriv hqDeriv hq'Deriv hEOM hStart hRest hTurn hReach hReturn hOut hBack

/-- A bounce exists for a C¹ barrier with simple turning points, and its action is `2 ∫_a^b √(2m(V − E))`. Re-exposes `exists_bounce_action_eq_twice_wkb`. -/
theorem instanton_bounce_exists (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hVDiff : Differentiable ℝ V) (hV'Cont : Continuous (deriv V))
    (hA : V a = E) (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x)
    (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce m V a b T q q' ∧
      euclideanActionFrom m E V q 0 (2 * T) = 2 * wkbBarrierIntegral m E V a b := by
  exact exists_bounce_action_eq_twice_wkb m E a b V hm hab hVDiff hV'Cont hA hB hInside hSlopeA hSlopeB

/-- The bounce is unique (half-period `τ(b)`, position and velocity). Re-exposes `bounce_unique`. -/
theorem instanton_bounce_unique (m E a b T₁ T₂ : ℝ) (V q₁ q₁' q₂ q₂' : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a)
    (hSlopeB : deriv V b < 0) (hBounce₁ : IsBounce m V a b T₁ q₁ q₁')
    (hBounce₂ : IsBounce m V a b T₂ q₂ q₂') :
    T₁ = bounceTimeFunction m E V a b ∧ T₁ = T₂ ∧
      ∀ τ ∈ Icc 0 (2 * T₁), q₁ τ = q₂ τ ∧ q₁' τ = q₂' τ := by
  exact bounce_unique m E a b T₁ T₂ V q₁ q₁' q₂ q₂' hm hab hT₁ hT₂ hVDiff hA hB hInside hSlopeA hSlopeB hBounce₁ hBounce₂

/-- The ring-polymer action of the sampled bounce tends to the bounce action. Re-exposes `bounce_ringPolymerAction_tendsto`. -/
theorem instanton_ringPolymer_continuum_limit (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) m (2 * T / (N + 1)) (fun x => V x - E)
      (sampledPath N (2 * T) q)) atTop (𝓝 (2 * wkbBarrierIntegral m E V a b)) := by
  exact bounce_ringPolymerAction_tendsto m E a b T V q q' hm hT hVDiff hA hBounce

/-- Every time translate of the periodically continued bounce has the bounce action. Re-exposes `bounce_translates_action`. -/
theorem instanton_zero_mode_action (m E a b T c : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    euclideanActionFrom m E V
      (fun τ => periodicContinuation (2 * T) (by linarith) q (τ + c)) 0 (2 * T) =
      2 * wkbBarrierIntegral m E V a b := by
  exact bounce_translates_action m E a b T c V q q' hm hT hVDiff hA hBounce

/-- The bounce velocity is a Jacobi field (zero mode of the fluctuation operator). Re-exposes `bounce_velocity_jacobi`. -/
theorem instanton_zero_mode_jacobi (m a b T : ℝ) (V V'' q q' : ℝ → ℝ)
    (hV2 : ∀ x, HasDerivAt (deriv V) (V'' x) x) (hBounce : IsBounce m V a b T q q') :
    ∀ τ ∈ Ioo 0 (2 * T), HasDerivAt q' (deriv V (q τ) / m) τ ∧
      HasDerivAt (fun σ => deriv V (q σ) / m) (V'' (q τ) * q' τ / m) τ := by
  exact bounce_velocity_jacobi m a b T V V'' q q' hV2 hBounce

/-- Gaussian fluctuation determinant. Re-exposes `gaussian_integral_posDef`. -/
theorem instanton_gaussian_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (ħ : ℝ) (hħ : 0 < ħ) :
    ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * ħ)) =
      Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) := by
  exact gaussian_integral_posDef A hA ħ hħ

/-- N-dimensional Laplace method. Re-exposes `laplace_asymptotic_pi`. -/
theorem instanton_laplace_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ) (G : ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hgCont : Continuous g) (hgBound : ∀ x, |g x| ≤ G) :
    Tendsto (fun ħ => (∫ x, g x * Real.exp (-(f x - f x₀) / ħ)) /
      Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det)) (𝓝[>] 0) (𝓝 (g x₀)) := by
  exact laplace_asymptotic_pi f g f' f'' x₀ A G hfDeriv hf'Deriv hHess hA hSep hInt hgCont hgBound

/-- One-dimensional Im F rate. Re-exposes `imFreeEnergyRate_asymptotic`. -/
theorem instanton_imF_rate_one_dim (f f' : ℝ → ℝ) (x₀ f₂ Sb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hκ : κ < 0) (hBarrier : f x₀ < Sb) :
    Tendsto (fun ħ => imFreeEnergyRate f Sb κ ħ /
      (Real.sqrt (f₂ / (-κ)) * Real.exp (-(Sb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  exact imFreeEnergyRate_asymptotic f f' x₀ f₂ Sb κ hfDeriv hf'Deriv hCurv hSep hInt hκ hBarrier

/-- N-bead ring-polymer Im F rate. Re-exposes `ringPolymerImF_asymptotic`. -/
theorem instanton_imF_rate_ring_polymer {ι : Type*} [Fintype ι] [DecidableEq ι]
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
  exact ringPolymerImF_asymptotic f f' f'' x₀ A hfDeriv hf'Deriv hHess hA hSep hInt H hH Sb hDetH hOneNeg hBarrier

/-- Barrier contribution of the action along the rotated contour has the Gaussian asymptotics, with `Sb = f(x_b)` and `κ = f''(x_b)` derived. Re-exposes `contourBarrierContribution_asymptotic`. -/
theorem instanton_barrier_from_action (f f' : ℝ → ℝ) (F F' : ℂ → ℂ) (xb κ : ℝ)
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
  exact contourBarrierContribution_asymptotic f f' F F' xb κ hfDeriv hf'Barrier hCritB hκ hExt
    hFDeriv hF'Diff hSepC hIntC

/-- One-dimensional Im F rate with the barrier contribution computed from the action. Re-exposes `contourImFreeEnergyRate_asymptotic`. -/
theorem instanton_imF_rate_contour (f f' : ℝ → ℝ) (F F' : ℂ → ℂ) (x₀ f₂ xb κ : ℝ)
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
  exact contourImFreeEnergyRate_asymptotic f f' F F' x₀ f₂ xb κ hfDeriv hf'Deriv hCurv hSep hInt
    hf'Barrier hCritB hκ hExt hFDeriv hF'Diff hSepC hIntC

/-- Discrete Gel'fand–Yaglom identity: the normalised fluctuation determinant is the Störmer scheme for the Jacobi equation. Re-exposes `discrete_gelfand_yaglom`. -/
theorem instanton_discrete_gelfand_yaglom (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    Δ * (Δ ^ 2 / m) ^ N * (jacobiMatrix N m Δ W).det = gyScheme Δ m W (N + 1) := by
  exact discrete_gelfand_yaglom m Δ W hm hΔ N

/-- Gel'fand–Yaglom: the determinant ratio tends to `y(L)/L`. Re-exposes `gelfand_yaglom`. -/
theorem instanton_gelfand_yaglom (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    Tendsto (fun N : ℕ => (jacobiMatrix N m (L / (N + 1)) W).det /
      (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y L / L)) := by
  exact gelfand_yaglom m L W y y' hm hL hW hy hy' hy0 hy'0

/-- Collective-coordinate factor `2T √(S₀/(2πħ))`. Re-exposes `collective_coordinate_factor`. -/
theorem instanton_collective_coordinate (m E a b T ħ : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hħ : 0 < ħ) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    ∫ τ₀ in (0 : ℝ)..2 * T, Real.sqrt (m / (2 * Real.pi * ħ)) *
      Real.sqrt (∫ τ in (0 : ℝ)..2 * T,
        deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + τ₀)) τ ^ 2) =
      2 * T * Real.sqrt (2 * wkbBarrierIntegral m E V a b / (2 * Real.pi * ħ)) := by
  exact collective_coordinate_factor m E a b T ħ V q q' hm hT hħ hVDiff hA hBounce

/-- Discrete zero-mode norm of the sampled ring tends to `S₀/m`. Re-exposes `bounce_discrete_zero_mode_norm`. -/
theorem instanton_discrete_zero_mode_norm (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    Tendsto (fun N : ℕ => ∑ k : Fin (N + 1),
      (sampledPath N (2 * T) q (k + 1) - sampledPath N (2 * T) q k) ^ 2 / (2 * T / (N + 1)))
      atTop (𝓝 (2 * wkbBarrierIntegral m E V a b / m)) := by
  exact bounce_discrete_zero_mode_norm m E a b T V q q' hm hT hVDiff hA hBounce

/-- Regularised primed determinant: `det(A + ε)/ε → det' A` for an exact zero mode. Re-exposes `primedDet_eq_limit`. -/
theorem instanton_primed_det_limit {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (i₀ : ι) (hZero : hA.eigenvalues i₀ = 0) :
    Tendsto (fun ε : ℝ => (A + ε • (1 : Matrix ι ι ℝ)).det / ε) (𝓝[≠] 0)
      (𝓝 (primedDet hA i₀)) := by
  exact primedDet_eq_limit A hA i₀ hZero

/-- Near-zero mode factorisation `det A = λ · det' A` with `|λ| ≤ ‖A u‖/‖u‖`. Re-exposes `det_eq_small_eigenvalue_mul_primedDet`. -/
theorem instanton_near_zero_mode_factorisation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hu : u ≠ 0) (hSmall : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ η ^ 2 * (u ⬝ᵥ u)) :
    ∃ i, |hA.eigenvalues i| ≤ η ∧ A.det = hA.eigenvalues i * primedDet hA i := by
  exact det_eq_small_eigenvalue_mul_primedDet A hA u η hη hu hSmall

/-- Discrete periodic Gel'fand–Yaglom identity: `(Δτ²/m)ⁿ det C_n = tr(T_n ⋯ T_1) − 2`. Re-exposes `periodic_gelfand_yaglom_discrete`. -/
theorem instanton_periodic_gelfand_yaglom_discrete (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0)
    (k : ℕ) :
    (Δ ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m Δ W).det =
      (transferProd Δ m W (k + 3)).trace - 2 := by
  exact periodic_gelfand_yaglom_discrete m Δ W hm hΔ k

/-- Primed determinant of the periodic fluctuation matrix from the monodromy: `(m/Δτ²)ⁿ (tr M_ε − 2)/ε → det'`. Re-exposes `periodic_primedDet_eq_limit`. -/
theorem instanton_periodic_primed_det (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (k : ℕ)
    (i₀ : Fin (k + 3))
    (hZero : (periodicJacobi_isHermitian (k + 3) m Δ W).eigenvalues i₀ = 0) :
    Tendsto (fun ε : ℝ => (m / Δ ^ 2) ^ (k + 3) *
        ((transferProd Δ m (fun t => W t + ε) (k + 3)).trace - 2) / ε) (𝓝[≠] 0)
      (𝓝 (primedDet (periodicJacobi_isHermitian (k + 3) m Δ W) i₀)) := by
  exact periodic_primedDet_eq_limit m Δ W hm hΔ k i₀ hZero

/-- Periodic Gel'fand–Yaglom: the normalised periodic determinant tends to `tr M(L) − 2`. Re-exposes `periodic_gelfand_yaglom`. -/
theorem instanton_periodic_gelfand_yaglom (m L : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t) (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det)) atTop
      (𝓝 ((monodromy u u' v v' L).trace - 2)) := by
  exact periodic_gelfand_yaglom m L W u u' v v' hm hL hW hu hu' hu0 hu'0 hv hv' hv0 hv'0

/-- Global solutions of the Jacobi equation for continuous `W`. Re-exposes `jacobi_solution_exists`. -/
theorem instanton_jacobi_solution_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (a b : ℝ) :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (W t * y t / m) t) ∧
      y 0 = a ∧ y' 0 = b := by
  exact jacobi_solution_exists m W hm hW a b

/-- Gel'fand–Yaglom with the Jacobi solution constructed. Re-exposes `gelfand_yaglom_of_continuous`. -/
theorem instanton_gelfand_yaglom_of_continuous (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (W t * y t / m) t) ∧
      y 0 = 0 ∧ y' 0 = 1 ∧
      Tendsto (fun N : ℕ => (jacobiMatrix N m (L / (N + 1)) W).det /
        (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y L / L)) := by
  exact gelfand_yaglom_of_continuous m L W hm hL hW

/-- Periodic Gel'fand–Yaglom with the fundamental solutions constructed. Re-exposes `periodic_gelfand_yaglom_of_continuous`. -/
theorem instanton_periodic_gelfand_yaglom_of_continuous (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ u u' v v' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' (W t * u t / m) t) ∧ u 0 = 1 ∧ u' 0 = 0 ∧
      (∀ t, HasDerivAt v (v' t) t) ∧ (∀ t, HasDerivAt v' (W t * v t / m) t) ∧
      v 0 = 0 ∧ v' 0 = 1 ∧
      Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det)) atTop
        (𝓝 ((monodromy u u' v v' L).trace - 2)) := by
  exact periodic_gelfand_yaglom_of_continuous m L W hm hL hW

/-- Continuum primed determinant: `tr M_ε(L)` is differentiable in `ε` at `0`, with the derivative given by the unperturbed fundamental solutions. Re-exposes `monodromy_trace_hasDerivAt`. -/
theorem instanton_monodromy_trace_derivative (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) :
    HasDerivAt (fun ε => (monodromy (uF ε) (u'F ε) (vF ε) (v'F ε) L).trace)
      (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0)) 0 := by
  exact monodromy_trace_hasDerivAt m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0

/-- Exchange of limits: the discrete `ε`-derivatives converge to the continuum `∂_ε tr M_ε(L)|₀`. Re-exposes `discreteTraceDeriv_tendsto`. -/
theorem instanton_primed_limits_commute (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) :
    Tendsto (discreteTraceDeriv m L W) atTop
      (𝓝 (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0))) := by
  exact discreteTraceDeriv_tendsto m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0

/-- With exact discrete zero modes, `(Δτ²/m)ⁿ det' C_n → ∂_ε tr M_ε(L)|₀`. Re-exposes `primedDet_tendsto_continuum`. -/
theorem instanton_primed_det_continuum_limit (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) (i : ∀ k : ℕ, Fin (k + 3))
    (hZero : ∀ k : ℕ,
      (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues (i k) = 0) :
    Tendsto (fun k : ℕ => ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
        primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) (i k)) atTop
      (𝓝 (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0))) := by
  exact primedDet_tendsto_continuum m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0 i hZero

/-- The sampled translation mode of the bounce has residual `‖J u‖ ≤ ε ‖u‖` for many beads. Re-exposes `sampled_bounce_near_zero_mode`. -/
theorem instanton_sampled_near_zero_mode (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, sampledTranslation (N + 2) P q ≠ 0 ∧
      (sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) ⬝ᵥ
        (sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) ≤
        ε ^ 2 * (sampledTranslation (N + 2) P q ⬝ᵥ sampledTranslation (N + 2) P q) := by
  exact sampled_bounce_near_zero_mode m P q q' V1 V2 hm hP hq hq' hV1 hV2 hPer hMove ε hε

/-- The sampled bounce fluctuation matrix has a near-zero eigenvalue `λ` with `det = λ · det'`. Re-exposes `sampled_bounce_small_eigenvalue`. -/
theorem instanton_sampled_small_eigenvalue (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i| ≤ ε ∧
      (sampledFluctuation N m P q V2).det =
        (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))) i := by
  exact sampled_bounce_small_eigenvalue m P q q' V1 V2 hm hP hq hq' hV1 hV2 hPer hMove ε hε

open Complex in
/-- Rotated-contour prescription from analytic continuation: the continued half-line Gaussian at `b → κ < 0` from `Im b > 0` equals one half of the rotated full-line integral. Re-exposes `rotated_contour_justified`. -/
theorem instanton_rotated_contour_justified (κ : ℝ) (hκ : κ < 0) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G continuationDomain)
    (hEq : ∀ b : ℂ, 0 < b.re → G b = ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2)) :
    Tendsto G (𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ))
      (𝓝 ((1 / 2 : ℂ) *
        (rotationFactor κ * ∫ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2)))) := by
  exact rotated_contour_justified κ hκ G hG hEq

/-- First-order rate for the Störmer scheme: errors `≤ C Δτ` for Lipschitz `W`. Re-exposes `stormer_rate`. -/
theorem instanton_stormer_rate (m L ℓ : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) - y L| ≤
          C * (L / (N + 1)) ∧
        |(stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
            stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)) -
            y' L| ≤ C * (L / (N + 1)) := by
  exact stormer_rate m L ℓ W y y' hm hL hW hy hy' hLip

/-- Rate for the periodic Gel'fand–Yaglom limit: `≤ C Δτ` for Lipschitz `W`. Re-exposes `periodic_gelfand_yaglom_rate`. -/
theorem instanton_periodic_gelfand_yaglom_rate (m L ℓ : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (hW : Continuous W) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t) (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |((L / (N + 3)) ^ 2 / m) ^ (N + 3) * (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det -
        ((monodromy u u' v v' L).trace - 2)| ≤ C * (L / (N + 3)) := by
  exact periodic_gelfand_yaglom_rate m L ℓ W u u' v v' hm hL hW hu hu' hu0 hu'0 hv hv' hv0 hv'0 hLip

/-- With only approximate discrete zero modes `λ_n → 0`, `(Δτ²/m)ⁿ det'_{λ_n} C_n → ∂_ε tr M_ε(L)|₀`. Re-exposes `primedDet_tendsto_continuum_approx`. -/
theorem instanton_primed_det_continuum_limit_approx (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) (i : ∀ k : ℕ, Fin (k + 3))
    (hSmall : Tendsto (fun k : ℕ =>
      (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues (i k)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
        primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) (i k)) atTop
      (𝓝 (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0))) := by
  exact primedDet_tendsto_continuum_approx m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0 i hSmall

/-- The sampled bounce matrix has a near-zero eigenvalue `λ` with `det = λ · det'` and `(Δτ²/m)ⁿ det'` within `ε` of the continuum `∂_ε tr M_ε(P)|₀`. Re-exposes `sampled_bounce_primedDet_continuum`. -/
theorem instanton_sampled_primed_det_continuum (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((V2 (q t) + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((V2 (q t) + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i| ≤ ε ∧
      (sampledFluctuation N m P q V2).det =
        (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))) i ∧
      |((P / (N + 3)) ^ 2 / m) ^ (N + 3) *
          primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
            (fun τ => V2 (q (τ - P / (N + 3))))) i -
        monodromyTraceDeriv m P (uF 0) (u'F 0) (vF 0) (v'F 0)| ≤ ε := by
  exact sampled_bounce_primedDet_continuum m P q q' V1 V2 hm hP hq hq' hV1 hV2 hPer hMove uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0 ε hε

/-- Second-order Dirichlet Gel'fand–Yaglom rate: `≤ C Δτ²` for `W ∈ C²`. Re-exposes `gelfand_yaglom_rate_sq`. -/
theorem instanton_gelfand_yaglom_rate_sq (m L : ℝ) (W W1 W2 y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hW2 : Continuous W2) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |(jacobiMatrix N m (L / (N + 1)) W).det / (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det -
        y L / L| ≤ C * (L / (N + 1)) ^ 2 := by
  exact gelfand_yaglom_rate_sq m L W W1 W2 y y' hm hL hW hW1 hW2 hy hy' hy0 hy'0

/-- Second-order periodic Gel'fand–Yaglom rate: `≤ C Δτ²` for an `L`-periodic `W ∈ C²`. Re-exposes `periodic_gelfand_yaglom_rate_sq`. -/
theorem instanton_periodic_gelfand_yaglom_rate_sq (m L : ℝ) (W W1 W2 u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hW2 : Continuous W2) (hPer : ∀ t, W (t + L) = W t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |((L / (k + 3)) ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m (L / (k + 3)) W).det -
        ((monodromy u u' v v' L).trace - 2)| ≤ C * (L / (k + 3)) ^ 2 := by
  exact periodic_gelfand_yaglom_rate_sq m L W W1 W2 u u' v v' hm hL hW hW1 hW2 hPer hu hu' hu0 hu'0 hv hv' hv0 hv'0

/-- Laplace method with error bound: `|∫ e^{−(f − f(x₀))/ħ} − √(2πħ/a)| ≤ C ħ^{3/2}`. Re-exposes `laplace_error`. -/
theorem instanton_laplace_error (f f1 f2 f3 f4 : ℝ → ℝ) (x₀ δ₀ K : ℝ) (hδ₀ : 0 < δ₀) (hK : 0 ≤ K)
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, HasDerivAt f2 (f3 x) x) (hf3 : ∀ x, HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ y, |y - x₀| ≤ δ₀ → |f4 y| ≤ K) (hCrit : f1 x₀ = 0) (ha : 0 < f2 x₀)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable fun x => exp (-(f x - f x₀))) :
    ∃ C : ℝ, ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 →
      |(∫ x, exp (-(f x - f x₀) / ħ)) - √(2 * π * ħ / f2 x₀)| ≤ C * (ħ * √ħ) := by
  exact laplace_error f f1 f2 f3 f4 x₀ δ₀ K hδ₀ hK hf hf1 hf2 hf3 hf4 hCrit ha hSep hInt

/-- Laplace method with relative `O(ħ)` error. Re-exposes `laplace_relative_error`. -/
theorem instanton_laplace_relative_error (f f1 f2 f3 f4 : ℝ → ℝ) (x₀ δ₀ K : ℝ) (hδ₀ : 0 < δ₀)
    (hK : 0 ≤ K)
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, HasDerivAt f2 (f3 x) x) (hf3 : ∀ x, HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ y, |y - x₀| ≤ δ₀ → |f4 y| ≤ K) (hCrit : f1 x₀ = 0) (ha : 0 < f2 x₀)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable fun x => exp (-(f x - f x₀))) :
    ∃ C : ℝ, ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 →
      |(∫ x, exp (-(f x - f x₀) / ħ)) / √(2 * π * ħ / f2 x₀) - 1| ≤ C * ħ := by
  exact laplace_relative_error f f1 f2 f3 f4 x₀ δ₀ K hδ₀ hK hf hf1 hf2 hf3 hf4 hCrit ha hSep hInt

/-!
## Remaining numbered propositions (registration, 2026-12-24)

Every RT-13 proposition RT-13.3–RT-13.70 has a declaration in this file (RT-13.1/.2 are retired).
Re-exposed above: RT-13.6 `instanton_bounce_action_eq_twice_wkb`, .9 `instanton_gaussian_determinant`,
.11 `instanton_imF_rate_one_dim` and .19 `instanton_imF_rate_ring_polymer` (both under the Gaussian
barrier prescription, free `Sb`, `κ`, `H`), .15 `instanton_bounce_exists`,
.17 `instanton_laplace_asymptotic`, .21 `instanton_ringPolymer_continuum_limit`,
.24 `instanton_zero_mode_action`, .25 `instanton_zero_mode_jacobi`, .27 `instanton_bounce_unique`,
.29 `instanton_discrete_gelfand_yaglom`, .31 `instanton_gelfand_yaglom`,
.33 `instanton_collective_coordinate`, .34 `instanton_discrete_zero_mode_norm`,
.36 `instanton_primed_det_limit`, .38 `instanton_near_zero_mode_factorisation`,
.40 `instanton_periodic_gelfand_yaglom_discrete`, .41 `instanton_periodic_primed_det`,
.43 `instanton_periodic_gelfand_yaglom`, .44 `instanton_jacobi_solution_exists`,
.45 `instanton_gelfand_yaglom_of_continuous` and `instanton_periodic_gelfand_yaglom_of_continuous`,
.47 `instanton_monodromy_trace_derivative`, .50 `instanton_primed_limits_commute`,
.51 `instanton_primed_det_continuum_limit`, .52 `instanton_sampled_near_zero_mode`,
.53 `instanton_sampled_small_eigenvalue`, .55 `instanton_rotated_contour_justified` (quadratic
model only), .56 `instanton_stormer_rate`, .57 `instanton_periodic_gelfand_yaglom_rate`,
.60 `instanton_primed_det_continuum_limit_approx`, .61 `instanton_sampled_primed_det_continuum`,
.62 `instanton_gelfand_yaglom_rate_sq`, .63 `instanton_periodic_gelfand_yaglom_rate_sq`,
.64 `instanton_laplace_error`, .65 `instanton_laplace_relative_error`,
.69 `instanton_barrier_from_action`, .70 `instanton_imF_rate_contour` (headline).
The wrappers below re-expose the rest unchanged.
-/

/-- RT-13.3. Euclidean energy conservation `m/2 q̇² = V(q) − E` along a solution of `m q̈ = V'(q)` starting at rest at a turning point. Re-exposes `euclidean_energy_conservation`. -/
theorem instanton_euclidean_energy_conservation (m E : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₂ : ℝ)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₂, m * q'' τ = V' (q τ))
    (hRest : q' τ₀ = 0) (hTurn : V (q τ₀) = E) :
    ∀ τ ∈ Icc τ₀ τ₂, m / 2 * q' τ ^ 2 = V (q τ) - E := by
  exact euclidean_energy_conservation m E V V' q q' q'' τ₀ τ₂ hVDeriv hqDeriv hq'Deriv hEOM hRest hTurn

/-- RT-13.4. The far end of a one-dimensional bounce is a turning point, `V(b) = E`. Re-exposes `bounce_far_turning_point`. -/
theorem instanton_bounce_far_turning_point (m E b : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₁ τ₂ : ℝ)
    (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₂, m * q'' τ = V' (q τ))
    (hRest : q' τ₀ = 0) (hTurn : V (q τ₀) = E) (hReach : q τ₁ = b)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    V b = E := by
  exact bounce_far_turning_point m E b V V' q q' q'' τ₀ τ₁ τ₂ hOrder₀₁ hOrder₁₂ hVDeriv hqDeriv hq'Deriv hEOM hRest hTurn hReach hOut hBack

/-- RT-13.5. The bounce runs only through the classically forbidden region: `E ≤ V(x)` between the turning points. Re-exposes `bounce_classically_forbidden`. -/
theorem instanton_bounce_classically_forbidden (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ) (τ₀ τ₁ : ℝ)
    (hm : 0 ≤ m)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqDeriv : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Icc τ₀ τ₁, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E) (hReach : q τ₁ = b)
    (hOrder : τ₀ ≤ τ₁) :
    ∀ x ∈ uIcc a b, E ≤ V x := by
  exact bounce_classically_forbidden m E a b V V' q q' q'' τ₀ τ₁ hm hVDeriv hqDeriv hq'Deriv hEOM hStart hRest hTurn hReach hOrder

/-- RT-13.7. Second-order expansion `(f(x₀+h) − f(x₀))/h² → f''(x₀)/2` at a critical point. Re-exposes `tendsto_sub_div_sq_of_critical`. -/
theorem instanton_tendsto_sub_div_sq_of_critical (f f' : ℝ → ℝ) (x₀ f₂ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCrit : f' x₀ = 0) :
    Tendsto (fun h => (f (x₀ + h) - f x₀) / h ^ 2) (𝓝[≠] 0) (𝓝 (f₂ / 2)) := by
  exact tendsto_sub_div_sq_of_critical f f' x₀ f₂ hfDeriv hf'Deriv hCrit

/-- RT-13.8. One-dimensional Laplace method for a nondegenerate separated minimum. Re-exposes `laplace_asymptotic`. -/
theorem instanton_laplace_asymptotic_one_dim (f f' g : ℝ → ℝ) (x₀ f₂ G : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hgCont : Continuous g) (hgBound : ∀ x, |g x| ≤ G) :
    Tendsto (fun ħ => (∫ x, g x * Real.exp (-(f x - f x₀) / ħ)) /
      Real.sqrt (2 * π * ħ / f₂)) (𝓝[>] 0) (𝓝 (g x₀)) := by
  exact laplace_asymptotic f f' g x₀ f₂ G hfDeriv hf'Deriv hCurv hSep hInt hgCont hgBound

/-- RT-13.10. The rotated-contour (half) Gaussian about a barrier saddle (Gaussian prescription, free `Sb`, `κ`) equals `−i·½√(2πħ/|κ|)e^{−Sb/ħ}`. Re-exposes `rotatedBarrierContribution_eq`. -/
theorem instanton_rotatedBarrierContribution_eq (Sb κ ħ : ℝ) (hħ : 0 < ħ) :
    rotatedBarrierContribution Sb κ ħ =
      -Complex.I * ((1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  exact rotatedBarrierContribution_eq Sb κ ħ hħ

/-- RT-13.12. Bounce action identity with path hypotheses only on the open interval. Re-exposes `bounce_action_eq_twice_wkb_of_interior`. -/
theorem instanton_bounce_action_eq_twice_wkb_of_interior (m E a b : ℝ) (V V' q q' q'' : ℝ → ℝ)
    (τ₀ τ₁ τ₂ : ℝ) (hm : 0 < m) (hOrder₀₁ : τ₀ ≤ τ₁) (hOrder₁₂ : τ₁ ≤ τ₂)
    (hVDeriv : ∀ x, HasDerivAt V (V' x) x)
    (hqCont : ContinuousOn q (Icc τ₀ τ₂)) (hq'Cont : ContinuousOn q' (Icc τ₀ τ₂))
    (hqDeriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt q (q' τ) τ)
    (hq'Deriv : ∀ τ ∈ Ioo τ₀ τ₂, HasDerivAt q' (q'' τ) τ)
    (hEOM : ∀ τ ∈ Ioo τ₀ τ₂, m * q'' τ = V' (q τ))
    (hStart : q τ₀ = a) (hRest : q' τ₀ = 0) (hTurn : V a = E)
    (hReach : q τ₁ = b) (hReturn : q τ₂ = a)
    (hOut : ∀ τ ∈ Icc τ₀ τ₁, 0 ≤ q' τ) (hBack : ∀ τ ∈ Icc τ₁ τ₂, q' τ ≤ 0) :
    euclideanActionFrom m E V q τ₀ τ₂ = 2 * wkbBarrierIntegral m E V a b := by
  exact bounce_action_eq_twice_wkb_of_interior m E a b V V' q q' q'' τ₀ τ₁ τ₂ hm hOrder₀₁ hOrder₁₂ hVDeriv hqCont hq'Cont hqDeriv hq'Deriv hEOM hStart hRest hTurn hReach hReturn hOut hBack

/-- RT-13.13. Existence of the one-dimensional bounce for a `C¹` barrier with simple turning points. Re-exposes `exists_bounce`. -/
theorem instanton_exists_bounce (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hV'Cont : Continuous (deriv V)) (hA : V a = E)
    (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a)
    (hSlopeB : deriv V b < 0) :
    ∃ T > 0, ∃ q q' : ℝ → ℝ, IsBounce m V a b T q q' := by
  exact exists_bounce m E a b V hm hab hVDiff hV'Cont hA hB hInside hSlopeA hSlopeB

/-- RT-13.14. Every bounce has Euclidean action `2∫_a^b √(2m(V − E)) dx`. Re-exposes `bounce_action_of_isBounce`. -/
theorem instanton_bounce_action_of_isBounce (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hT : 0 < T)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hBounce : IsBounce m V a b T q q') :
    euclideanActionFrom m E V q 0 (2 * T) = 2 * wkbBarrierIntegral m E V a b := by
  exact bounce_action_of_isBounce m E a b T V q q' hm hT hVDiff hA hBounce

/-- RT-13.16. Second-order Taylor bound in `ℝᴺ` at a critical point. Re-exposes `taylor_second_order_pi`. -/
theorem instanton_taylor_second_order_pi {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)) (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ))
    (x₀ : ι → ℝ) (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hCrit : f' x₀ = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |f (x₀ + h) - f x₀ - f'' h h / 2| ≤ ε * ‖h‖ ^ 2 := by
  exact taylor_second_order_pi f f' f'' x₀ hfDeriv hf'Deriv hCrit

/-- RT-13.18. Eigenbasis rotated saddle integral with one negative eigenvalue (Gaussian prescription, free `Sb`, `H`) equals `−i·½√((2πħ)ᴺ/|det H|)e^{−Sb/ħ}`. Re-exposes `rotatedSaddleIntegral_eq`. -/
theorem instanton_rotatedSaddleIntegral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) (hħ : 0 < ħ) (hDet : H.det ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1) :
    rotatedSaddleIntegral H hH Sb ħ = -Complex.I *
      ((1 / 2 * Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) *
        Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  exact rotatedSaddleIntegral_eq H hH Sb ħ hħ hDet hOneNeg

/-- RT-13.20. The ring-polymer action of `N+1` samples of a closed `C¹` path tends to its Euclidean action. Re-exposes `ringPolymerAction_tendsto`. -/
theorem instanton_ringPolymerAction_tendsto (m E L : ℝ) (V q q' : ℝ → ℝ) (hL : 0 < L)
    (hVCont : Continuous V) (hqCont : ContinuousOn q (Icc 0 L))
    (hq'Cont : ContinuousOn q' (Icc 0 L)) (hqDeriv : ∀ τ ∈ Ioo 0 L, HasDerivAt q (q' τ) τ)
    (hPer : q L = q 0) :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) m (L / (N + 1)) (fun x => V x - E)
      (sampledPath N L q)) atTop (𝓝 (euclideanActionFrom m E V q 0 L)) := by
  exact ringPolymerAction_tendsto m E L V q q' hL hVCont hqCont hq'Cont hqDeriv hPer

/-- RT-13.22. The ring-polymer action is invariant under a cyclic bead shift. Re-exposes `ringPolymerAction_shift`. -/
theorem instanton_ringPolymerAction_shift (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ) (q : Fin N → ℝ)
    (j : Fin N) :
    ringPolymerAction N m Δτ V (fun k => q (k + j)) = ringPolymerAction N m Δτ V q := by
  exact ringPolymerAction_shift N m Δτ V q j

/-- RT-13.23. The Euclidean action over a period is invariant under time translation. Re-exposes `euclideanAction_time_shift`. -/
theorem instanton_euclideanAction_time_shift (m E L c : ℝ) (V p : ℝ → ℝ) (hPer : Function.Periodic p L) :
    euclideanActionFrom m E V (fun τ => p (τ + c)) 0 L = euclideanActionFrom m E V p 0 L := by
  exact euclideanAction_time_shift m E L c V p hPer

/-- RT-13.25 (second part). The bounce velocity is not identically zero, so the zero mode is nonzero. Re-exposes `bounce_velocity_ne_zero`. -/
theorem instanton_bounce_velocity_ne_zero (m a b T : ℝ) (V q q' : ℝ → ℝ) (hab : a < b) (hT : 0 < T)
    (hBounce : IsBounce m V a b T q q') : ∃ τ ∈ Ioo 0 T, q' τ ≠ 0 := by
  exact bounce_velocity_ne_zero m a b T V q q' hab hT hBounce

/-- RT-13.26. Along a bounce, `τ(q(t)) = t` outward and `2T − t` inward. Re-exposes `bounce_time_function`. -/
theorem instanton_bounce_time_function (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0)
    (hBounce : IsBounce m V a b T q q') :
    (∀ t ∈ Icc 0 T, bounceTimeFunction m E V a (q t) = t) ∧
      (∀ t ∈ Icc T (2 * T), bounceTimeFunction m E V a (q t) = 2 * T - t) := by
  exact bounce_time_function m E a b T V q q' hm hab hT hVDiff hA hB hInside hSlopeA hSlopeB hBounce

/-- RT-13.28. Three-term recursion of tridiagonal determinants. Re-exposes `tridiag_det_succ_succ`. -/
theorem instanton_tridiag_det_succ_succ (n : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (tridiag (n + 2) d b).det =
      d (n + 1) * (tridiag (n + 1) d b).det - b ^ 2 * (tridiag n d b).det := by
  exact tridiag_det_succ_succ n d b

/-- RT-13.29 (second part). Free fluctuation determinant `(N+1)(m/Δ²)^N`. Re-exposes `free_jacobi_det`. -/
theorem instanton_free_jacobi_det (m Δ : ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    (jacobiMatrix N m Δ (fun _ => 0)).det = (N + 1) * (m / Δ ^ 2) ^ N := by
  exact free_jacobi_det m Δ hm hΔ N

/-- RT-13.30. Convergence of the Störmer scheme for `m ÿ = W y` to `y(L)`. Re-exposes `gyScheme_tendsto`. -/
theorem instanton_gyScheme_tendsto (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    Tendsto (fun N : ℕ => gyScheme (L / (N + 1)) m W (N + 1)) atTop (𝓝 (y L)) := by
  exact gyScheme_tendsto m L W y y' hm hL hW hy hy' hy0 hy'0

/-- RT-13.32 (first part). Zero-mode norm `m∫q̇² = S₀` of the bounce. Re-exposes `bounce_velocity_sq_integral`. -/
theorem instanton_bounce_velocity_sq_integral (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    m * ∫ τ in (0 : ℝ)..2 * T, deriv q τ ^ 2 = 2 * wkbBarrierIntegral m E V a b := by
  exact bounce_velocity_sq_integral m E a b T V q q' hm hT hVDiff hA hBounce

/-- RT-13.32 (second part). The zero-mode norm is constant along the translation orbit. Re-exposes `bounce_translate_velocity_sq`. -/
theorem instanton_bounce_translate_velocity_sq (m E a b T c : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    m * ∫ τ in (0 : ℝ)..2 * T,
      deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + c)) τ ^ 2 =
      2 * wkbBarrierIntegral m E V a b := by
  exact bounce_translate_velocity_sq m E a b T c V q q' hm hT hVDiff hA hBounce

/-- RT-13.35. `det A = λ₀ · det′ A` for a real symmetric matrix. Re-exposes `det_eq_eigenvalue_mul_primedDet`. -/
theorem instanton_det_eq_eigenvalue_mul_primedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i₀ : ι) :
    A.det = hA.eigenvalues i₀ * primedDet hA i₀ := by
  exact det_eq_eigenvalue_mul_primedDet A hA i₀

/-- RT-13.37 (first part). Residual bound: some eigenvalue lies within `‖Au − ρu‖/‖u‖` of `ρ`. Re-exposes `exists_eigenvalue_near`. -/
theorem instanton_exists_eigenvalue_near {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) (ρ : ℝ) :
    ∃ i, (hA.eigenvalues i - ρ) ^ 2 * (u ⬝ᵥ u) ≤
      (A *ᵥ u - ρ • u) ⬝ᵥ (A *ᵥ u - ρ • u) := by
  exact exists_eigenvalue_near A hA u ρ

/-- RT-13.37 (second part). Residual bound at the Rayleigh quotient. Re-exposes `exists_eigenvalue_near_rayleigh`. -/
theorem instanton_exists_eigenvalue_near_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (u : ι → ℝ) :
    ∃ i, (hA.eigenvalues i - (u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) ^ 2 * (u ⬝ᵥ u) ≤
      (A *ᵥ u - ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) • u) ⬝ᵥ
        (A *ᵥ u - ((u ⬝ᵥ (A *ᵥ u)) / (u ⬝ᵥ u)) • u) := by
  exact exists_eigenvalue_near_rayleigh A hA u

/-- RT-13.39. Corner expansion of the cyclic tridiagonal determinant. Re-exposes `cyclicTridiag_det`. -/
theorem instanton_cyclicTridiag_det (k : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (cyclicTridiag (k + 3) d b).det = (tridiag (k + 3) d b).det
      - b ^ 2 * (tridiag (k + 1) (fun i => d (i + 1)) b).det - 2 * (-b) ^ (k + 3) := by
  exact cyclicTridiag_det k d b

/-- RT-13.42. Convergence of the Störmer scheme with general data: value and difference quotient. Re-exposes `stormer_tendsto`. -/
theorem instanton_stormer_tendsto (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) :
    Tendsto (fun N : ℕ => stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1))
        atTop (𝓝 (y L)) ∧
      Tendsto (fun N : ℕ =>
        (stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
          stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)))
        atTop (𝓝 (y' L)) := by
  exact stormer_tendsto m L W y y' hm hL hW hy hy'

open Asymptotics in
/-- RT-13.46 (first part). The Wronskian of the fundamental Jacobi solutions equals 1. Re-exposes `wronskian_eq_one`. -/
theorem instanton_wronskian_eq_one (m : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) (t : ℝ) :
    u t * v' t - u' t * v t = 1 := by
  exact wronskian_eq_one m W u u' v v' hm hu hu' hu0 hu'0 hv hv' hv0 hv'0 t

open Asymptotics in
/-- RT-13.46 (second part). Variation of constants for the Jacobi equation. Re-exposes `variation_of_constants`. -/
theorem instanton_variation_of_constants (m : ℝ) (W u u' v v' s : ℝ → ℝ) (hm : 0 < m)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) (hs : Continuous s) :
    (∀ t, HasDerivAt (variationSol m u v s) (variationSol' m u u' v v' s t) t) ∧
      (∀ t, HasDerivAt (variationSol' m u u' v v' s)
        (W t * variationSol m u v s t / m + s t / m) t) ∧
      variationSol m u v s 0 = 0 ∧ variationSol' m u u' v v' s 0 = 0 := by
  exact variation_of_constants m W u u' v v' s hm hu hu' hu0 hu'0 hv hv' hv0 hv'0 hs

open Asymptotics in
/-- RT-13.48. Exchange of limits from a uniform `O(ε²)` remainder. Re-exposes `tendsto_deriv_of_uniform_sq`. -/
theorem instanton_tendsto_deriv_of_uniform_sq (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (D : ℕ → ℝ) (G' C : ℝ)
    (hC : 0 ≤ C) (hUnif : ∀ n ε, |ε| ≤ 1 → |F n ε - F n 0 - ε * D n| ≤ C * ε ^ 2)
    (hLim : ∀ ε, Tendsto (fun n => F n ε) atTop (𝓝 (G ε))) (hG : HasDerivAt G G' 0) :
    Tendsto D atTop (𝓝 G') := by
  exact tendsto_deriv_of_uniform_sq F G D G' C hC hUnif hLim hG

open Asymptotics in
/-- RT-13.49. Uniform second-order bound in `ε` for the discrete periodic trace. Re-exposes `discrete_trace_sq_bound`. -/
theorem instanton_discrete_trace_sq_bound (m L : ℝ) (W : ℝ → ℝ) (Cw : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hCw : 0 ≤ Cw) (hW : ∀ t ∈ Icc 0 L, |W t| ≤ Cw) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ∀ ε : ℝ, |ε| ≤ 1 →
      |discreteTrace m L W k ε - discreteTrace m L W k 0 - ε * discreteTraceDeriv m L W k| ≤
        C * ε ^ 2 := by
  exact discrete_trace_sq_bound m L W Cw hm hL hCw hW

open Complex in
/-- RT-13.54 (first part). Unique holomorphic continuation of the half-line Gaussian. Re-exposes `halfGaussian_unique_continuation`. -/
theorem instanton_halfGaussian_unique_continuation (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G continuationDomain)
    (hEq : ∀ b : ℂ, 0 < b.re → G b = ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2)) :
    EqOn G halfGaussian continuationDomain := by
  exact halfGaussian_unique_continuation G hG hEq

open Complex in
/-- RT-13.54 (second part). Boundary value of the continued half-line Gaussian at `κ < 0` from `Im b > 0`. Re-exposes `halfGaussian_tendsto_upper`. -/
theorem instanton_halfGaussian_tendsto_upper (κ : ℝ) (hκ : κ < 0) :
    Tendsto halfGaussian (𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ))
      (𝓝 (-I * (Real.sqrt (π / -κ) : ℂ) / 2)) := by
  exact halfGaussian_tendsto_upper κ hκ

/-- RT-13.57 (Dirichlet part). First-order `O(Δτ)` rate for the Dirichlet Gel'fand–Yaglom limit under a Lipschitz `W`. Re-exposes `gelfand_yaglom_rate`. -/
theorem instanton_gelfand_yaglom_rate (m L ℓ : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(jacobiMatrix N m (L / (N + 1)) W).det / (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det -
        y L / L| ≤ C / (N + 1) := by
  exact gelfand_yaglom_rate m L ℓ W y y' hm hL hW hy hy' hy0 hy'0 hLip

/-- RT-13.58. Near-zero-mode bound `|c·det′_λ A − D| ≤ C|λ|` from a uniform second-order remainder. Re-exposes `primedDet_near_zero_bound`. -/
theorem instanton_primedDet_near_zero_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (c D C : ℝ) (i₀ : Fin n)
    (hUnif : ∀ ε : ℝ, |ε| ≤ 1 →
      |c * (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det - c * A.det - ε * D| ≤ C * ε ^ 2)
    (hSmall : |hA.eigenvalues i₀| ≤ 1) :
    |c * primedDet hA i₀ - D| ≤ C * |hA.eigenvalues i₀| := by
  exact primedDet_near_zero_bound A hA c D C i₀ hUnif hSmall

/-- RT-13.59. Uniform-in-`n` near-zero bound for the normalised periodic primed determinant. Re-exposes `discrete_primedDet_near_zero`. -/
theorem instanton_discrete_primedDet_near_zero (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hA : A.IsHermitian),
      (∀ ε : ℝ, (A + ε • (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ)).det =
        (periodicJacobiMatrix (k + 3) m (L / (k + 3)) (fun t => W t + ε)).det) →
      ∀ i : Fin (k + 3), |hA.eigenvalues i| ≤ 1 →
        |((L / (k + 3)) ^ 2 / m) ^ (k + 3) * primedDet hA i - discreteTraceDeriv m L W k| ≤
          C * |hA.eigenvalues i| := by
  exact discrete_primedDet_near_zero m L W hm hL hW

/-- RT-13.66. Laplace's method with a complex phase `R + iP` (`P' = P'' = 0` at the separated nondegenerate minimum of `R`). Re-exposes `laplace_asymptotic_complex_phase`. -/
theorem instanton_laplace_asymptotic_complex_phase (R R' P P' : ℝ → ℝ) (x₀ r₂ : ℝ)
    (hRDeriv : ∀ x, HasDerivAt R (R' x) x) (hR'Deriv : HasDerivAt R' r₂ x₀)
    (hCurv : 0 < r₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀))))
    (hPDeriv : ∀ x, HasDerivAt P (P' x) x) (hP'Deriv : HasDerivAt P' 0 x₀)
    (hPCrit : P' x₀ = 0) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt (2 * π * ħ / r₂) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  exact laplace_asymptotic_complex_phase R R' P P' x₀ r₂ hRDeriv hR'Deriv hCurv hSep hInt hPDeriv hP'Deriv hPCrit

/-- RT-13.67. For the quadratic model the contour barrier contribution equals the Gaussian prescription. Re-exposes `contourBarrierContribution_quadratic`. -/
theorem instanton_contourBarrierContribution_quadratic (Sb κ xb ħ : ℝ) :
    contourBarrierContribution (fun z => (Sb : ℂ) + (κ : ℂ) * (z - xb) ^ 2 / 2) xb ħ =
      rotatedBarrierContribution Sb κ ħ := by
  exact contourBarrierContribution_quadratic Sb κ xb ħ

/-- RT-13.68. For the quadratic model the contour Im F rate equals the prescribed-Gaussian rate of RT-13.11. Re-exposes `contourImFreeEnergyRate_quadratic`. -/
theorem instanton_contourImFreeEnergyRate_quadratic (f : ℝ → ℝ) (Sb κ xb ħ : ℝ) :
    contourImFreeEnergyRate f (fun z => (Sb : ℂ) + (κ : ℂ) * (z - xb) ^ 2 / 2) xb ħ =
      imFreeEnergyRate f Sb κ ħ := by
  exact contourImFreeEnergyRate_quadratic f Sb κ xb ħ

end Coelestis.RateTheory
