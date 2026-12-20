import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Orbit equation of equatorial Schwarzschild geodesics (GR-03)

Theory: in the equatorial plane of the Schwarzschild metric, in units G = c = 1, a
geodesic with conserved angular momentum `L` and energy `E` has the first integral
`(dr/dτ)² = E² − (1 − 2M/r)(κ + L²/r²)`, with `κ = 1` for timelike and `κ = 0` for null
geodesics, and `r² dφ/dτ = L`. Writing `u = 1/r` as a function of the angle `φ`, the
orbit satisfies the relativistic Binet equation `u'' + u = κ M / L² + 3 M u²`.

Setting and assumptions (all explicit hypotheses):
* `r φ : ℝ → ℝ` are the radial and angular coordinates along the affine parameter `τ`,
  with derivatives `dr`, `dφ` everywhere and `r τ > 0`;
* the conservation laws are hypotheses: `r² dφ = L` with `L ≠ 0`, and the first
  integral above with real parameters `M`, `E`, `κ` (the statement holds for every real
  `κ`; the physical cases are `κ = 1` and `κ = 0`, and `M > 0` is not needed);
* reparametrisation: the orbit is described by a function `u` of the angle with
  `u (φ τ) = 1 / r τ`, and `u`, `du` are differentiable everywhere with derivatives `du`,
  `ddu` (so `du (φ τ) = (d/dτ)(1/r) / (dφ/dτ)` by the chain rule).
The conclusion is pointwise at a parameter value `τ` with `dr τ ≠ 0`.

Version: pointwise orbit equation away from radial turning points, derived by
differentiating the first integral (rewritten in `u`) along the trajectory and dividing by
`2 (du/dφ) (dφ/dτ)`.

Not covered: radial turning points `dr = 0` (in particular circular orbits, where the
first integral alone does not imply the orbit equation); derivation of the first integral
and of `r² φ' = L` from the Schwarzschild metric and the geodesic equation; non-equatorial
motion; solving the orbit equation (perihelion advance, light deflection).

Catalogue parent: GR-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Relativistic Binet equation `u'' + u = κ M / L² + 3 M u²` for `u = 1/r` as a function
of the angle, derived from the Schwarzschild first integral and angular momentum
conservation at a parameter value that is not a radial turning point. -/
theorem schwarzschild_orbit_equation (M L E κ : ℝ) (hL : L ≠ 0)
    (r φ dr dφ u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < r τ)
    (hr : ∀ τ, HasDerivAt r (dr τ) τ)
    (hφ : ∀ τ, HasDerivAt φ (dφ τ) τ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (φ τ) = (r τ)⁻¹)
    (hAngular : ∀ τ, r τ ^ 2 * dφ τ = L)
    (hEnergy : ∀ τ, dr τ ^ 2 = E ^ 2 - (1 - 2 * M / r τ) * (κ + L ^ 2 / r τ ^ 2))
    (τ : ℝ) (hTurn : dr τ ≠ 0) :
    ddu (φ τ) + u (φ τ) = κ * M / L ^ 2 + 3 * M * u (φ τ) ^ 2 :=
  by
  have hA : ∀ t, du (φ t) * dφ t = -(r t ^ 2)⁻¹ * dr t := by
    intro t
    have h1 := (hu (φ t)).comp t (hφ t)
    have h2 := (hasDerivAt_inv (hrPos t).ne').comp t (hr t)
    have h3 : u ∘ φ = (fun y : ℝ => y⁻¹) ∘ r := funext hOrbit
    rw [h3] at h1
    exact h1.unique h2
  have hB : ∀ t, du (φ t) * L = -dr t := by
    intro t
    have hinv : (r t ^ 2)⁻¹ * r t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (hrPos t).ne')
    linear_combination (-du (φ t)) * hAngular t + r t ^ 2 * hA t - dr t * hinv
  have hG : ∀ t, L ^ 2 * (du (φ t) * du (φ t)) +
      (1 - 2 * M * u (φ t)) * (κ + L ^ 2 * (u (φ t) * u (φ t))) = E ^ 2 := by
    intro t
    have h1 : L ^ 2 * (du (φ t) * du (φ t)) = dr t ^ 2 := by
      linear_combination (du (φ t) * L - dr t) * hB t
    rw [h1, hEnergy t, hOrbit t]
    ring
  have hw : HasDerivAt (fun t => u (φ t)) (du (φ τ) * dφ τ) τ := (hu (φ τ)).comp τ (hφ τ)
  have hv : HasDerivAt (fun t => du (φ t)) (ddu (φ τ) * dφ τ) τ := (hdu (φ τ)).comp τ (hφ τ)
  have hTot := ((hv.mul hv).const_mul (L ^ 2)).add
    (((hw.const_mul (2 * M)).const_sub 1).mul (((hw.mul hw).const_mul (L ^ 2)).const_add κ))
  have hFun : (fun t => L ^ 2 * (du (φ t) * du (φ t)) +
      (1 - 2 * M * u (φ t)) * (κ + L ^ 2 * (u (φ t) * u (φ t)))) = fun _ => E ^ 2 :=
    funext hG
  have h0 : HasDerivAt (fun t => L ^ 2 * (du (φ t) * du (φ t)) +
      (1 - 2 * M * u (φ t)) * (κ + L ^ 2 * (u (φ t) * u (φ t)))) 0 τ := by
    rw [hFun]
    exact hasDerivAt_const _ _
  have hEq := hTot.unique h0
  simp only [Pi.mul_apply] at hEq
  have hdu0 : du (φ τ) ≠ 0 := by
    intro hZero
    apply hTurn
    have hBt := hB τ
    rw [hZero, zero_mul] at hBt
    linarith
  have hdφ0 : dφ τ ≠ 0 := by
    intro hZero
    apply hL
    rw [← hAngular τ, hZero, mul_zero]
  have hX : L ^ 2 * (ddu (φ τ) + u (φ τ) - 3 * M * u (φ τ) ^ 2) - κ * M = 0 := by
    have hProd : (2 * du (φ τ) * dφ τ) *
        (L ^ 2 * (ddu (φ τ) + u (φ τ) - 3 * M * u (φ τ) ^ 2) - κ * M) = 0 := by
      linear_combination hEq
    rcases mul_eq_zero.mp hProd with hFirst | hSecond
    · exact absurd hFirst (mul_ne_zero (mul_ne_zero two_ne_zero hdu0) hdφ0)
    · exact hSecond
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hκ : κ * M / L ^ 2 = ddu (φ τ) + u (φ τ) - 3 * M * u (φ τ) ^ 2 := by
    rw [div_eq_iff hL2]
    linear_combination -hX
  rw [hκ]
  ring

/-- Null case `κ = 0`: the Schwarzschild photon orbit equation `u'' + u = 3 M u²`. -/
theorem schwarzschild_null_orbit_equation (M L E : ℝ) (hL : L ≠ 0)
    (r φ dr dφ u du ddu : ℝ → ℝ)
    (hrPos : ∀ τ, 0 < r τ)
    (hr : ∀ τ, HasDerivAt r (dr τ) τ)
    (hφ : ∀ τ, HasDerivAt φ (dφ τ) τ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (ddu x) x)
    (hOrbit : ∀ τ, u (φ τ) = (r τ)⁻¹)
    (hAngular : ∀ τ, r τ ^ 2 * dφ τ = L)
    (hEnergy : ∀ τ, dr τ ^ 2 = E ^ 2 - (1 - 2 * M / r τ) * (L ^ 2 / r τ ^ 2))
    (τ : ℝ) (hTurn : dr τ ≠ 0) :
    ddu (φ τ) + u (φ τ) = 3 * M * u (φ τ) ^ 2 :=
  by
  have h := schwarzschild_orbit_equation M L E 0 hL r φ dr dφ u du ddu hrPos hr hφ hu hdu hOrbit
    hAngular (fun t => by rw [zero_add]; exact hEnergy t) τ hTurn
  rw [h]
  ring

end Coelestis.GeneralRelativity
