import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# CM-27 · Circular restricted three-body problem: Jacobi integral and Routh's criterion (proof)

A massless body moves in the plane of two primaries of masses `1 − μ` and `μ` that revolve on
circular orbits about their centre of mass. In nondimensional units (unit separation, unit total
mass, unit angular velocity) and in the frame rotating with the primaries, the primaries sit at
`(−μ, 0)` and `(1 − μ, 0)` and the body obeys

  `ẍ − 2ẏ = Ω_x`,  `ÿ + 2ẋ = Ω_y`,  `Ω(x, y) = (x² + y²)/2 + (1 − μ)/r₁ + μ/r₂`,

with `r₁, r₂` the distances to the primaries. Results:

* `Ω_x, Ω_y` and the Hessian `Ω_xx, Ω_xy, Ω_yy` are the partial derivatives of `Ω` away from
  the primaries (`crtbp_gradient`, `crtbp_hessian`).
* **Jacobi integral.** `C = 2Ω − (ẋ² + ẏ²)` is constant along any solution on an open
  preconnected time set on which the body stays away from both primaries (`crtbp_jacobi_const`).
* **Linearization.** At an equilibrium the linearized first-order system for
  `(ξ, η, ξ̇, η̇)` has matrix `crtbpLinMatrix Ω_xx Ω_xy Ω_yy` with characteristic polynomial
  `λ⁴ + (4 − Ω_xx − Ω_yy) λ² + (Ω_xx Ω_yy − Ω_xy²)` (`crtbpLinMatrix_charpoly`).
* **Triangular points.** `L₄, L₅ = (1/2 − μ, ±√3/2)` are equilibria with `r₁ = r₂ = 1`,
  Hessian `3/4, (3/2)(1 − 2μ) y, 9/4`, and characteristic polynomial
  `λ⁴ + λ² + (27/4) μ (1 − μ)`. For `0 < μ < 1` all eigenvalues are purely imaginary and
  simple iff `27 μ (1 − μ) < 1` (Routh's criterion, `crtbp_triangular_stable_iff`); for
  `μ ≤ 1/2` this is `μ < (1 − √(23/27))/2 ≈ 0.0385` (`crtbp_routh_threshold`).
* **Collinear points.** At every equilibrium on the `x`-axis other than the primaries
  (`L₁, L₂, L₃`), `Ω_xx > 0 > Ω_yy`, so the characteristic polynomial has a positive real
  root and the equilibrium is linearly unstable (`crtbp_collinear_unstable`).

Assumptions: planar problem, primaries on exact circular orbits, test body massless,
`0 < μ < 1` for the stability statements. "Spectral stability" (`crtbpSpectrallyStable`) means
every complex root of the characteristic polynomial is purely imaginary and simple; for the
`4 × 4` real matrix here this gives bounded solutions of the linearized system, but that
consequence is not formalized.

Not covered: nonlinear (Lyapunov or KAM) stability of `L₄, L₅`, including the resonant mass
ratios; existence and location of the three collinear points (the collinear result is stated
for any axis equilibrium); the spatial (three-dimensional) and elliptic problems; existence of
solutions of the equations of motion; the full Fréchet derivative of the vector field (only
the partial derivatives are proved).

**Proof sketch.** Differentiate `1/r` and `w/r³` along a curve with `ṙ = (u u̇ + v v̇)/r`;
specializing the curve gives the gradient and the Hessian, and the curve `(x(t), y(t))` gives
`Ċ = 2(Ω_x ẋ + Ω_y ẏ) − 2(ẋ ẍ + ẏ ÿ) = 0` by the equations of motion. The `4 × 4`
characteristic polynomial is computed by cofactor expansion. For `λ⁴ + λ² + k` with `k > 0`:
if `4k < 1` then `λ² = −1/2 ± √(1/4 − k)` is negative real with two distinct values, so `λ` is
purely imaginary and simple; if all roots are imaginary, a root `i t` gives
`k = t² − t⁴ ≤ 1/4`, and equality forces `2t² = 1`, a double root. On the axis the equilibrium
condition gives `(x + μ) Ω_yy = μ(1 − 1/r₂³)` and `(x − 1 + μ) Ω_yy = −(1 − μ)(1 − 1/r₁³)`;
checking the three intervals gives `Ω_yy < 0`, hence `Ω_xx Ω_yy < 0` and a positive root.

Catalogue: CM-27.
-/

namespace Coelestis.ClassicalMechanics

open Polynomial

/-- Distance `r₁` from `(x, y)` to the primary of mass `1 − μ` at `(−μ, 0)`. -/
noncomputable def crtbpR₁ (μ x y : ℝ) : ℝ := Real.sqrt ((x + μ) ^ 2 + y ^ 2)
/-- Distance `r₂` from `(x, y)` to the primary of mass `μ` at `(1 − μ, 0)`. -/
noncomputable def crtbpR₂ (μ x y : ℝ) : ℝ := Real.sqrt ((x - 1 + μ) ^ 2 + y ^ 2)

/-- Effective potential `Ω = (x² + y²)/2 + (1 − μ)/r₁ + μ/r₂` in the rotating frame. -/
noncomputable def crtbpPotential (μ x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / 2 + (1 - μ) / crtbpR₁ μ x y + μ / crtbpR₂ μ x y

/-- `Ω_x = x − (1 − μ)(x + μ)/r₁³ − μ(x − 1 + μ)/r₂³` (shown to be `∂Ω/∂x` in `crtbp_gradient`). -/
noncomputable def crtbpPotentialX (μ x y : ℝ) : ℝ :=
  x - (1 - μ) * (x + μ) / crtbpR₁ μ x y ^ 3 - μ * (x - 1 + μ) / crtbpR₂ μ x y ^ 3

/-- `Ω_y = y − (1 − μ) y/r₁³ − μ y/r₂³` (shown to be `∂Ω/∂y` in `crtbp_gradient`). -/
noncomputable def crtbpPotentialY (μ x y : ℝ) : ℝ :=
  y - (1 - μ) * y / crtbpR₁ μ x y ^ 3 - μ * y / crtbpR₂ μ x y ^ 3

/-- `Ω_xx`, shown to be `∂Ω_x/∂x` in `crtbp_hessian`. -/
noncomputable def crtbpPotentialXX (μ x y : ℝ) : ℝ :=
  1 - (1 - μ) / crtbpR₁ μ x y ^ 3 - μ / crtbpR₂ μ x y ^ 3
    + 3 * (1 - μ) * (x + μ) ^ 2 / crtbpR₁ μ x y ^ 5 + 3 * μ * (x - 1 + μ) ^ 2 / crtbpR₂ μ x y ^ 5

/-- `Ω_xy`, shown to be both `∂Ω_x/∂y` and `∂Ω_y/∂x` in `crtbp_hessian`. -/
noncomputable def crtbpPotentialXY (μ x y : ℝ) : ℝ :=
  3 * (1 - μ) * (x + μ) * y / crtbpR₁ μ x y ^ 5 + 3 * μ * (x - 1 + μ) * y / crtbpR₂ μ x y ^ 5

/-- `Ω_yy`, shown to be `∂Ω_y/∂y` in `crtbp_hessian`. -/
noncomputable def crtbpPotentialYY (μ x y : ℝ) : ℝ :=
  1 - (1 - μ) / crtbpR₁ μ x y ^ 3 - μ / crtbpR₂ μ x y ^ 3
    + 3 * (1 - μ) * y ^ 2 / crtbpR₁ μ x y ^ 5 + 3 * μ * y ^ 2 / crtbpR₂ μ x y ^ 5

/-- Jacobi integral `C = 2Ω − (ẋ² + ẏ²)`. -/
noncomputable def crtbpJacobi (μ x y vx vy : ℝ) : ℝ :=
  2 * crtbpPotential μ x y - (vx ^ 2 + vy ^ 2)

/-- Matrix of the linearized first-order system for `(ξ, η, ξ̇, η̇)`:
`ξ̈ − 2η̇ = a ξ + b η`, `η̈ + 2ξ̇ = b ξ + c η`. -/
def crtbpLinMatrix (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; a, b, 0, 2; b, c, -2, 0]

/-- Linearization of the rotating-frame equations at `(x, y)`: `crtbpLinMatrix` with the
Hessian `Ω_xx, Ω_xy, Ω_yy` at that point. -/
noncomputable def crtbpLinearization (μ x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  crtbpLinMatrix (crtbpPotentialXX μ x y) (crtbpPotentialXY μ x y) (crtbpPotentialYY μ x y)

/-- Spectral stability in the sense of the Routh criterion: every complex root of the
characteristic polynomial (every eigenvalue) lies on the imaginary axis and is simple. -/
def crtbpSpectrallyStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
    z.re = 0 ∧ ¬ (derivative (A.charpoly.map (algebraMap ℝ ℂ))).IsRoot z

/-! ### Derivatives of the distance terms along a curve -/

private lemma hasDerivAt_dist {u v : ℝ → ℝ} {u' v' t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (hρ : u t ^ 2 + v t ^ 2 ≠ 0) :
    HasDerivAt (fun s => Real.sqrt (u s ^ 2 + v s ^ 2))
      ((u t * u' + v t * v') / Real.sqrt (u t ^ 2 + v t ^ 2)) t := by
  have h := ((hu.pow 2).add (hv.pow 2)).sqrt hρ
  simp only [Pi.add_apply, Pi.pow_apply] at h
  convert h using 1
  have hr : Real.sqrt (u t ^ 2 + v t ^ 2) ≠ 0 := by
    rw [Ne, Real.sqrt_eq_zero']; push Not
    exact lt_of_le_of_ne (by positivity) (Ne.symm hρ)
  field_simp
  push_cast
  ring

private lemma sqrt_ne_zero_of {u v : ℝ} (hρ : u ^ 2 + v ^ 2 ≠ 0) : Real.sqrt (u ^ 2 + v ^ 2) ≠ 0 := by
  rw [Ne, Real.sqrt_eq_zero']; push Not
  exact lt_of_le_of_ne (by positivity) (Ne.symm hρ)

private lemma hasDerivAt_const_div_dist (c : ℝ) {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hρ : u t ^ 2 + v t ^ 2 ≠ 0) :
    HasDerivAt (fun s => c / Real.sqrt (u s ^ 2 + v s ^ 2))
      (-(c * (u t * u' + v t * v')) / Real.sqrt (u t ^ 2 + v t ^ 2) ^ 3) t := by
  have hr := sqrt_ne_zero_of hρ
  have h := (hasDerivAt_const t c).div (hasDerivAt_dist hu hv hρ) hr
  convert h using 1
  field_simp
  ring

private lemma hasDerivAt_div_dist_cube {w u v : ℝ → ℝ} {w' u' v' t : ℝ} (hw : HasDerivAt w w' t)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hρ : u t ^ 2 + v t ^ 2 ≠ 0) :
    HasDerivAt (fun s => w s / Real.sqrt (u s ^ 2 + v s ^ 2) ^ 3)
      (w' / Real.sqrt (u t ^ 2 + v t ^ 2) ^ 3
        - 3 * w t * (u t * u' + v t * v') / Real.sqrt (u t ^ 2 + v t ^ 2) ^ 5) t := by
  have hr := sqrt_ne_zero_of hρ
  have h := hw.div ((hasDerivAt_dist hu hv hρ).pow 3) (pow_ne_zero 3 hr)
  simp only [Pi.pow_apply] at h
  convert h using 1
  field_simp
  push_cast
  ring

/-! ### Derivatives of the effective potential along a curve -/

private lemma ne_of_ne_primary {μ x y : ℝ} (h : (x, y) ≠ (-μ, 0)) : (x + μ) ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  apply h
  have hx : x + μ = 0 := by nlinarith [sq_nonneg (x + μ), sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg (x + μ), sq_nonneg y]
  simp only [Prod.mk.injEq]; constructor <;> linarith

private lemma ne_of_ne_primary₂ {μ x y : ℝ} (h : (x, y) ≠ (1 - μ, 0)) :
    (x - 1 + μ) ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  apply h
  have hx : x - 1 + μ = 0 := by nlinarith [sq_nonneg (x - 1 + μ), sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg (x - 1 + μ), sq_nonneg y]
  simp only [Prod.mk.injEq]; constructor <;> linarith

private lemma crtbpPotential_comp {μ : ℝ} {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hOff₁ : (x t, y t) ≠ (-μ, 0)) (hOff₂ : (x t, y t) ≠ (1 - μ, 0)) :
    HasDerivAt (fun s => crtbpPotential μ (x s) (y s))
      (crtbpPotentialX μ (x t) (y t) * x' + crtbpPotentialY μ (x t) (y t) * y') t := by
  have hu₁ : HasDerivAt (fun s => x s + μ) x' t := hx.add_const μ
  have hu₂ : HasDerivAt (fun s => x s - 1 + μ) x' t := (hx.sub_const 1).add_const μ
  have hK := (((hx.pow 2).add (hy.pow 2)).div_const 2)
  have h1 := hasDerivAt_const_div_dist (1 - μ) hu₁ hy (ne_of_ne_primary hOff₁)
  have h2 := hasDerivAt_const_div_dist μ hu₂ hy (ne_of_ne_primary₂ hOff₂)
  have h := (hK.add h1).add h2
  unfold crtbpPotential crtbpPotentialX crtbpPotentialY crtbpR₁ crtbpR₂
  convert h using 1
  have hr₁ := sqrt_ne_zero_of (ne_of_ne_primary hOff₁)
  have hr₂ := sqrt_ne_zero_of (ne_of_ne_primary₂ hOff₂)
  field_simp
  push_cast
  ring

private lemma crtbpPotentialX_comp {μ : ℝ} {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hOff₁ : (x t, y t) ≠ (-μ, 0)) (hOff₂ : (x t, y t) ≠ (1 - μ, 0)) :
    HasDerivAt (fun s => crtbpPotentialX μ (x s) (y s))
      (crtbpPotentialXX μ (x t) (y t) * x' + crtbpPotentialXY μ (x t) (y t) * y') t := by
  have hu₁ : HasDerivAt (fun s => x s + μ) x' t := hx.add_const μ
  have hu₂ : HasDerivAt (fun s => x s - 1 + μ) x' t := (hx.sub_const 1).add_const μ
  have h1 := hasDerivAt_div_dist_cube (hu₁.const_mul (1 - μ)) hu₁ hy (ne_of_ne_primary hOff₁)
  have h2 := hasDerivAt_div_dist_cube (hu₂.const_mul μ) hu₂ hy (ne_of_ne_primary₂ hOff₂)
  have h := (hx.sub h1).sub h2
  unfold crtbpPotentialX crtbpPotentialXX crtbpPotentialXY crtbpR₁ crtbpR₂
  convert h using 1
  have hr₁ := sqrt_ne_zero_of (ne_of_ne_primary hOff₁)
  have hr₂ := sqrt_ne_zero_of (ne_of_ne_primary₂ hOff₂)
  field_simp
  ring

private lemma crtbpPotentialY_comp {μ : ℝ} {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hOff₁ : (x t, y t) ≠ (-μ, 0)) (hOff₂ : (x t, y t) ≠ (1 - μ, 0)) :
    HasDerivAt (fun s => crtbpPotentialY μ (x s) (y s))
      (crtbpPotentialXY μ (x t) (y t) * x' + crtbpPotentialYY μ (x t) (y t) * y') t := by
  have hu₁ : HasDerivAt (fun s => x s + μ) x' t := hx.add_const μ
  have hu₂ : HasDerivAt (fun s => x s - 1 + μ) x' t := (hx.sub_const 1).add_const μ
  have h1 := hasDerivAt_div_dist_cube (hy.const_mul (1 - μ)) hu₁ hy (ne_of_ne_primary hOff₁)
  have h2 := hasDerivAt_div_dist_cube (hy.const_mul μ) hu₂ hy (ne_of_ne_primary₂ hOff₂)
  have h := (hy.sub h1).sub h2
  unfold crtbpPotentialY crtbpPotentialXY crtbpPotentialYY crtbpR₁ crtbpR₂
  convert h using 1
  have hr₁ := sqrt_ne_zero_of (ne_of_ne_primary hOff₁)
  have hr₂ := sqrt_ne_zero_of (ne_of_ne_primary₂ hOff₂)
  field_simp
  ring

/-! ### Main results -/

/-- `Ω_x` and `Ω_y` are the partial derivatives of `Ω` away from the primaries. -/
theorem crtbp_gradient (μ x y : ℝ) (hOff₁ : (x, y) ≠ (-μ, 0)) (hOff₂ : (x, y) ≠ (1 - μ, 0)) :
    HasDerivAt (fun x' => crtbpPotential μ x' y) (crtbpPotentialX μ x y) x ∧
    HasDerivAt (fun y' => crtbpPotential μ x y') (crtbpPotentialY μ x y) y := by
  constructor
  · have h := crtbpPotential_comp (μ := μ) (hasDerivAt_id x) (hasDerivAt_const x y) hOff₁ hOff₂
    simpa using h
  · have h := crtbpPotential_comp (μ := μ) (hasDerivAt_const y x) (hasDerivAt_id y) hOff₁ hOff₂
    simpa using h

/-- The second partial derivatives of `Ω` away from the primaries (Hessian of `Ω`). -/
theorem crtbp_hessian (μ x y : ℝ) (hOff₁ : (x, y) ≠ (-μ, 0)) (hOff₂ : (x, y) ≠ (1 - μ, 0)) :
    HasDerivAt (fun x' => crtbpPotentialX μ x' y) (crtbpPotentialXX μ x y) x ∧
    HasDerivAt (fun y' => crtbpPotentialX μ x y') (crtbpPotentialXY μ x y) y ∧
    HasDerivAt (fun x' => crtbpPotentialY μ x' y) (crtbpPotentialXY μ x y) x ∧
    HasDerivAt (fun y' => crtbpPotentialY μ x y') (crtbpPotentialYY μ x y) y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using crtbpPotentialX_comp (μ := μ) (hasDerivAt_id x) (hasDerivAt_const x y) hOff₁ hOff₂
  · simpa using crtbpPotentialX_comp (μ := μ) (hasDerivAt_const y x) (hasDerivAt_id y) hOff₁ hOff₂
  · simpa using crtbpPotentialY_comp (μ := μ) (hasDerivAt_id x) (hasDerivAt_const x y) hOff₁ hOff₂
  · simpa using crtbpPotentialY_comp (μ := μ) (hasDerivAt_const y x) (hasDerivAt_id y) hOff₁ hOff₂

/-- **Jacobi integral.** Along a solution of `ẍ − 2ẏ = Ω_x`, `ÿ + 2ẋ = Ω_y` on an open
preconnected time set `I` avoiding both primaries, `C = 2Ω − (ẋ² + ẏ²)` is constant. -/
theorem crtbp_jacobi_const (μ : ℝ) (I : Set ℝ) (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    (x y vx vy ax ay : ℝ → ℝ)
    (hx : ∀ t ∈ I, HasDerivAt x (vx t) t) (hy : ∀ t ∈ I, HasDerivAt y (vy t) t)
    (hvx : ∀ t ∈ I, HasDerivAt vx (ax t) t) (hvy : ∀ t ∈ I, HasDerivAt vy (ay t) t)
    (hOff₁ : ∀ t ∈ I, (x t, y t) ≠ (-μ, 0)) (hOff₂ : ∀ t ∈ I, (x t, y t) ≠ (1 - μ, 0))
    (hEOMx : ∀ t ∈ I, ax t - 2 * vy t = crtbpPotentialX μ (x t) (y t))
    (hEOMy : ∀ t ∈ I, ay t + 2 * vx t = crtbpPotentialY μ (x t) (y t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    crtbpJacobi μ (x s) (y s) (vx s) (vy s) = crtbpJacobi μ (x t) (y t) (vx t) (vy t) := by
  have hD : ∀ τ ∈ I, HasDerivAt (fun σ => crtbpJacobi μ (x σ) (y σ) (vx σ) (vy σ)) 0 τ := by
    intro τ hτ
    have hΩ := crtbpPotential_comp (hx τ hτ) (hy τ hτ) (hOff₁ τ hτ) (hOff₂ τ hτ)
    have h := (hΩ.const_mul 2).sub (((hvx τ hτ).pow 2).add ((hvy τ hτ).pow 2))
    unfold crtbpJacobi
    convert h using 1
    rw [← hEOMx τ hτ, ← hEOMy τ hτ]
    push_cast
    ring
  exact hIopen.is_const_of_deriv_eq_zero hIconn
    (fun τ hτ => (hD τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hD τ hτ).deriv) hs ht

/-- The triangular points `L₄, L₅ = (1/2 − μ, ±√3/2)` (any `y` with `y² = 3/4`) are
equilibria: `Ω_x = Ω_y = 0` there. -/
theorem crtbp_triangular_equilibrium (μ y : ℝ) (hy : y ^ 2 = 3 / 4) :
    crtbpPotentialX μ (1 / 2 - μ) y = 0 ∧ crtbpPotentialY μ (1 / 2 - μ) y = 0 := by
  have hr₁ : crtbpR₁ μ (1 / 2 - μ) y = 1 := by
    unfold crtbpR₁; rw [show (1 / 2 - μ + μ) ^ 2 + y ^ 2 = 1 by rw [hy]; ring]; simp
  have hr₂ : crtbpR₂ μ (1 / 2 - μ) y = 1 := by
    unfold crtbpR₂; rw [show (1 / 2 - μ - 1 + μ) ^ 2 + y ^ 2 = 1 by rw [hy]; ring]; simp
  unfold crtbpPotentialX crtbpPotentialY
  rw [hr₁, hr₂]
  constructor <;> ring

/-- Hessian of `Ω` at `L₄, L₅`: `Ω_xx = 3/4`, `Ω_xy = (3/2)(1 − 2μ) y`, `Ω_yy = 9/4`. -/
theorem crtbp_triangular_hessian (μ y : ℝ) (hy : y ^ 2 = 3 / 4) :
    crtbpPotentialXX μ (1 / 2 - μ) y = 3 / 4 ∧
    crtbpPotentialXY μ (1 / 2 - μ) y = 3 / 2 * (1 - 2 * μ) * y ∧
    crtbpPotentialYY μ (1 / 2 - μ) y = 9 / 4 := by
  have hr₁ : crtbpR₁ μ (1 / 2 - μ) y = 1 := by
    unfold crtbpR₁; rw [show (1 / 2 - μ + μ) ^ 2 + y ^ 2 = 1 by rw [hy]; ring]; simp
  have hr₂ : crtbpR₂ μ (1 / 2 - μ) y = 1 := by
    unfold crtbpR₂; rw [show (1 / 2 - μ - 1 + μ) ^ 2 + y ^ 2 = 1 by rw [hy]; ring]; simp
  unfold crtbpPotentialXX crtbpPotentialXY crtbpPotentialYY
  rw [hr₁, hr₂]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (3 : ℝ) * hy

/-- Characteristic polynomial of the linearized system:
`λ⁴ + (4 − a − c) λ² + (a c − b²)`. -/
theorem crtbpLinMatrix_charpoly (a b c : ℝ) :
    (crtbpLinMatrix a b c).charpoly = X ^ 4 + C (4 - a - c) * X ^ 2 + C (a * c - b ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, crtbpLinMatrix, Matrix.charmatrix_apply,
    Matrix.submatrix, Fin.succAbove]
  have h4 : (C 2 : ℝ[X]) ^ 2 = C 4 := by rw [← C_pow]; norm_num
  linear_combination X ^ 2 * h4

/-- At `L₄, L₅` the characteristic polynomial is `λ⁴ + λ² + (27/4) μ (1 − μ)`. -/
theorem crtbp_triangular_charpoly (μ y : ℝ) (hy : y ^ 2 = 3 / 4) :
    (crtbpLinearization μ (1 / 2 - μ) y).charpoly = X ^ 4 + X ^ 2 + C (27 / 4 * μ * (1 - μ)) := by
  obtain ⟨hxx, hxy, hyy⟩ := crtbp_triangular_hessian μ y hy
  rw [crtbpLinearization, hxx, hxy, hyy, crtbpLinMatrix_charpoly]
  have h1 : (4 - 3 / 4 - 9 / 4 : ℝ) = 1 := by norm_num
  have h2 : 3 / 4 * (9 / 4) - (3 / 2 * (1 - 2 * μ) * y) ^ 2 = 27 / 4 * μ * (1 - μ) := by
    linear_combination (-(9 / 4) * (1 - 2 * μ) ^ 2) * hy
  rw [h1, h2, C_1, one_mul]

/-- Roots of `λ⁴ + λ² + k` for `k > 0`: all purely imaginary and simple iff `4k < 1`. -/
private lemma quartic_stable_iff (k : ℝ) (hk : 0 < k) :
    (∀ z : ℂ, (X ^ 4 + X ^ 2 + C (k : ℂ) : ℂ[X]).IsRoot z →
      z.re = 0 ∧ ¬ (derivative (X ^ 4 + X ^ 2 + C (k : ℂ) : ℂ[X])).IsRoot z) ↔ 4 * k < 1 := by
  have hroot : ∀ z : ℂ, (X ^ 4 + X ^ 2 + C (k : ℂ) : ℂ[X]).IsRoot z ↔ z ^ 4 + z ^ 2 + k = 0 := by
    intro z; simp [IsRoot]
  have hder : ∀ z : ℂ, (derivative (X ^ 4 + X ^ 2 + C (k : ℂ) : ℂ[X])).IsRoot z ↔
      4 * z ^ 3 + 2 * z = 0 := by
    intro z; simp [IsRoot]; norm_num
  simp only [hroot, hder]
  constructor
  · intro hstab
    by_contra hge
    push Not at hge
    have hdeg4 : degree (X ^ 4 + X ^ 2 + C (k : ℂ) : ℂ[X]) = 4 := by
      compute_degree!
    have hdeg : 0 < degree (X ^ 4 + X ^ 2 + C (k : ℂ) : ℂ[X]) := by
      rw [hdeg4]; norm_num
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    rw [hroot] at hz
    obtain ⟨hre, hsimple⟩ := hstab z hz
    have hzI : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    set t := z.im
    have hreal : t ^ 4 - t ^ 2 + k = 0 := by
      have h' : ((t ^ 4 - t ^ 2 + k : ℝ) : ℂ) = 0 := by
        rw [hzI] at hz
        push_cast
        linear_combination hz - (t : ℂ) ^ 4 * Complex.I_pow_four - (t : ℂ) ^ 2 * Complex.I_sq
      exact_mod_cast h'
    have hk4 : 4 * k = 1 := by nlinarith [sq_nonneg (2 * t ^ 2 - 1)]
    have ht2 : 2 * t ^ 2 = 1 := by nlinarith [sq_nonneg (2 * t ^ 2 - 1)]
    apply hsimple
    rw [hzI]
    have ht2' : (2 * (t : ℂ) ^ 2) = 1 := by exact_mod_cast ht2
    linear_combination (4 * (t : ℂ) ^ 3 * Complex.I) * Complex.I_sq - (2 * (t : ℂ) * Complex.I) * ht2'
  · intro hlt z hz
    set d : ℝ := 1 / 4 - k
    have hd : 0 < d := by simp only [d]; linarith
    set s := Real.sqrt d
    have hs : 0 < s := Real.sqrt_pos.2 hd
    have hs2 : s ^ 2 = d := Real.sq_sqrt hd.le
    have hs2lt : s ^ 2 < 1 / 4 := by rw [hs2]; simp only [d]; linarith
    have hshalf : s < 1 / 2 := by nlinarith
    have hfac : (z ^ 2 + 1 / 2 - s) * (z ^ 2 + 1 / 2 + s) = 0 := by
      have hs2' : ((s : ℂ)) ^ 2 = 1 / 4 - k := by
        have := congrArg (fun r : ℝ => (r : ℂ)) hs2; push_cast at this; simpa [d] using this
      linear_combination hz - hs2'
    obtain ⟨w, hw, hzw⟩ : ∃ w : ℝ, w < 0 ∧ z ^ 2 = w ∧ (w + 1 / 2 = s ∨ w + 1 / 2 = -s) := by
      rcases mul_eq_zero.1 hfac with h | h
      · refine ⟨-1 / 2 + s, by linarith, ?_, Or.inl (by ring)⟩
        push_cast; linear_combination h
      · refine ⟨-1 / 2 - s, by linarith, ?_, Or.inr (by ring)⟩
        push_cast; linear_combination h
    obtain ⟨hzw, hws⟩ := hzw
    have hre2 : z.re ^ 2 - z.im ^ 2 = w := by
      have := congrArg Complex.re hzw; simpa [pow_two] using this
    have him2 : 2 * z.re * z.im = 0 := by
      have := congrArg Complex.im hzw; simp [pow_two] at this; linarith
    have hre : z.re = 0 := by
      by_contra hne
      have him : z.im = 0 := by
        rcases mul_eq_zero.1 him2 with h | h
        · exact absurd (by linarith : z.re = 0) hne
        · exact h
      rw [him] at hre2; nlinarith [sq_nonneg z.re]
    refine ⟨hre, ?_⟩
    have hz0 : z ≠ 0 := by
      rintro rfl; norm_num at hz; exact absurd (by exact_mod_cast hz : k = 0) hk.ne'
    have h2w : (2 * w + 1 : ℝ) ≠ 0 := by
      rcases hws with h | h <;> intro h' <;> nlinarith
    intro hd0
    have : 2 * z * (2 * (w : ℂ) + 1) = 0 := by
      linear_combination hd0 - 4 * z * hzw
    rcases mul_eq_zero.1 this with h | h
    · exact hz0 (by linear_combination h / 2)
    · exact h2w (by exact_mod_cast h)

/-- **Routh criterion.** For `0 < μ < 1`, the linearization at `L₄` or `L₅` is spectrally
stable (all eigenvalues purely imaginary and simple) iff `27 μ (1 − μ) < 1`. -/
theorem crtbp_triangular_stable_iff (μ y : ℝ) (hy : y ^ 2 = 3 / 4) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    crtbpSpectrallyStable (crtbpLinearization μ (1 / 2 - μ) y) ↔ 27 * μ * (1 - μ) < 1 := by
  have hk : 0 < 27 / 4 * μ * (1 - μ) := by
    have : 0 < 1 - μ := by linarith
    positivity
  have hmap : ((crtbpLinearization μ (1 / 2 - μ) y).charpoly.map (algebraMap ℝ ℂ)) =
      X ^ 4 + X ^ 2 + C (((27 / 4 * μ * (1 - μ) : ℝ)) : ℂ) := by
    rw [crtbp_triangular_charpoly μ y hy]
    simp [Polynomial.map_add, Polynomial.map_pow]
  unfold crtbpSpectrallyStable
  rw [hmap, quartic_stable_iff _ hk]
  constructor <;> intro h <;> linarith

/-- For `μ ≤ 1/2`, Routh's condition `27 μ (1 − μ) < 1` is `μ < (1 − √(23/27))/2 ≈ 0.0385`. -/
theorem crtbp_routh_threshold (μ : ℝ) (hμ : μ ≤ 1 / 2) :
    27 * μ * (1 - μ) < 1 ↔ μ < (1 - Real.sqrt (23 / 27)) / 2 := by
  have hs0 : 0 ≤ Real.sqrt (23 / 27) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (23 / 27) ^ 2 = 23 / 27 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    by_contra hge
    push Not at hge
    nlinarith
  · intro h
    nlinarith

/-- At any equilibrium on the `x`-axis other than the primaries (the collinear points
`L₁, L₂, L₃`), `Ω_xx > 0 > Ω_yy` and `Ω_xy = 0`. -/
theorem crtbp_collinear_hessian_sign (μ x : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hOff₁ : x ≠ -μ) (hOff₂ : x ≠ 1 - μ) (hEquil : crtbpPotentialX μ x 0 = 0) :
    0 < crtbpPotentialXX μ x 0 ∧ crtbpPotentialYY μ x 0 < 0 ∧ crtbpPotentialXY μ x 0 = 0 := by
  have hxy : crtbpPotentialXY μ x 0 = 0 := by unfold crtbpPotentialXY; simp
  set r₁ := crtbpR₁ μ x 0 with hr₁def
  set r₂ := crtbpR₂ μ x 0 with hr₂def
  have hr₁ : r₁ = |x + μ| := by
    rw [hr₁def, crtbpR₁]; simp [Real.sqrt_sq_eq_abs]
  have hr₂ : r₂ = |x - 1 + μ| := by
    rw [hr₂def, crtbpR₂]; simp [Real.sqrt_sq_eq_abs]
  have ha0 : x + μ ≠ 0 := fun h => hOff₁ (by linarith)
  have hb0 : x - 1 + μ ≠ 0 := fun h => hOff₂ (by linarith)
  have hr₁pos : 0 < r₁ := by rw [hr₁]; exact abs_pos.2 ha0
  have hr₂pos : 0 < r₂ := by rw [hr₂]; exact abs_pos.2 hb0
  have hr₁sq : (x + μ) ^ 2 = r₁ ^ 2 := by rw [hr₁, sq_abs]
  have hr₂sq : (x - 1 + μ) ^ 2 = r₂ ^ 2 := by rw [hr₂, sq_abs]
  set P := 1 / r₁ ^ 3 with hPdef
  set Q := 1 / r₂ ^ 3 with hQdef
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hPr : P * r₁ ^ 3 = 1 := by rw [hPdef]; field_simp
  have hQr : Q * r₂ ^ 3 = 1 := by rw [hQdef]; field_simp
  have hXX : crtbpPotentialXX μ x 0 = 1 + 2 * (1 - μ) * P + 2 * μ * Q := by
    unfold crtbpPotentialXX
    rw [← hr₁def, ← hr₂def, hr₁sq, hr₂sq, hPdef, hQdef]
    field_simp
    ring
  have hYY : crtbpPotentialYY μ x 0 = 1 - (1 - μ) * P - μ * Q := by
    unfold crtbpPotentialYY
    rw [← hr₁def, ← hr₂def, hPdef, hQdef]
    field_simp
    ring
  have hX : crtbpPotentialX μ x 0 = x - (1 - μ) * (x + μ) * P - μ * (x - 1 + μ) * Q := by
    unfold crtbpPotentialX
    rw [← hr₁def, ← hr₂def, hPdef, hQdef]
    field_simp
  rw [hX] at hEquil
  have hA : (x + μ) * crtbpPotentialYY μ x 0 = μ * (1 - Q) := by
    rw [hYY]; linear_combination hEquil
  have hB : (x - 1 + μ) * crtbpPotentialYY μ x 0 = -((1 - μ) * (1 - P)) := by
    rw [hYY]; linear_combination hEquil
  refine ⟨?_, ?_, hxy⟩
  · rw [hXX]
    have : 0 < 1 - μ := by linarith
    positivity
  · have h1μ : 0 < 1 - μ := by linarith
    rcases lt_or_gt_of_ne ha0 with ha | ha
    · -- `L₃` side: `x < -μ`, so `r₂ > 1` and `Q < 1`
      have hr₂gt : 1 < r₂ := by rw [hr₂, abs_of_neg (by linarith)]; linarith
      have hQ1 : Q < 1 := by
        by_contra h; push Not at h
        have : 1 < r₂ ^ 3 := one_lt_pow₀ hr₂gt (by norm_num)
        nlinarith
      nlinarith
    · rcases lt_or_gt_of_ne hb0 with hb | hb
      · -- `L₁`: between the primaries, `r₁ < 1` and `P > 1`
        have hr₁lt : r₁ < 1 := by rw [hr₁, abs_of_pos ha]; linarith
        have hP1 : 1 < P := by
          by_contra h; push Not at h
          have : r₁ ^ 3 < 1 := pow_lt_one₀ hr₁pos.le hr₁lt (by norm_num)
          nlinarith
        nlinarith
      · -- `L₂` side: `x > 1 - μ`, so `r₁ > 1` and `P < 1`
        have hr₁gt : 1 < r₁ := by rw [hr₁, abs_of_pos ha]; linarith
        have hP1 : P < 1 := by
          by_contra h; push Not at h
          have : 1 < r₁ ^ 3 := one_lt_pow₀ hr₁gt (by norm_num)
          nlinarith
        nlinarith

/-- If `a c − b² < 0`, the linearized system has a positive real eigenvalue. -/
theorem crtbpLinMatrix_exists_pos_root (a b c : ℝ) (hdet : a * c - b ^ 2 < 0) :
    ∃ ν : ℝ, 0 < ν ∧ (crtbpLinMatrix a b c).charpoly.IsRoot ν := by
  set β := 4 - a - c
  set γ := a * c - b ^ 2
  have hD : 0 < β ^ 2 - 4 * γ := by nlinarith [sq_nonneg β]
  set e := Real.sqrt (β ^ 2 - 4 * γ)
  have he2 : e ^ 2 = β ^ 2 - 4 * γ := Real.sq_sqrt hD.le
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hσ : 0 < (-β + e) / 2 := by nlinarith [sq_nonneg β, sq_abs β, abs_nonneg β, le_abs_self β]
  refine ⟨Real.sqrt ((-β + e) / 2), Real.sqrt_pos.2 hσ, ?_⟩
  rw [crtbpLinMatrix_charpoly, IsRoot]
  have hsq : Real.sqrt ((-β + e) / 2) ^ 2 = (-β + e) / 2 := Real.sq_sqrt hσ.le
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have h4 : Real.sqrt ((-β + e) / 2) ^ 4 = ((-β + e) / 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  rw [h4, hsq]
  linear_combination he2 / 4

/-- **Collinear points are linearly unstable.** At any equilibrium on the `x`-axis other than
the primaries, the linearization has a positive real eigenvalue. -/
theorem crtbp_collinear_unstable (μ x : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hOff₁ : x ≠ -μ) (hOff₂ : x ≠ 1 - μ) (hEquil : crtbpPotentialX μ x 0 = 0) :
    ∃ ν : ℝ, 0 < ν ∧ (crtbpLinearization μ x 0).charpoly.IsRoot ν := by
  obtain ⟨hxx, hyy, hxy⟩ := crtbp_collinear_hessian_sign μ x hμ0 hμ1 hOff₁ hOff₂ hEquil
  apply crtbpLinMatrix_exists_pos_root
  rw [hxy]
  nlinarith

end Coelestis.ClassicalMechanics
