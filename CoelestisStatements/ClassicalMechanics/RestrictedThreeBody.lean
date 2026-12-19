import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# CM-27 · Circular restricted three-body problem: Jacobi integral and Routh's criterion (statement)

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

/-! ### Main results -/

/-- `Ω_x` and `Ω_y` are the partial derivatives of `Ω` away from the primaries. -/
theorem crtbp_gradient (μ x y : ℝ) (hOff₁ : (x, y) ≠ (-μ, 0)) (hOff₂ : (x, y) ≠ (1 - μ, 0)) :
    HasDerivAt (fun x' => crtbpPotential μ x' y) (crtbpPotentialX μ x y) x ∧
    HasDerivAt (fun y' => crtbpPotential μ x y') (crtbpPotentialY μ x y) y := by
  sorry

/-- The second partial derivatives of `Ω` away from the primaries (Hessian of `Ω`). -/
theorem crtbp_hessian (μ x y : ℝ) (hOff₁ : (x, y) ≠ (-μ, 0)) (hOff₂ : (x, y) ≠ (1 - μ, 0)) :
    HasDerivAt (fun x' => crtbpPotentialX μ x' y) (crtbpPotentialXX μ x y) x ∧
    HasDerivAt (fun y' => crtbpPotentialX μ x y') (crtbpPotentialXY μ x y) y ∧
    HasDerivAt (fun x' => crtbpPotentialY μ x' y) (crtbpPotentialXY μ x y) x ∧
    HasDerivAt (fun y' => crtbpPotentialY μ x y') (crtbpPotentialYY μ x y) y := by
  sorry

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
  sorry

/-- The triangular points `L₄, L₅ = (1/2 − μ, ±√3/2)` (any `y` with `y² = 3/4`) are
equilibria: `Ω_x = Ω_y = 0` there. -/
theorem crtbp_triangular_equilibrium (μ y : ℝ) (hy : y ^ 2 = 3 / 4) :
    crtbpPotentialX μ (1 / 2 - μ) y = 0 ∧ crtbpPotentialY μ (1 / 2 - μ) y = 0 := by
  sorry

/-- Hessian of `Ω` at `L₄, L₅`: `Ω_xx = 3/4`, `Ω_xy = (3/2)(1 − 2μ) y`, `Ω_yy = 9/4`. -/
theorem crtbp_triangular_hessian (μ y : ℝ) (hy : y ^ 2 = 3 / 4) :
    crtbpPotentialXX μ (1 / 2 - μ) y = 3 / 4 ∧
    crtbpPotentialXY μ (1 / 2 - μ) y = 3 / 2 * (1 - 2 * μ) * y ∧
    crtbpPotentialYY μ (1 / 2 - μ) y = 9 / 4 := by
  sorry

/-- Characteristic polynomial of the linearized system:
`λ⁴ + (4 − a − c) λ² + (a c − b²)`. -/
theorem crtbpLinMatrix_charpoly (a b c : ℝ) :
    (crtbpLinMatrix a b c).charpoly = X ^ 4 + C (4 - a - c) * X ^ 2 + C (a * c - b ^ 2) := by
  sorry

/-- At `L₄, L₅` the characteristic polynomial is `λ⁴ + λ² + (27/4) μ (1 − μ)`. -/
theorem crtbp_triangular_charpoly (μ y : ℝ) (hy : y ^ 2 = 3 / 4) :
    (crtbpLinearization μ (1 / 2 - μ) y).charpoly = X ^ 4 + X ^ 2 + C (27 / 4 * μ * (1 - μ)) := by
  sorry

/-- **Routh criterion.** For `0 < μ < 1`, the linearization at `L₄` or `L₅` is spectrally
stable (all eigenvalues purely imaginary and simple) iff `27 μ (1 − μ) < 1`. -/
theorem crtbp_triangular_stable_iff (μ y : ℝ) (hy : y ^ 2 = 3 / 4) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    crtbpSpectrallyStable (crtbpLinearization μ (1 / 2 - μ) y) ↔ 27 * μ * (1 - μ) < 1 := by
  sorry

/-- For `μ ≤ 1/2`, Routh's condition `27 μ (1 − μ) < 1` is `μ < (1 − √(23/27))/2 ≈ 0.0385`. -/
theorem crtbp_routh_threshold (μ : ℝ) (hμ : μ ≤ 1 / 2) :
    27 * μ * (1 - μ) < 1 ↔ μ < (1 - Real.sqrt (23 / 27)) / 2 := by
  sorry

/-- At any equilibrium on the `x`-axis other than the primaries (the collinear points
`L₁, L₂, L₃`), `Ω_xx > 0 > Ω_yy` and `Ω_xy = 0`. -/
theorem crtbp_collinear_hessian_sign (μ x : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hOff₁ : x ≠ -μ) (hOff₂ : x ≠ 1 - μ) (hEquil : crtbpPotentialX μ x 0 = 0) :
    0 < crtbpPotentialXX μ x 0 ∧ crtbpPotentialYY μ x 0 < 0 ∧ crtbpPotentialXY μ x 0 = 0 := by
  sorry

/-- If `a c − b² < 0`, the linearized system has a positive real eigenvalue. -/
theorem crtbpLinMatrix_exists_pos_root (a b c : ℝ) (hdet : a * c - b ^ 2 < 0) :
    ∃ ν : ℝ, 0 < ν ∧ (crtbpLinMatrix a b c).charpoly.IsRoot ν := by
  sorry

/-- **Collinear points are linearly unstable.** At any equilibrium on the `x`-axis other than
the primaries, the linearization has a positive real eigenvalue. -/
theorem crtbp_collinear_unstable (μ x : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hOff₁ : x ≠ -μ) (hOff₂ : x ≠ 1 - μ) (hEquil : crtbpPotentialX μ x 0 = 0) :
    ∃ ν : ℝ, 0 < ν ∧ (crtbpLinearization μ x 0).charpoly.IsRoot ν := by
  sorry

end Coelestis.ClassicalMechanics
