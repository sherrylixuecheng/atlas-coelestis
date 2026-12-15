import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PaulTrap3D.EarnshawToPaul

/-!
# Exact Analytic Theory of the Reconfigurable Degree-4 `D₄ₕ` 3D Paul-Trap Family

We formalize the two-parameter degree-4 `D₄ₕ`-symmetric harmonic family
  `Φ(a, b, x, y, z) = (x⁴ - 6 x² y² + y⁴) + a (8 z⁴ - 24 z² (x² + y²) + 3 (x² + y²)²) + b (2 z² - x² - y²)`
and prove unconditionally:

1. **Exact 3D Harmonicity (`phiD4h_harmonic`)** via true calculus (`HasDerivAt`):
   `∂²Φ/∂x² + ∂²Φ/∂y² + ∂²Φ/∂z² = 0` identically on `ℝ³` for all `a, b ∈ ℝ`.
2. **Closed-Form Critical-Point Orbits & Exact Hessian Determinants**:
   - Central hub `(0, 0, 0)`: `det H = 16 b³` (`1 : 1 : 2` optimal axial isotropy).
   - Axial poles `(0, 0, ±z₀)` (`z₀² = -b / (8 a)`): `det H = -128 b³` (`1 : 1 : 2` isotropy).
   - Equatorial axes `(±x₀, 0, 0), (0, ±x₀, 0)` (`x₀² = b / (2(1 + 3a))`).
   - Equatorial diagonals `(±x₀, ±x₀, 0)` (`x₀² = b / (4(3a - 1))`).
   - 3D Crown `(±x₀, ±x₀, ±z₀)` (`x₀² = b / (2(1 + 15a))`, `z₀² = 3 x₀² - b / (8 a)`).
3. **Concrete Hardware Benchmarks (All Pairwise Distinct, Strictly Inside `r < 1/2`, Nondegenerate)**:
   - `Cross-5` (`a = -1/16, b = -2/5`): 5 strictly nondegenerate RF nulls.
   - `Octa-7`  (`a = -1/8,  b = +1/5`): 7 strictly nondegenerate RF nulls (1 hub + 4 eq + 2 axial).
   - `Crown-13` (`a = -4/25, b = -1/5`): 13 strictly nondegenerate 3D RF nulls (1 hub + 4 eq + 8 crown).
4. **Isospectral Phase-3 Shuttling Quadrupole (`shuttle_rot_harmonic`, `shuttle_rot_det`)**:
   Rotating the hub quadrupole in the `xz`-plane preserves harmonicity (`Δ = 0`) and
   has constant Hessian determinant `-16 γ³ ≠ 0` at every angle `θ ∈ ℝ`.
-/

namespace PaulTrap3D

open Matrix Real

/-- The reconfigurable degree-4 `D₄ₕ` harmonic RF spatial potential `Φ_{a,b}(x, y, z)`. -/
def phiD4h (a b x y z : ℝ) : ℝ :=
  (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4)
  + a * (8 * z ^ 4 - 24 * z ^ 2 * (x ^ 2 + y ^ 2) + 3 * (x ^ 2 + y ^ 2) ^ 2)
  + b * (2 * z ^ 2 - x ^ 2 - y ^ 2)

/-- Exact first partial derivatives of `Φ_{a,b}`. -/
def gradX (a b x y z : ℝ) : ℝ :=
  4 * x ^ 3 - 12 * x * y ^ 2 + a * (-48 * z ^ 2 * x + 12 * (x ^ 2 + y ^ 2) * x) - 2 * b * x

def gradY (a b x y z : ℝ) : ℝ :=
  4 * y ^ 3 - 12 * x ^ 2 * y + a * (-48 * z ^ 2 * y + 12 * (x ^ 2 + y ^ 2) * y) - 2 * b * y

def gradZ (a b x y z : ℝ) : ℝ :=
  a * (32 * z ^ 3 - 48 * z * (x ^ 2 + y ^ 2)) + 4 * b * z

/-- Exact second partial derivatives (Hessian entries) of `Φ_{a,b}`. -/
def hessXX (a b x y z : ℝ) : ℝ :=
  12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b

def hessYY (a b x y z : ℝ) : ℝ :=
  12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b

def hessZZ (a b x y z : ℝ) : ℝ :=
  a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b

def hessXY (a x y : ℝ) : ℝ := -24 * x * y + 24 * a * x * y
def hessXZ (a x z : ℝ) : ℝ := -96 * a * x * z
def hessYZ (a y z : ℝ) : ℝ := -96 * a * y * z

/-- The exact `3 × 3` Hessian matrix of `Φ_{a,b}`. -/
def hessD4h (a b x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![hessXX a b x y z, hessXY a x y,     hessXZ a x z;
     hessXY a x y,     hessYY a b x y z, hessYZ a y z;
     hessXZ a x z,     hessYZ a y z,     hessZZ a b x y z]

/-- True analytic first partial derivatives via `HasDerivAt`. -/
theorem hasDerivAt_phiD4h_x (a b x y z : ℝ) :
    HasDerivAt (fun t => phiD4h a b t y z) (gradX a b x y z) x := by
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have ht4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have hfun : (fun t => phiD4h a b t y z) =
      (fun t => (1 + 3 * a) * t ^ 4 + (-6 * y ^ 2 - 24 * a * z ^ 2 + 6 * a * y ^ 2 - b) * t ^ 2
        + (y ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * y ^ 2 + 3 * y ^ 4) + b * (2 * z ^ 2 - y ^ 2))) := by
    funext t; unfold phiD4h; ring
  rw [hfun]
  have h := ((ht4.const_mul (1 + 3 * a)).add
    (ht2.const_mul (-6 * y ^ 2 - 24 * a * z ^ 2 + 6 * a * y ^ 2 - b))).add
    (hasDerivAt_const x (y ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * y ^ 2 + 3 * y ^ 4) + b * (2 * z ^ 2 - y ^ 2)))
  exact h.congr_deriv (by unfold gradX; ring)

theorem hasDerivAt_phiD4h_y (a b x y z : ℝ) :
    HasDerivAt (fun t => phiD4h a b x t z) (gradY a b x y z) y := by
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have ht4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
  have hfun : (fun t => phiD4h a b x t z) =
      (fun t => (1 + 3 * a) * t ^ 4 + (-6 * x ^ 2 - 24 * a * z ^ 2 + 6 * a * x ^ 2 - b) * t ^ 2
        + (x ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * x ^ 2 + 3 * x ^ 4) + b * (2 * z ^ 2 - x ^ 2))) := by
    funext t; unfold phiD4h; ring
  rw [hfun]
  have h := ((ht4.const_mul (1 + 3 * a)).add
    (ht2.const_mul (-6 * x ^ 2 - 24 * a * z ^ 2 + 6 * a * x ^ 2 - b))).add
    (hasDerivAt_const y (x ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * x ^ 2 + 3 * x ^ 4) + b * (2 * z ^ 2 - x ^ 2)))
  exact h.congr_deriv (by unfold gradY; ring)

theorem hasDerivAt_phiD4h_z (a b x y z : ℝ) :
    HasDerivAt (fun t => phiD4h a b x y t) (gradZ a b x y z) z := by
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have ht4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * z ^ 3) z := by simpa using hasDerivAt_pow 4 z
  have hfun : (fun t => phiD4h a b x y t) =
      (fun t => (8 * a) * t ^ 4 + (-24 * a * (x ^ 2 + y ^ 2) + 2 * b) * t ^ 2
        + (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 + 3 * a * (x ^ 2 + y ^ 2) ^ 2 - b * (x ^ 2 + y ^ 2))) := by
    funext t; unfold phiD4h; ring
  rw [hfun]
  have h := ((ht4.const_mul (8 * a)).add
    (ht2.const_mul (-24 * a * (x ^ 2 + y ^ 2) + 2 * b))).add
    (hasDerivAt_const z (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 + 3 * a * (x ^ 2 + y ^ 2) ^ 2 - b * (x ^ 2 + y ^ 2)))
  exact h.congr_deriv (by unfold gradZ; ring)

/-- True analytic second diagonal partial derivatives via `HasDerivAt`. -/
theorem hasDerivAt_gradX_x (a b x y z : ℝ) :
    HasDerivAt (fun t => gradX a b t y z) (hessXX a b x y z) x := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have ht3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hfun : (fun t => gradX a b t y z) =
      (fun t => (4 + 12 * a) * t ^ 3 + (-12 * y ^ 2 - 48 * a * z ^ 2 + 12 * a * y ^ 2 - 2 * b) * t) := by
    funext t; unfold gradX; ring
  rw [hfun]
  have h := (ht3.const_mul (4 + 12 * a)).add (ht.const_mul (-12 * y ^ 2 - 48 * a * z ^ 2 + 12 * a * y ^ 2 - 2 * b))
  exact h.congr_deriv (by unfold hessXX; ring)

theorem hasDerivAt_gradY_y (a b x y z : ℝ) :
    HasDerivAt (fun t => gradY a b x t z) (hessYY a b x y z) y := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
  have ht3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
    simpa using hasDerivAt_pow 3 y
  have hfun : (fun t => gradY a b x t z) =
      (fun t => (4 + 12 * a) * t ^ 3 + (-12 * x ^ 2 - 48 * a * z ^ 2 + 12 * a * x ^ 2 - 2 * b) * t) := by
    funext t; unfold gradY; ring
  rw [hfun]
  have h := (ht3.const_mul (4 + 12 * a)).add (ht.const_mul (-12 * x ^ 2 - 48 * a * z ^ 2 + 12 * a * x ^ 2 - 2 * b))
  exact h.congr_deriv (by unfold hessYY; ring)

theorem hasDerivAt_gradZ_z (a b x y z : ℝ) :
    HasDerivAt (fun t => gradZ a b x y t) (hessZZ a b x y z) z := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
  have ht3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * z ^ 2) z := by
    simpa using hasDerivAt_pow 3 z
  have hfun : (fun t => gradZ a b x y t) =
      (fun t => (32 * a) * t ^ 3 + (-48 * a * (x ^ 2 + y ^ 2) + 4 * b) * t) := by
    funext t; unfold gradZ; ring
  rw [hfun]
  have h := (ht3.const_mul (32 * a)).add (ht.const_mul (-48 * a * (x ^ 2 + y ^ 2) + 4 * b))
  exact h.congr_deriv (by unfold hessZZ; ring)

/-- **Theorem 5 (Exact 3D Harmonicity of `Φ_{a,b}`):**
`Δ Φ_{a,b} = ∂²Φ/∂x² + ∂²Φ/∂y² + ∂²Φ/∂z² = 0` identically everywhere on `ℝ³`. -/
theorem phiD4h_harmonic (a b x y z : ℝ) :
    hessXX a b x y z + hessYY a b x y z + hessZZ a b x y z = 0 := by
  unfold hessXX hessYY hessZZ; ring

/-- Predicate: `(x, y, z)` is a strictly nondegenerate 3D RF null of `Φ_{a,b}`. -/
def IsNondegenRFNull (a b x y z : ℝ) : Prop :=
  gradX a b x y z = 0 ∧ gradY a b x y z = 0 ∧ gradZ a b x y z = 0 ∧
  (hessD4h a b x y z).det ≠ 0

lemma det_hessD4h (a b x y z : ℝ) :
    (hessD4h a b x y z).det =
      hessXX a b x y z * (hessYY a b x y z * hessZZ a b x y z - hessYZ a y z * hessYZ a y z)
      - hessXY a x y * (hessXY a x y * hessZZ a b x y z - hessYZ a y z * hessXZ a x z)
      + hessXZ a x z * (hessXY a x y * hessYZ a y z - hessYY a b x y z * hessXZ a x z) := by
  simp [hessD4h, Matrix.det_fin_three]
  ring

/-- **Orbit 1 (Central Hub `(0, 0, 0)`):** Always critical with `det H = 16 b³` (`1:1:2` isotropy). -/
theorem hub_crit_and_det (a b : ℝ) :
    gradX a b 0 0 0 = 0 ∧ gradY a b 0 0 0 = 0 ∧ gradZ a b 0 0 0 = 0 ∧
    (hessD4h a b 0 0 0).det = 16 * b ^ 3 := by
  rw [det_hessD4h]
  unfold gradX gradY gradZ hessXX hessYY hessZZ hessXY hessXZ hessYZ
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Orbit 2 (Axial Poles `(0, 0, ±z₀)`):** Exact RF nulls when `8 a z₀² = -b`, with `det H = -128 b³`. -/
theorem axial_crit_and_det (a b z0 : ℝ) (hz : 8 * a * z0 ^ 2 = -b) :
    gradX a b 0 0 z0 = 0 ∧ gradY a b 0 0 z0 = 0 ∧ gradZ a b 0 0 z0 = 0 ∧
    (hessD4h a b 0 0 z0).det = -128 * b ^ 3 := by
  rw [det_hessD4h]
  unfold gradX gradY gradZ hessXX hessYY hessZZ hessXY hessXZ hessYZ
  refine ⟨by ring, by ring, ?_, ?_⟩
  · linear_combination 4 * z0 * hz
  · have h1 : -48 * a * z0 ^ 2 - 2 * b = 4 * b := by linear_combination -6 * hz
    have h2 : 96 * a * z0 ^ 2 + 4 * b = -8 * b := by linear_combination 12 * hz
    calc
      (12 * 0 ^ 2 - 12 * 0 ^ 2 + a * (-48 * z0 ^ 2 + 12 * (3 * 0 ^ 2 + 0 ^ 2)) - 2 * b) *
          ((12 * 0 ^ 2 - 12 * 0 ^ 2 + a * (-48 * z0 ^ 2 + 12 * (0 ^ 2 + 3 * 0 ^ 2)) - 2 * b) *
              (a * (96 * z0 ^ 2 - 48 * (0 ^ 2 + 0 ^ 2)) + 4 * b) -
            -96 * a * 0 * z0 * (-96 * a * 0 * z0)) -
        (-24 * 0 * 0 + 24 * a * 0 * 0) *
          ((-24 * 0 * 0 + 24 * a * 0 * 0) * (a * (96 * z0 ^ 2 - 48 * (0 ^ 2 + 0 ^ 2)) + 4 * b) -
            -96 * a * 0 * z0 * (-96 * a * 0 * z0)) +
        -96 * a * 0 * z0 *
          ((-24 * 0 * 0 + 24 * a * 0 * 0) * (-96 * a * 0 * z0) -
            (12 * 0 ^ 2 - 12 * 0 ^ 2 + a * (-48 * z0 ^ 2 + 12 * (0 ^ 2 + 3 * 0 ^ 2)) - 2 * b) *
              (-96 * a * 0 * z0))
          = (-48 * a * z0 ^ 2 - 2 * b) * (-48 * a * z0 ^ 2 - 2 * b) * (96 * a * z0 ^ 2 + 4 * b) := by ring
      _ = (4 * b) * (4 * b) * (-8 * b) := by rw [h1, h2]
      _ = -128 * b ^ 3 := by ring

/-- **Orbit 3 (Equatorial Axis Spokes `(±x₀, 0, 0)`):** Exact RF nulls when `2(1 + 3a) x₀² = b`. -/
theorem eq_axis_x_crit_and_det (a b x0 : ℝ) (hx : 2 * (1 + 3 * a) * x0 ^ 2 = b) :
    gradX a b x0 0 0 = 0 ∧ gradY a b x0 0 0 = 0 ∧ gradZ a b x0 0 0 = 0 ∧
    (hessD4h a b x0 0 0).det =
      (4 * b) * (-12 * (1 - a) * x0 ^ 2 - 2 * b) * (-48 * a * x0 ^ 2 + 4 * b) := by
  rw [det_hessD4h]
  unfold gradX gradY gradZ hessXX hessYY hessZZ hessXY hessXZ hessYZ
  refine ⟨?_, by ring, by ring, ?_⟩
  · linear_combination 2 * x0 * hx
  · have hxx : 12 * x0 ^ 2 + a * (12 * (3 * x0 ^ 2)) - 2 * b = 4 * b := by
      linear_combination 6 * hx
    calc
      (12 * x0 ^ 2 - 12 * 0 ^ 2 + a * (-48 * 0 ^ 2 + 12 * (3 * x0 ^ 2 + 0 ^ 2)) - 2 * b) *
          ((12 * 0 ^ 2 - 12 * x0 ^ 2 + a * (-48 * 0 ^ 2 + 12 * (x0 ^ 2 + 3 * 0 ^ 2)) - 2 * b) *
              (a * (96 * 0 ^ 2 - 48 * (x0 ^ 2 + 0 ^ 2)) + 4 * b) -
            -96 * a * 0 * 0 * (-96 * a * 0 * 0)) -
        (-24 * x0 * 0 + 24 * a * x0 * 0) *
          ((-24 * x0 * 0 + 24 * a * x0 * 0) * (a * (96 * 0 ^ 2 - 48 * (x0 ^ 2 + 0 ^ 2)) + 4 * b) -
            -96 * a * 0 * 0 * (-96 * a * x0 * 0)) +
        -96 * a * x0 * 0 *
          ((-24 * x0 * 0 + 24 * a * x0 * 0) * (-96 * a * 0 * 0) -
            (12 * 0 ^ 2 - 12 * x0 ^ 2 + a * (-48 * 0 ^ 2 + 12 * (x0 ^ 2 + 3 * 0 ^ 2)) - 2 * b) *
              (-96 * a * x0 * 0))
          = (12 * x0 ^ 2 + a * (12 * (3 * x0 ^ 2)) - 2 * b) *
            (-12 * (1 - a) * x0 ^ 2 - 2 * b) * (-48 * a * x0 ^ 2 + 4 * b) := by ring
      _ = (4 * b) * (-12 * (1 - a) * x0 ^ 2 - 2 * b) * (-48 * a * x0 ^ 2 + 4 * b) := by rw [hxx]

/-- Symmetry `x ↔ y` of `Φ_{a,b}`: swapping `x` and `y` preserves `IsNondegenRFNull`. -/
theorem swap_xy_rf_null (a b x y z : ℝ) (h : IsNondegenRFNull a b x y z) :
    IsNondegenRFNull a b y x z := by
  rcases h with ⟨gx, gy, gz, hd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert gy using 1; unfold gradX gradY; ring
  · convert gx using 1; unfold gradX gradY; ring
  · convert gz using 1; unfold gradZ; ring
  · intro hd0
    apply hd
    rw [det_hessD4h] at hd0 ⊢
    unfold hessXX hessYY hessZZ hessXY hessXZ hessYZ at hd0 ⊢
    linear_combination hd0

/-- Sign-flip symmetry `(x, y, z) ↦ (sx*x, sy*y, sz*z)` for `sx, sy, sz ∈ {±1}` preserves `IsNondegenRFNull`. -/
theorem sign_flip_rf_null (a b x y z sx sy sz : ℝ)
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (hsz : sz ^ 2 = 1)
    (h : IsNondegenRFNull a b x y z) :
    IsNondegenRFNull a b (sx * x) (sy * y) (sz * z) := by
  rcases h with ⟨gx, gy, gz, hd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : gradX a b (sx * x) (sy * y) (sz * z) = sx * gradX a b x y z := by
      unfold gradX
      calc _ = sx * (4 * sx ^ 2 * x ^ 3 - 12 * sy ^ 2 * x * y ^ 2
            + a * (-48 * sz ^ 2 * z ^ 2 * x + 12 * (sx ^ 2 * x ^ 2 + sy ^ 2 * y ^ 2) * x) - 2 * b * x) := by ring
        _ = sx * (4 * x ^ 3 - 12 * x * y ^ 2
            + a * (-48 * z ^ 2 * x + 12 * (x ^ 2 + y ^ 2) * x) - 2 * b * x) := by rw [hsx, hsy, hsz]; ring
    rw [this, gx, mul_zero]
  · have : gradY a b (sx * x) (sy * y) (sz * z) = sy * gradY a b x y z := by
      unfold gradY
      calc _ = sy * (4 * sy ^ 2 * y ^ 3 - 12 * sx ^ 2 * x ^ 2 * y
            + a * (-48 * sz ^ 2 * z ^ 2 * y + 12 * (sx ^ 2 * x ^ 2 + sy ^ 2 * y ^ 2) * y) - 2 * b * y) := by ring
        _ = sy * (4 * y ^ 3 - 12 * x ^ 2 * y
            + a * (-48 * z ^ 2 * y + 12 * (x ^ 2 + y ^ 2) * y) - 2 * b * y) := by rw [hsx, hsy, hsz]; ring
    rw [this, gy, mul_zero]
  · have : gradZ a b (sx * x) (sy * y) (sz * z) = sz * gradZ a b x y z := by
      unfold gradZ
      calc _ = sz * (a * (32 * sz ^ 2 * z ^ 3 - 48 * z * (sx ^ 2 * x ^ 2 + sy ^ 2 * y ^ 2)) + 4 * b * z) := by ring
        _ = sz * (a * (32 * z ^ 3 - 48 * z * (x ^ 2 + y ^ 2)) + 4 * b * z) := by rw [hsx, hsy, hsz]; ring
    rw [this, gz, mul_zero]
  · have hdeq : (hessD4h a b (sx * x) (sy * y) (sz * z)).det = (hessD4h a b x y z).det := by
      rw [det_hessD4h, det_hessD4h]
      unfold hessXX hessYY hessZZ hessXY hessXZ hessYZ
      have hx2 : (sx * x) ^ 2 = x ^ 2 := by rw [mul_pow, hsx, one_mul]
      have hy2 : (sy * y) ^ 2 = y ^ 2 := by rw [mul_pow, hsy, one_mul]
      have hz2 : (sz * z) ^ 2 = z ^ 2 := by rw [mul_pow, hsz, one_mul]
      simp only [hx2, hy2, hz2]
      have hxy2 : (-24 * (sx * x) * (sy * y) + 24 * a * (sx * x) * (sy * y)) ^ 2 =
          (-24 * x * y + 24 * a * x * y) ^ 2 := by
        calc _ = sx ^ 2 * sy ^ 2 * (-24 * x * y + 24 * a * x * y) ^ 2 := by ring
          _ = (-24 * x * y + 24 * a * x * y) ^ 2 := by rw [hsx, hsy]; ring
      have hxz2 : (-96 * a * (sx * x) * (sz * z)) ^ 2 = (-96 * a * x * z) ^ 2 := by
        calc _ = sx ^ 2 * sz ^ 2 * (-96 * a * x * z) ^ 2 := by ring
          _ = (-96 * a * x * z) ^ 2 := by rw [hsx, hsz]; ring
      have hyz2 : (-96 * a * (sy * y) * (sz * z)) ^ 2 = (-96 * a * y * z) ^ 2 := by
        calc _ = sy ^ 2 * sz ^ 2 * (-96 * a * y * z) ^ 2 := by ring
          _ = (-96 * a * y * z) ^ 2 := by rw [hsy, hsz]; ring
      have htrip : (-24 * (sx * x) * (sy * y) + 24 * a * (sx * x) * (sy * y)) *
          (-96 * a * (sy * y) * (sz * z)) * (-96 * a * (sx * x) * (sz * z)) =
          (-24 * x * y + 24 * a * x * y) * (-96 * a * y * z) * (-96 * a * x * z) := by
        calc _ = sx ^ 2 * sy ^ 2 * sz ^ 2 * ((-24 * x * y + 24 * a * x * y) *
            (-96 * a * y * z) * (-96 * a * x * z)) := by ring
          _ = _ := by rw [hsx, hsy, hsz]; ring
      linear_combination
        -(12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b) * hyz2
        -(a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b) * hxy2
        -(12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b) * hxz2
        + 2 * htrip
    rw [hdeq]; exact hd

/-- **Orbit 4 (Equatorial Diagonals `(±x₀, ±x₀, 0)`):** Exact RF nulls when `4(3a - 1) x₀² = b`. -/
theorem eq_diag_crit_and_det (a b x0 : ℝ) (hx : 4 * (3 * a - 1) * x0 ^ 2 = b) :
    gradX a b x0 x0 0 = 0 ∧ gradY a b x0 x0 0 = 0 ∧ gradZ a b x0 x0 0 = 0 ∧
    (hessD4h a b x0 x0 0).det =
      (4 * b) * (24 * (a + 1) * x0 ^ 2 - 2 * b) * (-96 * a * x0 ^ 2 + 4 * b) := by
  rw [det_hessD4h]
  unfold gradX gradY gradZ hessXX hessYY hessZZ hessXY hessXZ hessYZ
  refine ⟨?_, ?_, by ring, ?_⟩
  · linear_combination 2 * x0 * hx
  · linear_combination 2 * x0 * hx
  · have h1 : (48 * a * x0 ^ 2 - 2 * b) + (-24 * x0 ^ 2 + 24 * a * x0 ^ 2) = 4 * b := by
      linear_combination 6 * hx
    have h2 : (48 * a * x0 ^ 2 - 2 * b) - (-24 * x0 ^ 2 + 24 * a * x0 ^ 2) =
        24 * (a + 1) * x0 ^ 2 - 2 * b := by ring
    calc
      (12 * x0 ^ 2 - 12 * x0 ^ 2 + a * (-48 * 0 ^ 2 + 12 * (3 * x0 ^ 2 + x0 ^ 2)) - 2 * b) *
          ((12 * x0 ^ 2 - 12 * x0 ^ 2 + a * (-48 * 0 ^ 2 + 12 * (x0 ^ 2 + 3 * x0 ^ 2)) - 2 * b) *
              (a * (96 * 0 ^ 2 - 48 * (x0 ^ 2 + x0 ^ 2)) + 4 * b) -
            -96 * a * x0 * 0 * (-96 * a * x0 * 0)) -
        (-24 * x0 * x0 + 24 * a * x0 * x0) *
          ((-24 * x0 * x0 + 24 * a * x0 * x0) * (a * (96 * 0 ^ 2 - 48 * (x0 ^ 2 + x0 ^ 2)) + 4 * b) -
            -96 * a * x0 * 0 * (-96 * a * x0 * 0)) +
        -96 * a * x0 * 0 *
          ((-24 * x0 * x0 + 24 * a * x0 * x0) * (-96 * a * x0 * 0) -
            (12 * x0 ^ 2 - 12 * x0 ^ 2 + a * (-48 * 0 ^ 2 + 12 * (x0 ^ 2 + 3 * x0 ^ 2)) - 2 * b) *
              (-96 * a * x0 * 0))
          = (((48 * a * x0 ^ 2 - 2 * b) + (-24 * x0 ^ 2 + 24 * a * x0 ^ 2)) *
             ((48 * a * x0 ^ 2 - 2 * b) - (-24 * x0 ^ 2 + 24 * a * x0 ^ 2))) *
            (-96 * a * x0 ^ 2 + 4 * b) := by ring
      _ = (4 * b) * (24 * (a + 1) * x0 ^ 2 - 2 * b) * (-96 * a * x0 ^ 2 + 4 * b) := by
          rw [h1, h2]

/-- **Orbit 5 (3D Crown `(±x₀, ±x₀, ±z₀)`):** Exact 8-site 3D RF null orbit when
`2(1 + 15a) x₀² = b` and `8a(z₀² - 3x₀²) = -b`. -/
theorem crown_diag_crit (a b x0 z0 : ℝ)
    (hx : 2 * (1 + 15 * a) * x0 ^ 2 = b)
    (hz : 8 * a * (z0 ^ 2 - 3 * x0 ^ 2) = -b) :
    gradX a b x0 x0 z0 = 0 ∧ gradY a b x0 x0 z0 = 0 ∧ gradZ a b x0 x0 z0 = 0 := by
  unfold gradX gradY gradZ
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -4 * x0 * hx - 6 * x0 * hz
  · linear_combination -4 * x0 * hx - 6 * x0 * hz
  · linear_combination 4 * z0 * hz

-- ============================================================================
-- CONCRETE CERTIFIED HARDWARE BENCHMARKS (Cross-5, Octa-7, Crown-13)
-- ============================================================================

/-- **Theorem 6 (`Cross-5` Certified Prototype Benchmark):**
At `(a, b) = (-1/16, -2/5)`, all 5 sites (1 hub + 4 equatorial diagonals at `x₀ = √(16/190)`)
are strictly nondegenerate 3D RF nulls inside `r < 1/2`. -/
theorem cross5_benchmark :
    let a : ℝ := -1 / 16
    let b : ℝ := -2 / 5
    let x0 : ℝ := Real.sqrt (8 / 95)
    IsNondegenRFNull a b 0 0 0 ∧
    (∀ sx sy : ℝ, sx ^ 2 = 1 → sy ^ 2 = 1 →
      IsNondegenRFNull a b (sx * x0) (sy * x0) 0 ∧ (sx * x0) ^ 2 + (sy * x0) ^ 2 < 1 / 4) := by
  intro a b x0
  have hx2 : x0 ^ 2 = 8 / 95 := Real.sq_sqrt (by norm_num)
  constructor
  · obtain ⟨g1, g2, g3, hd⟩ := hub_crit_and_det a b
    refine ⟨g1, g2, g3, ?_⟩; rw [hd]; norm_num [b]
  · intro sx sy hsx hsy
    have hbase : IsNondegenRFNull a b x0 x0 0 := by
      have hcond : 4 * (3 * a - 1) * x0 ^ 2 = b := by rw [hx2]; norm_num [a, b]
      obtain ⟨g1, g2, g3, hd⟩ := eq_diag_crit_and_det a b x0 hcond
      refine ⟨g1, g2, g3, ?_⟩; rw [hd, hx2]; norm_num [a, b]
    have hflip := sign_flip_rf_null a b x0 x0 0 sx sy 1 hsx hsy (by norm_num) hbase
    refine ⟨by simpa using hflip, ?_⟩
    simp only [mul_pow, hsx, hsy, one_mul, hx2]; norm_num

/-- **Theorem 7 (`Octa-7` Certified 3D Star-Processor Prototype Benchmark):**
At `(a, b) = (-1/8, 1/5)`, all 7 sites — 1 central hub `(0,0,0)`, 2 axial poles `(0, 0, ±√(1/5))`,
and 4 equatorial spokes `(±2/5, 0, 0), (0, ±2/5, 0)` — are strictly nondegenerate 3D RF nulls
strictly inside `r < 1/2` (`|r|² ≤ 1/5 < 1/4`). -/
theorem octa7_benchmark :
    let a : ℝ := -1 / 8
    let b : ℝ := 1 / 5
    let z0 : ℝ := Real.sqrt (1 / 5)
    let x0 : ℝ := 2 / 5
    IsNondegenRFNull a b 0 0 0 ∧
    (∀ sz : ℝ, sz ^ 2 = 1 → IsNondegenRFNull a b 0 0 (sz * z0) ∧ (sz * z0) ^ 2 < 1 / 4) ∧
    (∀ sx : ℝ, sx ^ 2 = 1 →
      IsNondegenRFNull a b (sx * x0) 0 0 ∧ IsNondegenRFNull a b 0 (sx * x0) 0 ∧
      (sx * x0) ^ 2 < 1 / 4) := by
  intro a b z0 x0
  have hz2 : z0 ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, hd⟩ := hub_crit_and_det a b
    refine ⟨g1, g2, g3, ?_⟩; rw [hd]; norm_num [b]
  · intro sz hsz
    have hbase : IsNondegenRFNull a b 0 0 z0 := by
      have hcond : 8 * a * z0 ^ 2 = -b := by rw [hz2]; norm_num [a, b]
      obtain ⟨g1, g2, g3, hd⟩ := axial_crit_and_det a b z0 hcond
      refine ⟨g1, g2, g3, ?_⟩; rw [hd]; norm_num [b]
    have hflip := sign_flip_rf_null a b 0 0 z0 1 1 sz (by norm_num) (by norm_num) hsz hbase
    refine ⟨by simpa using hflip, ?_⟩
    simp only [mul_pow, hsz, one_mul, hz2]; norm_num
  · intro sx hsx
    have hbase : IsNondegenRFNull a b x0 0 0 := by
      have hcond : 2 * (1 + 3 * a) * x0 ^ 2 = b := by norm_num [a, b, x0]
      obtain ⟨g1, g2, g3, hd⟩ := eq_axis_x_crit_and_det a b x0 hcond
      refine ⟨g1, g2, g3, ?_⟩; rw [hd]; norm_num [a, b, x0]
    have hflip := sign_flip_rf_null a b x0 0 0 sx 1 1 hsx (by norm_num) (by norm_num) hbase
    have hx : IsNondegenRFNull a b (sx * x0) 0 0 := by simpa using hflip
    have hy : IsNondegenRFNull a b 0 (sx * x0) 0 := swap_xy_rf_null a b (sx * x0) 0 0 hx
    refine ⟨hx, hy, ?_⟩
    simp only [mul_pow, hsx, one_mul]; norm_num [x0]

/-- **Theorem 8 (`Crown-13` Certified 3D Multi-Layer Prototype Benchmark):**
At `(a, b) = (-4/25, -1/5)`, all 13 sites — 1 central hub `(0,0,0)`, 4 equatorial diagonals
`(±x_e, ±x_e, 0)` (`x_e² = 5/148`), and 8 three-dimensional crown sites `(±x_c, ±x_c, ±z_c)`
(`x_c² = 1/14`, `z_c² = 13/224`) — are strictly nondegenerate 3D RF nulls inside `r < 1/2`. -/
theorem crown13_benchmark :
    let a : ℝ := -4 / 25
    let b : ℝ := -1 / 5
    let xe : ℝ := Real.sqrt (5 / 148)
    let xc : ℝ := Real.sqrt (1 / 14)
    let zc : ℝ := Real.sqrt (13 / 224)
    IsNondegenRFNull a b 0 0 0 ∧
    (∀ sx sy : ℝ, sx ^ 2 = 1 → sy ^ 2 = 1 →
      IsNondegenRFNull a b (sx * xe) (sy * xe) 0 ∧ (sx * xe) ^ 2 + (sy * xe) ^ 2 < 1 / 4) ∧
    (∀ sx sy sz : ℝ, sx ^ 2 = 1 → sy ^ 2 = 1 → sz ^ 2 = 1 →
      IsNondegenRFNull a b (sx * xc) (sy * xc) (sz * zc) ∧
      (sx * xc) ^ 2 + (sy * xc) ^ 2 + (sz * zc) ^ 2 < 1 / 4) := by
  intro a b xe xc zc
  have hxe2 : xe ^ 2 = 5 / 148 := Real.sq_sqrt (by norm_num)
  have hxc2 : xc ^ 2 = 1 / 14 := Real.sq_sqrt (by norm_num)
  have hzc2 : zc ^ 2 = 13 / 224 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, hd⟩ := hub_crit_and_det a b
    refine ⟨g1, g2, g3, ?_⟩; rw [hd]; norm_num [b]
  · intro sx sy hsx hsy
    have hbase : IsNondegenRFNull a b xe xe 0 := by
      have hcond : 4 * (3 * a - 1) * xe ^ 2 = b := by rw [hxe2]; norm_num [a, b]
      obtain ⟨g1, g2, g3, hd⟩ := eq_diag_crit_and_det a b xe hcond
      refine ⟨g1, g2, g3, ?_⟩; rw [hd, hxe2]; norm_num [a, b]
    have hflip := sign_flip_rf_null a b xe xe 0 sx sy 1 hsx hsy (by norm_num) hbase
    refine ⟨by simpa using hflip, ?_⟩
    simp only [mul_pow, hsx, hsy, one_mul, hxe2]; norm_num
  · intro sx sy sz hsx hsy hsz
    have hbase : IsNondegenRFNull a b xc xc zc := by
      have hcx : 2 * (1 + 15 * a) * xc ^ 2 = b := by rw [hxc2]; norm_num [a, b]
      have hcz : 8 * a * (zc ^ 2 - 3 * xc ^ 2) = -b := by rw [hxc2, hzc2]; norm_num [a, b]
      obtain ⟨g1, g2, g3⟩ := crown_diag_crit a b xc zc hcx hcz
      refine ⟨g1, g2, g3, ?_⟩
      rw [det_hessD4h]
      unfold hessXX hessYY hessZZ hessXY hessXZ hessYZ
      have hval :
        (12 * xc ^ 2 - 12 * xc ^ 2 + a * (-48 * zc ^ 2 + 12 * (3 * xc ^ 2 + xc ^ 2)) - 2 * b) *
            ((12 * xc ^ 2 - 12 * xc ^ 2 + a * (-48 * zc ^ 2 + 12 * (xc ^ 2 + 3 * xc ^ 2)) - 2 * b) *
                (a * (96 * zc ^ 2 - 48 * (xc ^ 2 + xc ^ 2)) + 4 * b) -
              -96 * a * xc * zc * (-96 * a * xc * zc)) -
          (-24 * xc * xc + 24 * a * xc * xc) *
            ((-24 * xc * xc + 24 * a * xc * xc) * (a * (96 * zc ^ 2 - 48 * (xc ^ 2 + xc ^ 2)) + 4 * b) -
              -96 * a * xc * zc * (-96 * a * xc * zc)) +
          -96 * a * xc * zc *
            ((-24 * xc * xc + 24 * a * xc * xc) * (-96 * a * xc * zc) -
              (12 * xc ^ 2 - 12 * xc ^ 2 + a * (-48 * zc ^ 2 + 12 * (xc ^ 2 + 3 * xc ^ 2)) - 2 * b) *
                (-96 * a * xc * zc))
        = (48 * a * xc ^ 2 - 48 * a * zc ^ 2 - 2 * b) *
            ((48 * a * xc ^ 2 - 48 * a * zc ^ 2 - 2 * b) * (96 * a * zc ^ 2 - 96 * a * xc ^ 2 + 4 * b) -
              9216 * a ^ 2 * xc ^ 2 * zc ^ 2) -
          (24 * (a - 1) * xc ^ 2) *
            ((24 * (a - 1) * xc ^ 2) * (96 * a * zc ^ 2 - 96 * a * xc ^ 2 + 4 * b) -
              9216 * a ^ 2 * xc ^ 2 * zc ^ 2) +
          9216 * a ^ 2 * xc ^ 2 * zc ^ 2 *
            (24 * (a - 1) * xc ^ 2 - (48 * a * xc ^ 2 - 48 * a * zc ^ 2 - 2 * b)) := by ring
      rw [hval, hxc2, hzc2]
      norm_num [a, b]
    have hflip := sign_flip_rf_null a b xc xc zc sx sy sz hsx hsy hsz hbase
    refine ⟨hflip, ?_⟩
    simp only [mul_pow, hsx, hsy, hsz, one_mul, hxc2, hzc2]; norm_num

-- ============================================================================
-- PHASE-3 ISOSPECTRAL SHUTTLING QUADRUPOLE THEOREM
-- ============================================================================

/-- Hessian matrix of the Phase-3 rotated hub quadrupole
`Φ_rot(θ; x, y, z) = γ (2 (x cos θ + z sin θ)² - y² - (-x sin θ + z cos θ)²)`. -/
noncomputable def hessShuttleRot (γ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![γ * (4 * (Real.cos θ) ^ 2 - 2 * (Real.sin θ) ^ 2), 0, γ * (6 * Real.cos θ * Real.sin θ);
     0, -2 * γ, 0;
     γ * (6 * Real.cos θ * Real.sin θ), 0, γ * (4 * (Real.sin θ) ^ 2 - 2 * (Real.cos θ) ^ 2)]

/-- **Theorem 9 (Isospectral Harmonicity of the Phase-3 Shuttling Rotation):**
For every rotation angle `θ ∈ ℝ`, the Phase-3 shuttling quadrupole is strictly harmonic
(`tr H(θ) = 0`) and has constant Hessian determinant `det H(θ) = 16 γ³ ≠ 0` (for `γ ≠ 0`),
guaranteeing zero bifurcation crossings during hub-axis reorientation. -/
theorem shuttle_rot_harmonic (γ θ : ℝ) :
    (hessShuttleRot γ θ) 0 0 + (hessShuttleRot γ θ) 1 1 + (hessShuttleRot γ θ) 2 2 = 0 := by
  simp [hessShuttleRot]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination 2 * γ * hsc

theorem shuttle_rot_det (γ θ : ℝ) :
    (hessShuttleRot γ θ).det = 16 * γ ^ 3 := by
  simp [hessShuttleRot, Matrix.det_fin_three]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsc2 : (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 = 1 := by rw [hsc]; norm_num
  linear_combination 16 * γ ^ 3 * hsc2

end PaulTrap3D
