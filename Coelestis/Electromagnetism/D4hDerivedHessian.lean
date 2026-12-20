import Mathlib

/-!
# Nondegenerate critical sites of the D4h RF potential from its derived Hessian (extension of EL-43)

Theory. The reconfigurable quartic radio-frequency potential with `D₄ₕ` symmetry,
`Φ(x, y, z) = (x⁴ − 6x²y² + y⁴) + a (8z⁴ − 24z²(x² + y²) + 3(x² + y²)²) + b (2z² − x² − y²)`,
has a field-free trapping site wherever its gradient vanishes; the site is nondegenerate when
the Hessian determinant there is nonzero.

Setting. `Φ` is restated here as a real function of three real coordinates
(`d4hPotential`), using Mathlib only. The gradient components are the one-variable derivatives
`deriv` of `Φ` along each coordinate, and the Hessian (`d4hHessian`) is the 3 × 3 matrix whose
`(i, j)` entry is `∂_j ∂_i Φ`, again built from iterated `deriv`, including all six mixed
entries. Nothing in the Hessian is an encoded polynomial: the entries are computed
(`d4hPotential_hasDerivAt_partials`, `d4hHessian_eq`), and the determinants at the sites follow
from the computed matrix.

Results.
* `d4hHessian_eq`: the derived Hessian equals the explicit symmetric polynomial matrix.
* `hub_derived_det`: at the centre the determinant is `16 b³`.
* `cross5_derived_sites`: for `(a, b) = (−1/16, −2/5)` the centre and the four sites with
  `x² = y² = 8/95`, `z = 0` are nondegenerate critical sites.
* `octa7_derived_sites`: for `(a, b) = (−1/8, 1/5)` the centre, the two axial sites with
  `z² = 1/5` and the four equatorial sites on the `x` and `y` axes with coordinate squared `4/25`
  are nondegenerate critical sites.

Proof sketch. Each restriction of `Φ` or of a gradient component to one coordinate is a
polynomial `c₄ t⁴ + c₂ t² + c₀`, `c₃ t³ + c₁ t` or `q t² + c`, differentiated with
`hasDerivAt_pow`. The determinant is expanded by `Matrix.det_fin_three`; on the plane `z = 0`
and on the axis `x = y = 0` it factors, and the site equations are substituted.

Not covered: the Crown-13 sites (whose nondegeneracy still uses the imported encoded entries,
now matched to actual derivatives by EL-50), exhaustive enumeration of critical points,
the radius bounds of the imported benchmarks, Floquet or Mathieu stability, pseudopotential
theory, electrode synthesis and ion transport. Higher-order differentiability is not used:
the Hessian is the matrix of iterated coordinate derivatives.
Catalogue parent: EL-43; compare EL-50 (mixed partials of the imported gradient).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- The quartic `D₄ₕ` radio-frequency potential with shape parameters `a` and `b`. -/
def d4hPotential (a b x y z : ℝ) : ℝ :=
  (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4)
    + a * (8 * z ^ 4 - 24 * z ^ 2 * (x ^ 2 + y ^ 2) + 3 * (x ^ 2 + y ^ 2) ^ 2)
    + b * (2 * z ^ 2 - x ^ 2 - y ^ 2)

/-- Hessian of `d4hPotential` from iterated coordinate derivatives: entry `(i, j)` is
`∂_j ∂_i Φ` with coordinates ordered `x, y, z`. -/
noncomputable def d4hHessian (a b x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![deriv (fun t => deriv (fun u => d4hPotential a b u y z) t) x,
     deriv (fun t => deriv (fun u => d4hPotential a b u t z) x) y,
     deriv (fun t => deriv (fun u => d4hPotential a b u y t) x) z;
     deriv (fun t => deriv (fun u => d4hPotential a b t u z) y) x,
     deriv (fun t => deriv (fun u => d4hPotential a b x u z) t) y,
     deriv (fun t => deriv (fun u => d4hPotential a b x u t) y) z;
     deriv (fun t => deriv (fun u => d4hPotential a b t y u) z) x,
     deriv (fun t => deriv (fun u => d4hPotential a b x t u) z) y,
     deriv (fun t => deriv (fun u => d4hPotential a b x y u) t) z]

/-- `(x, y, z)` is a critical point of `Φ` (all three coordinate derivatives vanish) with
nonzero derived Hessian determinant. -/
def IsNondegenerateCriticalSite (a b x y z : ℝ) : Prop :=
  deriv (fun u => d4hPotential a b u y z) x = 0 ∧
    deriv (fun u => d4hPotential a b x u z) y = 0 ∧
    deriv (fun u => d4hPotential a b x y u) z = 0 ∧
    (d4hHessian a b x y z).det ≠ 0

/-! ## One-variable polynomial derivatives -/

private lemma hasDerivAt_quartic (c₄ c₂ c₀ t : ℝ) :
    HasDerivAt (fun u : ℝ => c₄ * u ^ 4 + c₂ * u ^ 2 + c₀) (c₄ * (4 * t ^ 3) + c₂ * (2 * t)) t := by
  have h4 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h := ((h4.const_mul c₄).fun_add (h2.const_mul c₂)).fun_add (hasDerivAt_const t c₀)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_cubic (c₃ c₁ t : ℝ) :
    HasDerivAt (fun u : ℝ => c₃ * u ^ 3 + c₁ * u) (c₃ * (3 * t ^ 2) + c₁) t := by
  have h3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have h := (h3.const_mul c₃).fun_add (h1.const_mul c₁)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_quad (q c t : ℝ) :
    HasDerivAt (fun u : ℝ => q * u ^ 2 + c) (q * (2 * t)) t := by
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h := (h2.const_mul q).fun_add (hasDerivAt_const t c)
  exact h.congr_deriv (by ring)

/-- If `f` agrees pointwise with `g` and `g` has derivative `c` at `x`, then `deriv f x = c`. -/
private lemma deriv_eq_of_pointwise {f g : ℝ → ℝ} {x c : ℝ} (hfg : ∀ t, f t = g t)
    (hg : HasDerivAt g c x) : deriv f x = c := by
  have hfun : f = g := funext hfg
  rw [hfun]
  exact hg.deriv

/-! ## Gradient -/

private def gX (a b x y z : ℝ) : ℝ :=
  4 * x ^ 3 - 12 * x * y ^ 2 + a * (-48 * z ^ 2 * x + 12 * (x ^ 2 + y ^ 2) * x) - 2 * b * x

private def gY (a b x y z : ℝ) : ℝ :=
  4 * y ^ 3 - 12 * x ^ 2 * y + a * (-48 * z ^ 2 * y + 12 * (x ^ 2 + y ^ 2) * y) - 2 * b * y

private def gZ (a b x y z : ℝ) : ℝ :=
  a * (32 * z ^ 3 - 48 * z * (x ^ 2 + y ^ 2)) + 4 * b * z

private lemma phi_x (a b x y z : ℝ) :
    HasDerivAt (fun u => d4hPotential a b u y z) (gX a b x y z) x := by
  have hfun : (fun u => d4hPotential a b u y z) = fun u =>
      (1 + 3 * a) * u ^ 4 + (-6 * y ^ 2 - 24 * a * z ^ 2 + 6 * a * y ^ 2 - b) * u ^ 2
        + (y ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * y ^ 2 + 3 * y ^ 4) + b * (2 * z ^ 2 - y ^ 2)) := by
    funext u
    unfold d4hPotential
    ring
  rw [hfun]
  exact (hasDerivAt_quartic (1 + 3 * a) (-6 * y ^ 2 - 24 * a * z ^ 2 + 6 * a * y ^ 2 - b)
    (y ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * y ^ 2 + 3 * y ^ 4) + b * (2 * z ^ 2 - y ^ 2)) x).congr_deriv
    (by unfold gX; ring)

private lemma phi_y (a b x y z : ℝ) :
    HasDerivAt (fun u => d4hPotential a b x u z) (gY a b x y z) y := by
  have hfun : (fun u => d4hPotential a b x u z) = fun u =>
      (1 + 3 * a) * u ^ 4 + (-6 * x ^ 2 - 24 * a * z ^ 2 + 6 * a * x ^ 2 - b) * u ^ 2
        + (x ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * x ^ 2 + 3 * x ^ 4) + b * (2 * z ^ 2 - x ^ 2)) := by
    funext u
    unfold d4hPotential
    ring
  rw [hfun]
  exact (hasDerivAt_quartic (1 + 3 * a) (-6 * x ^ 2 - 24 * a * z ^ 2 + 6 * a * x ^ 2 - b)
    (x ^ 4 + a * (8 * z ^ 4 - 24 * z ^ 2 * x ^ 2 + 3 * x ^ 4) + b * (2 * z ^ 2 - x ^ 2)) y).congr_deriv
    (by unfold gY; ring)

private lemma phi_z (a b x y z : ℝ) :
    HasDerivAt (fun u => d4hPotential a b x y u) (gZ a b x y z) z := by
  have hfun : (fun u => d4hPotential a b x y u) = fun u =>
      (8 * a) * u ^ 4 + (-24 * a * (x ^ 2 + y ^ 2) + 2 * b) * u ^ 2
        + (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 + 3 * a * (x ^ 2 + y ^ 2) ^ 2 - b * (x ^ 2 + y ^ 2)) := by
    funext u
    unfold d4hPotential
    ring
  rw [hfun]
  exact (hasDerivAt_quartic (8 * a) (-24 * a * (x ^ 2 + y ^ 2) + 2 * b)
    (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 + 3 * a * (x ^ 2 + y ^ 2) ^ 2 - b * (x ^ 2 + y ^ 2)) z).congr_deriv
    (by unfold gZ; ring)

/-- The three coordinate derivatives of `Φ`, computed as `HasDerivAt` statements. -/
theorem d4hPotential_hasDerivAt_partials (a b x y z : ℝ) :
    HasDerivAt (fun u => d4hPotential a b u y z)
        (4 * x ^ 3 - 12 * x * y ^ 2 + a * (-48 * z ^ 2 * x + 12 * (x ^ 2 + y ^ 2) * x)
          - 2 * b * x) x ∧
      HasDerivAt (fun u => d4hPotential a b x u z)
        (4 * y ^ 3 - 12 * x ^ 2 * y + a * (-48 * z ^ 2 * y + 12 * (x ^ 2 + y ^ 2) * y)
          - 2 * b * y) y ∧
      HasDerivAt (fun u => d4hPotential a b x y u)
        (a * (32 * z ^ 3 - 48 * z * (x ^ 2 + y ^ 2)) + 4 * b * z) z := by
  exact ⟨phi_x a b x y z, phi_y a b x y z, phi_z a b x y z⟩

/-! ## Second derivatives of the gradient components -/

private lemma gX_x (a b x y z : ℝ) : HasDerivAt (fun t => gX a b t y z)
    (12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b) x := by
  have hfun : (fun t => gX a b t y z) = fun t =>
      (4 + 12 * a) * t ^ 3 + (-12 * y ^ 2 - 48 * a * z ^ 2 + 12 * a * y ^ 2 - 2 * b) * t := by
    funext t
    unfold gX
    ring
  rw [hfun]
  exact (hasDerivAt_cubic (4 + 12 * a) (-12 * y ^ 2 - 48 * a * z ^ 2 + 12 * a * y ^ 2 - 2 * b)
    x).congr_deriv (by ring)

private lemma gX_y (a b x y z : ℝ) : HasDerivAt (fun t => gX a b x t z)
    (-24 * x * y + 24 * a * x * y) y := by
  have hfun : (fun t => gX a b x t z) = fun t =>
      ((-12 + 12 * a) * x) * t ^ 2 + (4 * x ^ 3 + a * (-48 * z ^ 2 * x + 12 * x ^ 3) - 2 * b * x) := by
    funext t
    unfold gX
    ring
  rw [hfun]
  exact (hasDerivAt_quad ((-12 + 12 * a) * x)
    (4 * x ^ 3 + a * (-48 * z ^ 2 * x + 12 * x ^ 3) - 2 * b * x) y).congr_deriv (by ring)

private lemma gX_z (a b x y z : ℝ) : HasDerivAt (fun t => gX a b x y t) (-96 * a * x * z) z := by
  have hfun : (fun t => gX a b x y t) = fun t =>
      (-48 * a * x) * t ^ 2 + (4 * x ^ 3 - 12 * x * y ^ 2 + a * (12 * (x ^ 2 + y ^ 2) * x)
        - 2 * b * x) := by
    funext t
    unfold gX
    ring
  rw [hfun]
  exact (hasDerivAt_quad (-48 * a * x)
    (4 * x ^ 3 - 12 * x * y ^ 2 + a * (12 * (x ^ 2 + y ^ 2) * x) - 2 * b * x) z).congr_deriv
    (by ring)

private lemma gY_x (a b x y z : ℝ) : HasDerivAt (fun t => gY a b t y z)
    (-24 * x * y + 24 * a * x * y) x := by
  have hfun : (fun t => gY a b t y z) = fun t =>
      ((-12 + 12 * a) * y) * t ^ 2 + (4 * y ^ 3 + a * (-48 * z ^ 2 * y + 12 * y ^ 3) - 2 * b * y) := by
    funext t
    unfold gY
    ring
  rw [hfun]
  exact (hasDerivAt_quad ((-12 + 12 * a) * y)
    (4 * y ^ 3 + a * (-48 * z ^ 2 * y + 12 * y ^ 3) - 2 * b * y) x).congr_deriv (by ring)

private lemma gY_y (a b x y z : ℝ) : HasDerivAt (fun t => gY a b x t z)
    (12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b) y := by
  have hfun : (fun t => gY a b x t z) = fun t =>
      (4 + 12 * a) * t ^ 3 + (-12 * x ^ 2 - 48 * a * z ^ 2 + 12 * a * x ^ 2 - 2 * b) * t := by
    funext t
    unfold gY
    ring
  rw [hfun]
  exact (hasDerivAt_cubic (4 + 12 * a) (-12 * x ^ 2 - 48 * a * z ^ 2 + 12 * a * x ^ 2 - 2 * b)
    y).congr_deriv (by ring)

private lemma gY_z (a b x y z : ℝ) : HasDerivAt (fun t => gY a b x y t) (-96 * a * y * z) z := by
  have hfun : (fun t => gY a b x y t) = fun t =>
      (-48 * a * y) * t ^ 2 + (4 * y ^ 3 - 12 * x ^ 2 * y + a * (12 * (x ^ 2 + y ^ 2) * y)
        - 2 * b * y) := by
    funext t
    unfold gY
    ring
  rw [hfun]
  exact (hasDerivAt_quad (-48 * a * y)
    (4 * y ^ 3 - 12 * x ^ 2 * y + a * (12 * (x ^ 2 + y ^ 2) * y) - 2 * b * y) z).congr_deriv
    (by ring)

private lemma gZ_x (a b x y z : ℝ) : HasDerivAt (fun t => gZ a b t y z) (-96 * a * x * z) x := by
  have hfun : (fun t => gZ a b t y z) = fun t =>
      (-48 * a * z) * t ^ 2 + (a * (32 * z ^ 3 - 48 * z * y ^ 2) + 4 * b * z) := by
    funext t
    unfold gZ
    ring
  rw [hfun]
  exact (hasDerivAt_quad (-48 * a * z) (a * (32 * z ^ 3 - 48 * z * y ^ 2) + 4 * b * z)
    x).congr_deriv (by ring)

private lemma gZ_y (a b x y z : ℝ) : HasDerivAt (fun t => gZ a b x t z) (-96 * a * y * z) y := by
  have hfun : (fun t => gZ a b x t z) = fun t =>
      (-48 * a * z) * t ^ 2 + (a * (32 * z ^ 3 - 48 * z * x ^ 2) + 4 * b * z) := by
    funext t
    unfold gZ
    ring
  rw [hfun]
  exact (hasDerivAt_quad (-48 * a * z) (a * (32 * z ^ 3 - 48 * z * x ^ 2) + 4 * b * z)
    y).congr_deriv (by ring)

private lemma gZ_z (a b x y z : ℝ) : HasDerivAt (fun t => gZ a b x y t)
    (a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b) z := by
  have hfun : (fun t => gZ a b x y t) = fun t =>
      (32 * a) * t ^ 3 + (-48 * a * (x ^ 2 + y ^ 2) + 4 * b) * t := by
    funext t
    unfold gZ
    ring
  rw [hfun]
  exact (hasDerivAt_cubic (32 * a) (-48 * a * (x ^ 2 + y ^ 2) + 4 * b) z).congr_deriv (by ring)

/-! ## The derived Hessian -/

/-- Every entry of the derived Hessian, including the six mixed ones, is computed; the result
is the symmetric polynomial matrix below. -/
theorem d4hHessian_eq (a b x y z : ℝ) :
    d4hHessian a b x y z =
      !![12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b,
         -24 * x * y + 24 * a * x * y,
         -96 * a * x * z;
         -24 * x * y + 24 * a * x * y,
         12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b,
         -96 * a * y * z;
         -96 * a * x * z,
         -96 * a * y * z,
         a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b] := by
  have hx : ∀ x y z : ℝ, deriv (fun u => d4hPotential a b u y z) x = gX a b x y z :=
    fun x y z => (phi_x a b x y z).deriv
  have hy : ∀ x y z : ℝ, deriv (fun u => d4hPotential a b x u z) y = gY a b x y z :=
    fun x y z => (phi_y a b x y z).deriv
  have hz : ∀ x y z : ℝ, deriv (fun u => d4hPotential a b x y u) z = gZ a b x y z :=
    fun x y z => (phi_z a b x y z).deriv
  have e00 : deriv (fun t => deriv (fun u => d4hPotential a b u y z) t) x
      = 12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b :=
    deriv_eq_of_pointwise (fun t => hx t y z) (gX_x a b x y z)
  have e01 : deriv (fun t => deriv (fun u => d4hPotential a b u t z) x) y
      = -24 * x * y + 24 * a * x * y :=
    deriv_eq_of_pointwise (fun t => hx x t z) (gX_y a b x y z)
  have e02 : deriv (fun t => deriv (fun u => d4hPotential a b u y t) x) z = -96 * a * x * z :=
    deriv_eq_of_pointwise (fun t => hx x y t) (gX_z a b x y z)
  have e10 : deriv (fun t => deriv (fun u => d4hPotential a b t u z) y) x
      = -24 * x * y + 24 * a * x * y :=
    deriv_eq_of_pointwise (fun t => hy t y z) (gY_x a b x y z)
  have e11 : deriv (fun t => deriv (fun u => d4hPotential a b x u z) t) y
      = 12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b :=
    deriv_eq_of_pointwise (fun t => hy x t z) (gY_y a b x y z)
  have e12 : deriv (fun t => deriv (fun u => d4hPotential a b x u t) y) z = -96 * a * y * z :=
    deriv_eq_of_pointwise (fun t => hy x y t) (gY_z a b x y z)
  have e20 : deriv (fun t => deriv (fun u => d4hPotential a b t y u) z) x = -96 * a * x * z :=
    deriv_eq_of_pointwise (fun t => hz t y z) (gZ_x a b x y z)
  have e21 : deriv (fun t => deriv (fun u => d4hPotential a b x t u) z) y = -96 * a * y * z :=
    deriv_eq_of_pointwise (fun t => hz x t z) (gZ_y a b x y z)
  have e22 : deriv (fun t => deriv (fun u => d4hPotential a b x y u) t) z
      = a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b :=
    deriv_eq_of_pointwise (fun t => hz x y t) (gZ_z a b x y z)
  unfold d4hHessian
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]

/-- Determinant of a symmetric `3 × 3` matrix given by its six independent entries. -/
private lemma det_sym3 (p q r s u w : ℝ) :
    (!![p, q, r; q, s, u; r, u, w] : Matrix (Fin 3) (Fin 3) ℝ).det
      = p * s * w - p * u * u - q * q * w + q * u * r + r * q * u - r * s * r := by
  rw [Matrix.det_fin_three]
  first
    | (simp; done)
    | (simp; ring)
    | (simp [Matrix.vecHead, Matrix.vecTail]; ring)

/-- On the plane `z = 0` the derived Hessian determinant factors. -/
private lemma det_equatorial (a b x y : ℝ) :
    (d4hHessian a b x y 0).det
      = (a * (-48 * (x ^ 2 + y ^ 2)) + 4 * b)
        * ((12 * x ^ 2 - 12 * y ^ 2 + a * (12 * (3 * x ^ 2 + y ^ 2)) - 2 * b)
            * (12 * y ^ 2 - 12 * x ^ 2 + a * (12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b)
          - (24 * a - 24) ^ 2 * (x ^ 2 * y ^ 2)) := by
  rw [d4hHessian_eq, det_sym3]
  ring

/-- On the axis `x = y = 0` the derived Hessian is diagonal. -/
private lemma det_axial (a b z : ℝ) :
    (d4hHessian a b 0 0 z).det
      = (a * (-48 * z ^ 2) - 2 * b) ^ 2 * (a * (96 * z ^ 2) + 4 * b) := by
  rw [d4hHessian_eq, det_sym3]
  ring

/-- At the centre the derived Hessian determinant is `16 b³`. -/
theorem hub_derived_det (a b : ℝ) : (d4hHessian a b 0 0 0).det = 16 * b ^ 3 := by
  rw [det_equatorial]
  ring

/-- The centre is a critical point for every `a, b`. -/
private lemma hub_critical (a b : ℝ) :
    deriv (fun u => d4hPotential a b u 0 0) 0 = 0 ∧
      deriv (fun u => d4hPotential a b 0 u 0) 0 = 0 ∧
      deriv (fun u => d4hPotential a b 0 0 u) 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(phi_x a b 0 0 0).deriv]
    unfold gX
    ring
  · rw [(phi_y a b 0 0 0).deriv]
    unfold gY
    ring
  · rw [(phi_z a b 0 0 0).deriv]
    unfold gZ
    ring

/-- Cross-5: for `(a, b) = (−1/16, −2/5)` the centre and the four equatorial diagonal sites
`x² = y² = 8/95`, `z = 0` are nondegenerate critical sites of the derived Hessian. -/
theorem cross5_derived_sites :
    IsNondegenerateCriticalSite (-1 / 16) (-2 / 5) 0 0 0 ∧
      ∀ x y : ℝ, x ^ 2 = 8 / 95 → y ^ 2 = 8 / 95 →
        IsNondegenerateCriticalSite (-1 / 16) (-2 / 5) x y 0 := by
  unfold IsNondegenerateCriticalSite
  constructor
  · obtain ⟨h1, h2, h3⟩ := hub_critical (-1 / 16) (-2 / 5)
    refine ⟨h1, h2, h3, ?_⟩
    rw [hub_derived_det]
    norm_num
  · intro x y hx2 hy2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(phi_x (-1 / 16) (-2 / 5) x y 0).deriv]
      unfold gX
      linear_combination (x * (4 + 12 * (-1 / 16))) * hx2 + (x * (-12 + 12 * (-1 / 16))) * hy2
    · rw [(phi_y (-1 / 16) (-2 / 5) x y 0).deriv]
      unfold gY
      linear_combination (y * (4 + 12 * (-1 / 16))) * hy2 + (y * (-12 + 12 * (-1 / 16))) * hx2
    · rw [(phi_z (-1 / 16) (-2 / 5) x y 0).deriv]
      unfold gZ
      ring
    · rw [det_equatorial, hx2, hy2]
      norm_num

/-- Octa-7: for `(a, b) = (−1/8, 1/5)` the centre, the two axial sites `z² = 1/5` and the four
equatorial sites on the `x` and `y` axes with coordinate squared `4/25` are nondegenerate
critical sites of the derived Hessian. -/
theorem octa7_derived_sites :
    IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 0 0 ∧
      (∀ z : ℝ, z ^ 2 = 1 / 5 → IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 0 z) ∧
      (∀ s : ℝ, s ^ 2 = 4 / 25 →
        IsNondegenerateCriticalSite (-1 / 8) (1 / 5) s 0 0 ∧
          IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 s 0) := by
  unfold IsNondegenerateCriticalSite
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hub_critical (-1 / 8) (1 / 5)
    refine ⟨h1, h2, h3, ?_⟩
    rw [hub_derived_det]
    norm_num
  · intro z hz2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(phi_x (-1 / 8) (1 / 5) 0 0 z).deriv]
      unfold gX
      ring
    · rw [(phi_y (-1 / 8) (1 / 5) 0 0 z).deriv]
      unfold gY
      ring
    · rw [(phi_z (-1 / 8) (1 / 5) 0 0 z).deriv]
      unfold gZ
      linear_combination (32 * (-1 / 8) * z) * hz2
    · rw [det_axial, hz2]
      norm_num
  · intro s hs2
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(phi_x (-1 / 8) (1 / 5) s 0 0).deriv]
        unfold gX
        linear_combination (s * (4 + 12 * (-1 / 8))) * hs2
      · rw [(phi_y (-1 / 8) (1 / 5) s 0 0).deriv]
        unfold gY
        ring
      · rw [(phi_z (-1 / 8) (1 / 5) s 0 0).deriv]
        unfold gZ
        ring
      · rw [det_equatorial, hs2]
        norm_num
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(phi_x (-1 / 8) (1 / 5) 0 s 0).deriv]
        unfold gX
        ring
      · rw [(phi_y (-1 / 8) (1 / 5) 0 s 0).deriv]
        unfold gY
        linear_combination (s * (4 + 12 * (-1 / 8))) * hs2
      · rw [(phi_z (-1 / 8) (1 / 5) 0 s 0).deriv]
        unfold gZ
        ring
      · rw [det_equatorial, hs2]
        norm_num

end Coelestis.Electromagnetism
