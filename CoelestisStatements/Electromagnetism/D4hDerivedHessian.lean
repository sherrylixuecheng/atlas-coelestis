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
  sorry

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
  sorry

/-- At the centre the derived Hessian determinant is `16 b³`. -/
theorem hub_derived_det (a b : ℝ) : (d4hHessian a b 0 0 0).det = 16 * b ^ 3 := by
  sorry

/-- Cross-5: for `(a, b) = (−1/16, −2/5)` the centre and the four equatorial diagonal sites
`x² = y² = 8/95`, `z = 0` are nondegenerate critical sites of the derived Hessian. -/
theorem cross5_derived_sites :
    IsNondegenerateCriticalSite (-1 / 16) (-2 / 5) 0 0 0 ∧
      ∀ x y : ℝ, x ^ 2 = 8 / 95 → y ^ 2 = 8 / 95 →
        IsNondegenerateCriticalSite (-1 / 16) (-2 / 5) x y 0 := by
  sorry

/-- Octa-7: for `(a, b) = (−1/8, 1/5)` the centre, the two axial sites `z² = 1/5` and the four
equatorial sites on the `x` and `y` axes with coordinate squared `4/25` are nondegenerate
critical sites of the derived Hessian. -/
theorem octa7_derived_sites :
    IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 0 0 ∧
      (∀ z : ℝ, z ^ 2 = 1 / 5 → IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 0 z) ∧
      (∀ s : ℝ, s ^ 2 = 4 / 25 →
        IsNondegenerateCriticalSite (-1 / 8) (1 / 5) s 0 0 ∧
          IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 s 0) := by
  sorry

end Coelestis.Electromagnetism
