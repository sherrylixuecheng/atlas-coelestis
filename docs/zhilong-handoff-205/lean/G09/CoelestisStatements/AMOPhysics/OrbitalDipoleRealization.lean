import PhyslibAlpha.QuantumMechanics.Hydrogen.Degeneracy

import Mathlib.Tactic

/-!
# AM-05 · The position operator realizes the dipole channels `l → l ± 1`

The dipole selection rule assumes an odd rank-one tensor operator. On harmonic polynomials the
multiplication by a coordinate provides it: for `P` harmonic and homogeneous of degree `l` in `d`
variables with `a (2l + d − 2) = 1`,
`x_i P = (x_i P − a r² ∂_i P) + a r² ∂_i P`,
where the first bracket is harmonic of degree `l + 1` and `∂_i P` is harmonic of degree `l − 1`.
On the unit sphere (`r² = 1`) this is the decomposition of `x_i Y_l` into degrees `l ± 1` only.

Setting and assumptions: real polynomials in finitely many variables. Radial matrix elements and
the electromagnetic transition rate are not covered.

Proof sketch: `Δ(x_i P) = 2 ∂_i P` and `Δ(r² Q) = (2d + 4m) Q` for harmonic `Q` of degree `m`,
by the product rule and Euler's identity; take `Q = ∂_i P`, `m = l − 1`.

Catalogue id: AM-05. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MvPolynomial PhyslibAlpha.Hydrogen

variable {d : ℕ}

/-- `Δ(x_i P) = 2 ∂_i P` for harmonic `P`. -/
theorem polyLaplacian_coordinate_mul (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : polyLaplacian d P = 0) : polyLaplacian d (X i * P) = 2 * pderiv i P := by
  sorry

/-- `Δ(r² Q) = (2d + 4m) Q` for a harmonic homogeneous `Q` of degree `m`. -/
theorem polyLaplacian_rSq_mul {m : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hHom : Q.IsHomogeneous m)
    (hQ : polyLaplacian d Q = 0) :
    polyLaplacian d (rSq d * Q) =
      (2 * (d : MvPolynomial (Fin d) ℝ) + 4 * (m : MvPolynomial (Fin d) ℝ)) * Q := by
  sorry

/-- Derivatives of harmonic polynomials are harmonic, one degree lower. -/
theorem pderiv_mem_harmonicSubmodule {l : ℕ} (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ harmonicSubmodule d l) : pderiv i P ∈ harmonicSubmodule d (l - 1) := by
  sorry

/-- The degree-raising part of `x_i P` is harmonic of degree `l + 1`. -/
theorem dipole_raising_mem_harmonicSubmodule {l : ℕ} (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ harmonicSubmodule d l) (a : ℝ) (ha : a * (2 * (l : ℝ) + (d : ℝ) - 2) = 1) :
    X i * P - C a * (rSq d * pderiv i P) ∈ harmonicSubmodule d (l + 1) := by
  sorry

/-- Multiplication by a coordinate maps degree-`l` harmonics into `H_{l+1} ⊕ r² H_{l−1}`. -/
theorem coordinate_mul_harmonic_decomposition {l : ℕ} (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ harmonicSubmodule d l) (hDegree : 2 * (l : ℝ) + (d : ℝ) - 2 ≠ 0) :
    ∃ Qup ∈ harmonicSubmodule d (l + 1), ∃ Qdown ∈ harmonicSubmodule d (l - 1),
      X i * P = Qup + rSq d * Qdown := by
  sorry

end Coelestis.AMOPhysics
