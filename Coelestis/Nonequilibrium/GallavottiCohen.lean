import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Ripple.CTMC.CTMC
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Basic

/-!
# NE-15 · Gallavotti–Cohen symmetry of the Lebowitz–Spohn tilted generator (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/GallavottiCohen.lean`, under the
same names. Catalogue id NE-15. The rate matrix is the vendored `Ripple.CTMC.QMatrix`.

**Proof sketch.** Entrywise, `(L_λ)ᵧₓ = w(y,x)^(1−λ) w(x,y)^λ = w(x,y)^(1−(1−λ)) w(y,x)^(1−λ)`,
which is `(L_{1−λ})ₓᵧ`; the diagonal does not depend on `λ`. Then Mathlib's
`Matrix.charpoly_transpose` gives equal characteristic polynomials, hence equal complex roots,
equal complex spectra (`Matrix.spectrum_transpose` after `Matrix.transpose_map`) and equal top
real parts. At `λ = 0`, `w^1 · w'^0 = w`, and Ripple's `QMatrix.row_sum_zero` gives zero row sums;
`λ = 1` is the transpose. For positive rates, `Real.rpow_def_of_pos` writes the powers as
exponentials.
-/

namespace Coelestis.Nonequilibrium

open Ripple.CTMC
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The generator of the jump process as a matrix: off-diagonal rates, diagonal minus the escape
rate. -/
def generatorMatrix (Q : QMatrix S) : Matrix S S ℝ := Matrix.of Q.rate

/-- The Lebowitz–Spohn tilted generator `L_λ`: off-diagonal `w(x,y)^(1−λ) w(y,x)^λ`, diagonal
`Q.rate x x = −Σ_{y≠x} w(x,y)`. -/
noncomputable def tiltedGenerator (Q : QMatrix S) (s : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => if x = y then Q.rate x x else Q.rate x y ^ (1 - s) * Q.rate y x ^ s

/-- The largest real part of an eigenvalue of `L_λ` (eigenvalues taken over `ℂ`); for an
irreducible chain this is the Lebowitz–Spohn `e(λ)`. -/
noncomputable def topEigenvalueRe (Q : QMatrix S) (s : ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ ((tiltedGenerator Q s).map (algebraMap ℝ ℂ)))

/-- **Lebowitz–Spohn symmetry.** `L_λᵀ = L_{1−λ}`. -/
theorem tiltedGenerator_transpose (Q : QMatrix S) (s : ℝ) :
    (tiltedGenerator Q s)ᵀ = tiltedGenerator Q (1 - s) := by
  ext x y
  simp only [Matrix.transpose_apply, tiltedGenerator, Matrix.of_apply, eq_comm (a := y)]
  split_ifs with h
  · subst h; rfl
  · rw [sub_sub_cancel, mul_comm]

/-- `L_λ` and `L_{1−λ}` have the same characteristic polynomial. -/
theorem tiltedGenerator_charpoly_symm (Q : QMatrix S) (s : ℝ) :
    (tiltedGenerator Q s).charpoly = (tiltedGenerator Q (1 - s)).charpoly := by
  rw [← tiltedGenerator_transpose, Matrix.charpoly_transpose]

/-- The complex eigenvalues of `L_λ`, counted with multiplicity, are those of `L_{1−λ}`. -/
theorem tiltedGenerator_eigenvalues_symm (Q : QMatrix S) (s : ℝ) :
    ((tiltedGenerator Q s).charpoly.map (algebraMap ℝ ℂ)).roots =
      ((tiltedGenerator Q (1 - s)).charpoly.map (algebraMap ℝ ℂ)).roots := by
  rw [tiltedGenerator_charpoly_symm]

/-- The complex spectrum of `L_λ` equals that of `L_{1−λ}`. -/
theorem tiltedGenerator_spectrum_symm (Q : QMatrix S) (s : ℝ) :
    spectrum ℂ ((tiltedGenerator Q s).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((tiltedGenerator Q (1 - s)).map (algebraMap ℝ ℂ)) := by
  rw [← tiltedGenerator_transpose, Matrix.transpose_map, Matrix.spectrum_transpose]

/-- **Gallavotti–Cohen symmetry** of the top eigenvalue: `e(λ) = e(1 − λ)`. -/
theorem topEigenvalueRe_symm (Q : QMatrix S) (s : ℝ) :
    topEigenvalueRe Q s = topEigenvalueRe Q (1 - s) := by
  rw [topEigenvalueRe, topEigenvalueRe, tiltedGenerator_spectrum_symm]

/-- At `λ = 0` the tilted generator is the ordinary generator. -/
theorem tiltedGenerator_zero (Q : QMatrix S) : tiltedGenerator Q 0 = generatorMatrix Q := by
  ext x y
  simp only [tiltedGenerator, generatorMatrix, Matrix.of_apply, sub_zero, Real.rpow_one,
    Real.rpow_zero, mul_one]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The ordinary generator `L_0` has zero row sums (conservation of probability). -/
theorem tiltedGenerator_zero_row_sum (Q : QMatrix S) (x : S) :
    ∑ y, tiltedGenerator Q 0 x y = 0 := by
  rw [tiltedGenerator_zero]
  exact Q.row_sum_zero x

/-- At `λ = 1` the tilted generator is the transpose of the ordinary generator. -/
theorem tiltedGenerator_one (Q : QMatrix S) : tiltedGenerator Q 1 = (generatorMatrix Q)ᵀ := by
  rw [← tiltedGenerator_zero, tiltedGenerator_transpose, sub_zero]

/-- For a pair of states with both rates positive, the tilt counts the jump-wise entropy
production: `(L_λ)ₓᵧ = w(x,y) · exp(−λ · log (w(x,y) / w(y,x)))`. -/
theorem tiltedGenerator_apply_of_pos (Q : QMatrix S) (s : ℝ) {x y : S} (hxy : x ≠ y)
    (hfwd : 0 < Q.rate x y) (hbwd : 0 < Q.rate y x) :
    tiltedGenerator Q s x y =
      Q.rate x y * Real.exp (-s * Real.log (Q.rate x y / Q.rate y x)) := by
  have hexp : ∀ t : ℝ, Q.rate x y * Real.exp t = Real.exp (Real.log (Q.rate x y) + t) := by
    intro t; rw [Real.exp_add, Real.exp_log hfwd]
  simp only [tiltedGenerator, Matrix.of_apply, hxy, ite_false]
  rw [Real.rpow_def_of_pos hfwd, Real.rpow_def_of_pos hbwd, ← Real.exp_add, hexp,
    Real.log_div hfwd.ne' hbwd.ne']
  congr 1
  ring

open Matrix Polynomial

/-- Two states: rate `a` from `0` to `1`, rate `b` back. -/
def twoState (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : QMatrix (Fin 2) where
  rate := ![![-a, a], ![b, -b]]
  rate_nonneg := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all
  rate_diag := by
    intro s; fin_cases s <;> simp [Finset.sum_filter, Fin.sum_univ_two]

theorem twoState_tilted (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tiltedGenerator (twoState a b ha hb) s =
      !![-a, a ^ (1 - s) * b ^ s; b ^ (1 - s) * a ^ s, -b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tiltedGenerator, twoState]

/-- Two-state spectrum: for positive rates the characteristic polynomial is `X² + (a+b) X` for every `λ`,
so the eigenvalues are `0` and `−(a+b)` on both sides of `λ ↔ 1 − λ`. -/
theorem twoState_charpoly (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (tiltedGenerator (twoState a b ha.le hb.le) s).charpoly = X ^ 2 + C (a + b) * X := by
  have hprod : a ^ (1 - s) * b ^ s * (b ^ (1 - s) * a ^ s) = a * b := by
    have h1 : a ^ (1 - s) * a ^ s = a := by
      rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]
    have h2 : b ^ s * b ^ (1 - s) = b := by
      rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one]
    calc a ^ (1 - s) * b ^ s * (b ^ (1 - s) * a ^ s)
        = (a ^ (1 - s) * a ^ s) * (b ^ s * b ^ (1 - s)) := by ring
      _ = a * b := by rw [h1, h2]
  rw [twoState_tilted, charpoly_fin_two, trace_fin_two_of, det_fin_two_of, hprod]
  simp only [neg_mul_neg, sub_self, map_zero, add_zero, map_add, map_neg]
  ring

end Coelestis.Nonequilibrium
