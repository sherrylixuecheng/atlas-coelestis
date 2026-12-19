import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Ripple.CTMC.CTMC
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Basic

/-!
# NE-15 · Gallavotti–Cohen symmetry of the Lebowitz–Spohn tilted generator (statement)

**Theory.** For a Markov jump process, the entropy produced along a trajectory is the sum, over
the jumps `x → y`, of `log (w(x,y) / w(y,x))`. Its moment generating function
`⟨exp(−λ · entropy)⟩` grows in time like `exp(t e(λ))`, and Lebowitz and Spohn (1999) showed that
the matrix driving this growth is the *tilted generator*
`(L_λ)ₓᵧ = w(x,y)^(1−λ) · w(y,x)^λ` for `x ≠ y`, `(L_λ)ₓₓ = −Σ_{y≠x} w(x,y)`.
Exchanging `x` and `y` turns `w(x,y)^(1−λ) w(y,x)^λ` into `w(x,y)^λ w(y,x)^(1−λ)`, so
`L_λᵀ = L_{1−λ}`. A matrix and its transpose have the same characteristic polynomial, so every
spectral quantity of `L_λ` (eigenvalues with multiplicity, the spectrum, the largest real part
`e(λ)`) is symmetric under `λ ↔ 1 − λ`. This is the Gallavotti–Cohen symmetry
`e(λ) = e(1 − λ)` in the Markov-jump setting.

**Setting and conventions.** A finite state space `S` and a rate matrix `Q : Ripple.CTMC.QMatrix S`
(vendored Ripple, the same structure used by NE-08 and SM-11): `Q.rate x y ≥ 0` is the rate of the
jump `x → y` for `x ≠ y`, and the diagonal is `Q.rate x x = −Σ_{y≠x} Q.rate x y`. Rows are the
state the jump leaves (generator acting on functions, `(L f)(x) = Σ_y L x y f y`); the transpose
acts on probability vectors. Powers are `Real.rpow`. The diagonal of `L_λ` does not depend on `λ`.

**Assumptions.** Physically, the rates satisfy microscopic reversibility
(`w(x,y) > 0 ↔ w(y,x) > 0`). The symmetry `L_λᵀ = L_{1−λ}` and its spectral consequences are
pure algebra and hold for every `QMatrix`, so they are stated without that hypothesis. A pair
with both rates zero gives the entry `0`. Without microscopic reversibility a one-way jump would
get the entry `0` for every `λ ≠ 0`, and the tilt would no longer count its (infinite) entropy.
Positivity of both rates is an explicit hypothesis of `tiltedGenerator_apply_of_pos`, which shows
that the tilt is `exp(−λ · log (w(x,y)/w(y,x)))`: the jump-wise entropy production whose average
is the Schnakenberg expression of NE-14.

**Not covered here.** The identification of `e(λ)` with the scaled cumulant generating function
of the entropy production (Perron–Frobenius and the Feynman–Kac formula), the large-deviation rate
function and its form `I(σ) − I(−σ) = −σ`, finite-time fluctuation theorems and path measures,
the Evans–Cohen–Morriss and Gallavotti–Cohen settings for deterministic thermostatted dynamics,
and continuous state spaces.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nonequilibrium/GallavottiCohen.lean` under the same names.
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
  sorry

/-- `L_λ` and `L_{1−λ}` have the same characteristic polynomial. -/
theorem tiltedGenerator_charpoly_symm (Q : QMatrix S) (s : ℝ) :
    (tiltedGenerator Q s).charpoly = (tiltedGenerator Q (1 - s)).charpoly := by
  sorry

/-- The complex eigenvalues of `L_λ`, counted with multiplicity, are those of `L_{1−λ}`. -/
theorem tiltedGenerator_eigenvalues_symm (Q : QMatrix S) (s : ℝ) :
    ((tiltedGenerator Q s).charpoly.map (algebraMap ℝ ℂ)).roots =
      ((tiltedGenerator Q (1 - s)).charpoly.map (algebraMap ℝ ℂ)).roots := by
  sorry

/-- The complex spectrum of `L_λ` equals that of `L_{1−λ}`. -/
theorem tiltedGenerator_spectrum_symm (Q : QMatrix S) (s : ℝ) :
    spectrum ℂ ((tiltedGenerator Q s).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((tiltedGenerator Q (1 - s)).map (algebraMap ℝ ℂ)) := by
  sorry

/-- **Gallavotti–Cohen symmetry** of the top eigenvalue: `e(λ) = e(1 − λ)`. -/
theorem topEigenvalueRe_symm (Q : QMatrix S) (s : ℝ) :
    topEigenvalueRe Q s = topEigenvalueRe Q (1 - s) := by
  sorry

/-- At `λ = 0` the tilted generator is the ordinary generator. -/
theorem tiltedGenerator_zero (Q : QMatrix S) : tiltedGenerator Q 0 = generatorMatrix Q := by
  sorry

/-- The ordinary generator `L_0` has zero row sums (conservation of probability). -/
theorem tiltedGenerator_zero_row_sum (Q : QMatrix S) (x : S) :
    ∑ y, tiltedGenerator Q 0 x y = 0 := by
  sorry

/-- At `λ = 1` the tilted generator is the transpose of the ordinary generator. -/
theorem tiltedGenerator_one (Q : QMatrix S) : tiltedGenerator Q 1 = (generatorMatrix Q)ᵀ := by
  sorry

/-- For a pair of states with both rates positive, the tilt counts the jump-wise entropy
production: `(L_λ)ₓᵧ = w(x,y) · exp(−λ · log (w(x,y) / w(y,x)))`. -/
theorem tiltedGenerator_apply_of_pos (Q : QMatrix S) (s : ℝ) {x y : S} (hxy : x ≠ y)
    (hfwd : 0 < Q.rate x y) (hbwd : 0 < Q.rate y x) :
    tiltedGenerator Q s x y =
      Q.rate x y * Real.exp (-s * Real.log (Q.rate x y / Q.rate y x)) := by
  sorry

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
  sorry

/-- Two-state spectrum: for positive rates the characteristic polynomial is `X² + (a+b) X` for every `λ`,
so the eigenvalues are `0` and `−(a+b)` on both sides of `λ ↔ 1 − λ`. -/
theorem twoState_charpoly (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (tiltedGenerator (twoState a b ha.le hb.le) s).charpoly = X ^ 2 + C (a + b) * X := by
  sorry

end Coelestis.Nonequilibrium
