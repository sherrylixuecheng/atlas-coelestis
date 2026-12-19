import Mathlib
import LandauDamping.Base.CoordSobolev.Separable
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.Hermite

/-!
# `eq:P08-hermite`: the multi-index derivative of `e^{−|y|²}` is `H_β` times the Gaussian

The identification the source *defines* `H_β` by,

    ∂^β_y e^{−|y|²} = (−1)^{|β|} H_β(y) e^{−|y|²},

together with the source's own recursion `H_{β+e_j} = 2y_j H_β − ∂_{y_j} H_β` (Step 1 of the proof
of `lem:P08-sigma-deriv`). The companion module `SymbolDeriv/Hermite.lean` takes the closed product
form as the *definition* of `H_β`; this module is what ties that form to the source's.

Nothing here mentions the regularizer symbol: it is the bare Gaussian on the `ℓ²` frequency space.

## How the type seam is crossed

`eq:P08-hermite` differentiates in the *velocity-frequency* variable, which lives on
`EuclideanSpace ℝ (Fin d)`, while the repository's multi-index coordinate derivative
`CoordSobolev.iteratedCoordDerivX` acts on the sup-normed `Geometry.X d`. The bridge is
`CoordSobolev.euclidCoordDerivFamily` (and its one-step form `euclidCoordDerivX`), the real-valued
twin of `Background.coordDerivFamily`; see `Base/CoordSobolev/Separable.lean`. Nothing about the
mathematics changes — the two carriers are the same set with equivalent norms — but the derivative
has to be *said* on one of them, and every statement below says it on the `ℓ²` one, where
`FieldTrace.sepsSymbol` lives.

## Why the Gaussian is easy on this route

`e^{−|y|²} = ∏_j e^{−y_j²}` on the `ℓ²`-structured space, and
`CoordSobolev.iteratedCoordDerivX_sepProd` turns the `d`-dimensional multi-index derivative of a
coordinate-separable product into `d` one-variable derivatives. So `eq:P08-hermite` reduces to the
one-variable statement `(d/du)^n e^{−u²} = (−1)^n h_n(u) e^{−u²}`, an induction of four lines on
the `hermiteP` recursion.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-hermite`, Step 1 of the proof of
`lem:P08-sigma-deriv`.
-/

namespace Hermite

open CylinderFourier CoordSobolev
open scoped ContDiff

variable {d : ℕ}

/-! ## The one-variable Hermite polynomials as smooth functions -/

/-- Polynomial evaluation is `C^∞`. -/
theorem contDiff_hermiteP_eval (n : ℕ) :
    ContDiff ℝ ∞ (fun u : ℝ => (hermiteP n).eval u) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    Polynomial.contDiff_aeval (𝕜 := ℝ) (hermiteP n) ∞

/-- The derivative of `u ↦ h_n(u)` is the evaluation of the algebraic derivative — the step that
lets the recursion `hermiteP_succ` be stated with `Polynomial.derivative` and consumed as an
analytic derivative. -/
theorem deriv_hermiteP_eval (n : ℕ) :
    deriv (fun u : ℝ => (hermiteP n).eval u)
      = fun u : ℝ => (Polynomial.derivative (hermiteP n)).eval u := by
  funext u
  exact Polynomial.deriv (hermiteP n)

/-! ## `eq:P08-hermite` in one variable -/

/-- **`eq:P08-hermite`, one variable.** `(d/du)^n e^{−u²} = (−1)^n h_n(u) e^{−u²}`.

Induction on `n` through `hermiteP_succ`: differentiating `(−1)^n h_n e^{−u²}` gives
`(−1)^n(h_n' − 2u h_n)e^{−u²} = (−1)^{n+1}(2u h_n − h_n')e^{−u²}`, and `2X h_n − h_n'` *is*
`h_{n+1}`. -/
theorem iterate_deriv_gaussian (n : ℕ) :
    deriv^[n] (fun u : ℝ => Real.exp (-u ^ 2))
      = fun u : ℝ => (-1 : ℝ) ^ n * (hermiteP n).eval u * Real.exp (-u ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext u
    have hg : HasDerivAt (fun v : ℝ => Real.exp (-v ^ 2))
        (Real.exp (-u ^ 2) * (-(2 * u))) u := by
      have h1 : HasDerivAt (fun v : ℝ => -v ^ 2) (-(2 * u)) u := by
        simpa using! ((hasDerivAt_pow 2 u).neg)
      simpa using h1.exp
    have hp : HasDerivAt (fun v : ℝ => (hermiteP n).eval v)
        ((Polynomial.derivative (hermiteP n)).eval u) u :=
      (hermiteP n).hasDerivAt u
    have hmul : HasDerivAt (fun v : ℝ => (-1 : ℝ) ^ n * (hermiteP n).eval v * Real.exp (-v ^ 2))
        ((-1 : ℝ) ^ n * ((Polynomial.derivative (hermiteP n)).eval u * Real.exp (-u ^ 2)
          + (hermiteP n).eval u * (Real.exp (-u ^ 2) * (-(2 * u))))) u := by
      have := (hp.mul hg).const_mul ((-1 : ℝ) ^ n)
      simpa [mul_assoc] using this
    rw [hmul.deriv, hermiteP_succ n]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      pow_succ]
    ring

/-! ## `eq:P08-hermite` at a multi-index -/

/-- Splitting the `i`-th factor off the product form of `H_β`. -/
theorem hermitePoly_eq_mul_erase (β : Fin d → ℕ) (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    hermitePoly β y
      = (hermiteP (β i)).eval (y i)
          * ∏ j ∈ Finset.univ.erase i, (hermiteP (β j)).eval (y j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => (hermiteP (β j)).eval (y j))
    (Finset.mem_univ i)).symm

/-- **`eq:P08-hermite`, the recursion** (Step 1 of `lem:P08-sigma-deriv`):

    H_{β + e_j}(y) = 2 y_j H_β(y) − ∂_{y_j} H_β(y).

`SymbolDeriv/Hermite.lean` took the closed product form as the definition of `H_β`; this is the
source's own defining recursion, recovered from it. The derivative is the `ℓ²`-carrier coordinate
derivative `euclidCoordDerivX`, and it is a genuine derivative — no junk value is involved, since a
polynomial in the coordinates is `C^∞`. -/
theorem hermitePoly_succ (β : Fin d → ℕ) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    hermitePoly (β + Pi.single i 1) y
      = 2 * y i * hermitePoly β y - euclidCoordDerivX i (hermitePoly β) y := by
  classical
  set φ : Fin d → ℝ → ℝ := fun j u => (hermiteP (β j)).eval u with hφdef
  have hφ : ∀ j, ContDiff ℝ ∞ (φ j) := fun j => contDiff_hermiteP_eval (β j)
  have hF : ∀ ξ : EuclideanSpace ℝ (Fin d), hermitePoly β ξ = ∏ j, φ j (ξ j) := fun _ => rfl
  have hrest : ∏ j ∈ Finset.univ.erase i, Function.update φ i (deriv (φ i)) j (y j)
      = ∏ j ∈ Finset.univ.erase i, (hermiteP (β j)).eval (y j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hderiv : euclidCoordDerivX i (hermitePoly β) y
      = (Polynomial.derivative (hermiteP (β i))).eval (y i)
          * ∏ j ∈ Finset.univ.erase i, (hermiteP (β j)).eval (y j) := by
    rw [euclidCoordDerivX_of_sepProd i hφ hF y,
      ← Finset.mul_prod_erase Finset.univ
        (fun j => Function.update φ i (deriv (φ i)) j (y j)) (Finset.mem_univ i),
      Function.update_self, hrest, hφdef, deriv_hermiteP_eval]
  have hidx : (β + Pi.single i 1 : Fin d → ℕ) i = β i + 1 := by simp
  have hleft : hermitePoly (β + Pi.single i 1) y
      = (hermiteP (β i + 1)).eval (y i)
          * ∏ j ∈ Finset.univ.erase i, (hermiteP (β j)).eval (y j) := by
    rw [hermitePoly_eq_mul_erase (β + Pi.single i 1) i y, hidx]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : (β + Pi.single i 1 : Fin d → ℕ) j = β j := by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hne]
  rw [hleft, hderiv, hermitePoly_eq_mul_erase β i y, hermiteP_succ (β i)]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring

/-- **`eq:P08-hermite`.** The identification the source *defines* `H_β` by:

    ∂^β_y e^{−|y|²} = (−1)^{|β|} H_β(y) e^{−|y|²}.

Both sides factorize over coordinates — `e^{−|y|²} = ∏_j e^{−y_j²}` on the `ℓ²`-structured space,
and `iteratedCoordDerivX_sepProd` says the multi-index derivative does too — so this is the
one-variable `iterate_deriv_gaussian` taken to the `d`-th power and reassembled. -/
theorem euclidCoordDerivFamily_gaussian (β : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-‖z‖ ^ 2)) β y
      = (-1 : ℝ) ^ (∑ j, β j) * hermitePoly β y * Real.exp (-‖y‖ ^ 2) := by
  classical
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 = ∑ j, (z j) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hsep : ∀ z : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖z‖ ^ 2) = ∏ j, Real.exp (-(z j) ^ 2) := by
    intro z
    rw [← Real.exp_sum, hnorm z, ← Finset.sum_neg_distrib]
  have hφ : ∀ _j : Fin d, ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-u ^ 2)) := by
    intro _
    exact (Real.contDiff_exp).comp (contDiff_id.pow 2).neg
  rw [euclidCoordDerivFamily_of_sepProd β hφ hsep y]
  have hterm : ∀ j : Fin d, deriv^[β j] (fun u : ℝ => Real.exp (-u ^ 2)) (y j)
      = (-1 : ℝ) ^ (β j) * ((hermiteP (β j)).eval (y j) * Real.exp (-(y j) ^ 2)) := by
    intro j
    rw [iterate_deriv_gaussian (β j)]
    ring
  rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [hermitePoly, hsep y]
  ring

end Hermite
