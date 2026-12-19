import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import LandauDamping.Base.FieldTrace.FiberSobolev.KernelBounds

/-!
# The Hermite polynomials of `e^{−|y|²}` and the constants `κ_β`

The polynomial layer under `lem:P08-sigma-deriv`. That lemma bounds every `η`-derivative of the
Gaussian regularizer symbol `σ_ε(k,η) = e^{−ε²⟨k,η⟩²}` by `Σ^{(|β|)}⟨k,η⟩^{−|β|}` with a constant
that **does not depend on `ε`**; the proof runs through the Hermite polynomials of the
multi-dimensional Gaussian `e^{−|y|²}`, and the finite constants

`κ_β = sup_y |H_β(y)|·e^{−|y|²/2}`   (`eq:P08-Sigma`)

are what make the bound uniform. This module builds `H_β` and `κ_β`. Nothing here mentions the
regularizer, a field, a density or a Gevrey radius: it is one-variable and product-of-one-variable
polynomial analysis, which is why it sits in the P04 `FieldTrace` layer beside `SymbolBound.lean`
rather than in the P08 packet that first needed it (register entry `PROM-P08-sigmaderiv`).

## The multi-index Hermite polynomial factorizes

`e^{−|y|²} = ∏_j e^{−y_j²}` on the `ℓ²`-structured space, so the multi-index Hermite polynomial is
the product of one-dimensional ones:

`H_β(y) = ∏_j h_{β_j}(y_j)`,  `h_0 = 1`,  `h_{n+1} = 2X·h_n − h_n'`.

The tex's recursion (`eq:P08-hermite`) is the `d = 1` case of this, and taking the product as the
*definition* rather than the recursion is what makes `κ_β` finite in one line: the sup factorizes
too, `κ_β = ∏_j κ^{1d}_{β_j}`, and each factor is the boundedness of `|polynomial|·e^{−u²/2}`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-hermite`, `eq:P08-Sigma`
(the `κ_β` clause, including `κ_0 = 1`).
-/

namespace Hermite

open CylinderFourier

variable {d : ℕ}

/-! ## The one-dimensional Hermite polynomials -/

/-- **`eq:P08-hermite` in one variable.** The physicists' Hermite polynomials, by the source's own
recursion `h_0 = 1`, `h_{n+1}(u) = 2u·h_n(u) − h_n'(u)`.

Carried as a `Polynomial ℝ` rather than a function, so that the derivative in the recursion is the
algebraic `Polynomial.derivative` and no differentiability side condition is ever needed. -/
noncomputable def hermiteP : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => 2 * Polynomial.X * hermiteP n - Polynomial.derivative (hermiteP n)

@[simp]
theorem hermiteP_zero : hermiteP 0 = 1 := rfl

theorem hermiteP_succ (n : ℕ) :
    hermiteP (n + 1) = 2 * Polynomial.X * hermiteP n - Polynomial.derivative (hermiteP n) := rfl

/-! ## The multi-index Hermite polynomial -/

/-- **`eq:P08-hermite`.** The multi-index Hermite polynomial of the Gaussian `e^{−|y|²}` on the
`ℓ²`-structured frequency space, as the product of the one-dimensional ones over the coordinates.

This is the same object the tex defines by `H_β = (−1)^{|β|}e^{|y|²}∂^β e^{−|y|²}`: the Gaussian
factorizes over coordinates, so its multi-index derivative does too. -/
noncomputable def hermitePoly (β : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j, (hermiteP (β j)).eval (y j)

@[simp]
theorem hermitePoly_zero (y : EuclideanSpace ℝ (Fin d)) :
    hermitePoly (fun _ => 0) y = 1 := by
  simp [hermitePoly]

/-! ## `κ_β < ∞`: the sup of `|H_β|·e^{−|y|²/2}` -/

/-- **Boundedness of `|p(u)|·e^{−u²/2}` for a polynomial `p`.**

The scalar engine behind `κ_β < ∞`. Route: expand `p.eval` over its coefficient range, dominate by
`∑ᵢ |pᵢ|·|u|ⁱ`, and apply the repository's `FieldTrace.exists_sup_abs_pow_mul_gaussian` at rate
`b = 1/2` term by term. The constant is `∑ᵢ |pᵢ|·Mᵢ`, bound **before** `u`. -/
theorem exists_sup_abs_polyEval_mul_gaussian (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |p.eval u| * Real.exp (-(1 / 2) * u ^ 2) ≤ C := by
  classical
  choose M hM using fun i : ℕ =>
    FieldTrace.exists_sup_abs_pow_mul_gaussian (b := (1 / 2 : ℝ)) (by norm_num) i
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * max (M i) 0, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (le_max_right _ _)
  · intro u
    have hexp : (0 : ℝ) ≤ Real.exp (-(1 / 2) * u ^ 2) := (Real.exp_pos _).le
    have hsplit : p.eval u = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u ^ i :=
      Polynomial.eval_eq_sum_range (p := p) (x := u)
    have habs : |p.eval u| ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * |u| ^ i := by
      rw [hsplit]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
    calc |p.eval u| * Real.exp (-(1 / 2) * u ^ 2)
        ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * |u| ^ i)
            * Real.exp (-(1 / 2) * u ^ 2) := mul_le_mul_of_nonneg_right habs hexp
      _ = ∑ i ∈ Finset.range (p.natDegree + 1),
            |p.coeff i| * (|u| ^ i * Real.exp (-(1 / 2) * u ^ 2)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * max (M i) 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left ((hM i u).trans (le_max_left _ _)) (abs_nonneg _)

/-- **`eq:P08-Sigma`, the `κ_β < ∞` clause.** For every multi-index `β` there is a finite constant
dominating `|H_β(y)|·e^{−|y|²/2}` for **every** `y` — the constant bound outside the quantifier over
`y`, per the uniform-by-type rule.

Both sides factorize over coordinates: `|y|² = ∑_j y_j²` on the `ℓ²`-structured space, so
`|H_β(y)|·e^{−|y|²/2} = ∏_j (|h_{β_j}(y_j)|·e^{−y_j²/2})`, and each factor is bounded by
`exists_sup_abs_polyEval_mul_gaussian`. -/
theorem exists_hermiteSup (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin d),
      |hermitePoly β y| * Real.exp (-‖y‖ ^ 2 / 2) ≤ C := by
  classical
  choose C hC0 hC using fun j : Fin d => exists_sup_abs_polyEval_mul_gaussian (hermiteP (β j))
  refine ⟨∏ j, C j, Finset.prod_nonneg fun j _ => hC0 j, fun y => ?_⟩
  have hnorm : ‖y‖ ^ 2 = ∑ j, (y j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hexp : Real.exp (-‖y‖ ^ 2 / 2) = ∏ j, Real.exp (-(1 / 2) * (y j) ^ 2) := by
    have hsum : ∑ j, (-(1 / 2 : ℝ) * (y j) ^ 2) = -‖y‖ ^ 2 / 2 := by
      rw [← Finset.mul_sum, ← hnorm]
      ring
    rw [← Real.exp_sum, hsum]
  have hfac : |hermitePoly β y| * Real.exp (-‖y‖ ^ 2 / 2)
      = ∏ j, (|(hermiteP (β j)).eval (y j)| * Real.exp (-(1 / 2) * (y j) ^ 2)) := by
    rw [hermitePoly, hexp, Finset.abs_prod, ← Finset.prod_mul_distrib]
  rw [hfac]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => hC j (y j))
  exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

/-- **`eq:P08-Sigma`, the constant `κ_β`.** The supremum of `|H_β(y)|·e^{−|y|²/2}` over the whole
frequency space. Depends only on `β` (hence only on `d` and `β`) — **never on `ε`**, which is the
entire content of `rem:P08-P04-gap`. -/
noncomputable def hermiteSupConst (β : Fin d → ℕ) : ℝ :=
  ⨆ y : EuclideanSpace ℝ (Fin d), |hermitePoly β y| * Real.exp (-‖y‖ ^ 2 / 2)

/-- **`κ_β` dominates, pointwise.** The `BddAbove` side condition of the `⨆` is supplied *inside*
this lemma from `exists_hermiteSup`, never left to the caller — a `⨆` over `ℝ` of an unbounded
family is junk (`0`), so a statement that assumed boundedness would be vacuous exactly where it
matters. -/
theorem abs_hermitePoly_mul_gaussian_le (β : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    |hermitePoly β y| * Real.exp (-‖y‖ ^ 2 / 2) ≤ hermiteSupConst β := by
  obtain ⟨C, _, hC⟩ := exists_hermiteSup β
  exact le_ciSup (f := fun z : EuclideanSpace ℝ (Fin d) =>
    |hermitePoly β z| * Real.exp (-‖z‖ ^ 2 / 2)) ⟨C, fun _ ⟨z, hz⟩ => hz ▸ hC z⟩ y

/-- `κ_β ≥ 0`: the family is nonnegative and bounded above, so its supremum is. -/
theorem hermiteSupConst_nonneg (β : Fin d → ℕ) : 0 ≤ hermiteSupConst (d := d) β := by
  refine le_trans ?_ (abs_hermitePoly_mul_gaussian_le β 0)
  positivity

/-- `κ_0 = 1`: at `β = 0` the Hermite polynomial is `1`, so the sup of `e^{−|y|²/2}` is attained at
`y = 0`. -/
theorem hermiteSupConst_zero (d : ℕ) : hermiteSupConst (d := d) (fun _ => 0) = 1 := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun y => ?_
    rw [hermitePoly_zero]
    calc |(1 : ℝ)| * Real.exp (-‖y‖ ^ 2 / 2) = Real.exp (-‖y‖ ^ 2 / 2) := by rw [abs_one, one_mul]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖y‖; linarith)
  · have h := abs_hermitePoly_mul_gaussian_le (d := d) (fun _ => 0) 0
    rw [hermitePoly_zero] at h
    simpa using h

end Hermite
