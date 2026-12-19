import Mathlib

/-!
# CE-10 · Uniqueness of the eigenvalue of a positive first Graetz mode

Theory. The radial Graetz eigenproblem for fully developed Hagen–Poiseuille flow in a
circular tube with uniform wall temperature: `(r R')' = −q r (1 − r²) R` on `(0,1)`,
regular at the axis and with `R(1) = 0`. A mode with `R > 0` on `(0,1)` is the first
(ground) mode. This file proves that at most one value of `q` admits such a positive mode,
so the first eigenvalue `q = λ₀²` is a well-defined real number; together with
`graetz_positive_mode_exists` (CE-10 existence step) it exists uniquely, with `0 < q < 16`.

Setting and assumptions. Dimensionless radius `r ∈ [0,1]`. A positive mode
`IsGraetzPositiveMode q R J` uses exactly the hypotheses produced by
`graetz_positive_mode_exists`: `R` and the flux `J = r R'` are continuous on `ℝ`,
`J(0) = 0` (regularity at the axis), `R(1) = 0` (wall condition), `R > 0` on `(0,1)`,
and on `(0,1)` both `R' = J / r` and `J' = −q r (1 − r²) R` hold. No sign of `q` is assumed.

Statements only (proofs `sorry`); the proofs are in `Coelestis/ChemicalEngineering/GraetzFirstModeUnique.lean`.

Proof sketch. For two positive modes `(q₁, R₁, J₁)` and `(q₂, R₂, J₂)` put
`W = R₁ J₂ − R₂ J₁`. On `(0,1)` the Lagrange identity
`W' = (q₁ − q₂) r (1 − r²) R₁ R₂` holds, because the terms `J₁ J₂ / r` cancel.
`W` is continuous on `[0,1]`, `W(0) = 0` from `J₁(0) = J₂(0) = 0` and `W(1) = 0` from
`R₁(1) = R₂(1) = 0`, so by the fundamental theorem of calculus
`(q₁ − q₂) ∫₀¹ r (1 − r²) R₁ R₂ dr = 0`. The integrand is continuous and positive on
`(0,1)`, so the overlap integral is positive and `q₁ = q₂`.

Catalogue id: CE-10 (uniqueness of the first eigenvalue).

Not covered: simplicity of the eigenvalue in the full Sturm–Liouville sense (uniqueness of
the eigenfunction up to scaling, or among modes of arbitrary sign), the higher modes and
their ordering, completeness of the eigenfunctions, the series solution of the full Graetz
problem in the axial variable, and the limiting Nusselt number.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ChemicalEngineering

/-- A positive first Graetz mode with eigenvalue `q`, profile `R` and flux `J = r R'`,
in exactly the form produced by `graetz_positive_mode_exists`. -/
def IsGraetzPositiveMode (q : ℝ) (R J : ℝ → ℝ) : Prop :=
  Continuous R ∧ Continuous J ∧ J 0 = 0 ∧ R 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * (r * (1 - r ^ 2)) * R r) r

/-- Lagrange identity: for two solutions of the radial Graetz equation on `(0,1)`,
`(R₁ J₂ − R₂ J₁)' = (q₁ − q₂) r (1 − r²) R₁ R₂`. -/
theorem graetz_lagrange_identity (q₁ q₂ r : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (hR₁ : HasDerivAt R₁ (J₁ r / r) r)
    (hJ₁ : HasDerivAt J₁ (-q₁ * (r * (1 - r ^ 2)) * R₁ r) r)
    (hR₂ : HasDerivAt R₂ (J₂ r / r) r)
    (hJ₂ : HasDerivAt J₂ (-q₂ * (r * (1 - r ^ 2)) * R₂ r) r) :
    HasDerivAt (fun x => R₁ x * J₂ x - R₂ x * J₁ x)
      ((q₁ - q₂) * (r * (1 - r ^ 2) * R₁ r * R₂ r)) r := by
  sorry

/-- Integrated Lagrange identity for two Graetz modes:
`(q₁ − q₂) ∫₀¹ r (1 − r²) R₁ R₂ dr = 0`. -/
theorem graetz_mode_lagrange_integral (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    (q₁ - q₂) * ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) * R₁ r * R₂ r = 0 := by
  sorry

/-- The weighted overlap of two positive Graetz modes is positive. -/
theorem graetz_positive_mode_overlap_pos (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    0 < ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) * R₁ r * R₂ r := by
  sorry

/-- Uniqueness of the first Graetz eigenvalue: two positive modes have the same `q`. -/
theorem graetz_first_mode_unique (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    q₁ = q₂ := by
  sorry

/-- The first Graetz eigenvalue is a well-defined real number: exactly one `q` admits a
positive mode, and it lies in `(0, 16)`. -/
theorem graetz_first_eigenvalue_existsUnique :
    ∃! q : ℝ, (∃ R J : ℝ → ℝ, IsGraetzPositiveMode q R J) ∧ 0 < q ∧ q < 16 := by
  sorry

end Coelestis.ChemicalEngineering
