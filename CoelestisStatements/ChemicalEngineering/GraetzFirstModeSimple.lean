import Mathlib
import CoelestisStatements.ChemicalEngineering.GraetzFirstModeUnique

/-!
# CE-10 · Simplicity of the positive first Graetz mode

Theory. The radial Graetz eigenproblem for fully developed Hagen–Poiseuille flow in a
circular tube with uniform wall temperature: `(r R')' = −q r (1 − r²) R` on `(0,1)`,
regular at the axis and with `R(1) = 0`. `graetz_first_mode_unique` (CE-17) shows that at
most one `q` admits a mode with `R > 0` on `(0,1)`. This file adds that the positive mode
itself is unique up to a positive factor: any two positive modes `(q₁, R₁, J₁)` and
`(q₂, R₂, J₂)` satisfy `q₁ = q₂` and `R₂ = c R₁`, `J₂ = c J₁` on `[0,1]` for one `c > 0`.
Conversely a positive multiple of a positive mode is again a positive mode.

Setting and assumptions. Dimensionless radius `r ∈ [0,1]`. A positive mode is
`IsGraetzPositiveMode q R J` from CE-17: `R` and the flux `J = r R'` are continuous on `ℝ`,
`J(0) = 0`, `R(1) = 0`, `R > 0` on `(0,1)`, and on `(0,1)` both `R' = J / r` and
`J' = −q r (1 − r²) R`. The proportionality is claimed on the closed interval `[0,1]` only;
outside it the functions are unconstrained.

Proof sketch. With equal `q` the Lagrange identity gives `W = R₁ J₂ − R₂ J₁` zero
derivative on `(0,1)`; `W` is continuous and `W(1) = 0`, so by the mean value theorem
`W ≡ 0` on `[0,1]`. On `(0,1)`, `(R₂ / R₁)' = (R₁ R₂' − R₂ R₁') / R₁² = W / (r R₁²) = 0`,
so `R₂ / R₁` equals a constant `c`, positive because both profiles are. Differentiating
`R₂ = c R₁` on the open interval gives `J₂ / r = c J₁ / r`, hence `J₂ = c J₁` on `(0,1)`.
Both identities extend to `[0,1]` by continuity, since `[0,1]` is the closure of `(0,1)`.
For different `q`, CE-17 first equalizes the eigenvalues.

Statements only (proofs `sorry`); the proofs are in `Coelestis/ChemicalEngineering/GraetzFirstModeSimple.lean`.

Catalogue ids: CE-10 (Graetz problem), extending CE-17 (uniqueness of the first eigenvalue).

Not covered: modes of arbitrary sign (simplicity in the full Sturm–Liouville sense), the
higher modes and their ordering, completeness of the eigenfunctions, the series solution of
the full Graetz problem in the axial variable, and the limiting Nusselt number.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ChemicalEngineering

/-- A positive multiple of a positive Graetz mode is again a positive Graetz mode. -/
theorem graetz_positive_mode_smul (q c : ℝ) (R J : ℝ → ℝ) (hc : 0 < c)
    (h : IsGraetzPositiveMode q R J) :
    IsGraetzPositiveMode q (fun r => c * R r) (fun r => c * J r) := by
  sorry

/-- Wronskian identity for two positive modes with the same eigenvalue:
`R₁ J₂ − R₂ J₁ = 0` on `[0,1]`. -/
theorem graetz_positive_mode_wronskian_zero (q : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q R₁ J₁) (h₂ : IsGraetzPositiveMode q R₂ J₂) :
    ∀ r ∈ Icc (0 : ℝ) 1, R₁ r * J₂ r - R₂ r * J₁ r = 0 := by
  sorry

/-- Simplicity of the positive first Graetz mode at a fixed eigenvalue: two positive
modes with the same `q` are proportional on `[0,1]` with a positive constant, both in
the profile and in the flux. -/
theorem graetz_first_mode_simple_of_eq (q : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q R₁ J₁) (h₂ : IsGraetzPositiveMode q R₂ J₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0 : ℝ) 1, R₂ r = c * R₁ r ∧ J₂ r = c * J₁ r := by
  sorry

/-- Simplicity of the positive first Graetz mode: any two positive modes, a priori with
different eigenvalues, have the same eigenvalue and are positive multiples of each other
on `[0,1]`, in the profile and in the flux. -/
theorem graetz_first_mode_simple (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    q₁ = q₂ ∧ ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0 : ℝ) 1, R₂ r = c * R₁ r ∧ J₂ r = c * J₁ r := by
  sorry

end Coelestis.ChemicalEngineering
