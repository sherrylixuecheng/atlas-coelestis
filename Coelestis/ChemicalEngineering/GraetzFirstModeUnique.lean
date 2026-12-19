import Mathlib
import Coelestis.ChemicalEngineering.GraetzModeExistence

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
  have h := (hR₁.mul hJ₂).sub (hR₂.mul hJ₁)
  convert h using 1
  ring

/-- Integrated Lagrange identity for two Graetz modes:
`(q₁ − q₂) ∫₀¹ r (1 − r²) R₁ R₂ dr = 0`. -/
theorem graetz_mode_lagrange_integral (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    (q₁ - q₂) * ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) * R₁ r * R₂ r = 0 := by
  obtain ⟨hR₁c, hJ₁c, hJ₁0, hR₁1, -, hd₁⟩ := h₁
  obtain ⟨hR₂c, hJ₂c, hJ₂0, hR₂1, -, hd₂⟩ := h₂
  have hcont : Continuous fun r : ℝ => (q₁ - q₂) * (r * (1 - r ^ 2) * R₁ r * R₂ r) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
    (f := fun x => R₁ x * J₂ x - R₂ x * J₁ x) zero_le_one
    (by fun_prop)
    (fun r hr => graetz_lagrange_identity q₁ q₂ r R₁ J₁ R₂ J₂
      (hd₁ r hr).1 (hd₁ r hr).2 (hd₂ r hr).1 (hd₂ r hr).2)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hFTC
  rw [hFTC]
  simp [hJ₁0, hJ₂0, hR₁1, hR₂1]

/-- The weighted overlap of two positive Graetz modes is positive. -/
theorem graetz_positive_mode_overlap_pos (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    0 < ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) * R₁ r * R₂ r := by
  obtain ⟨hR₁c, -, -, -, hp₁, -⟩ := h₁
  obtain ⟨hR₂c, -, -, -, hp₂, -⟩ := h₂
  have hcont : Continuous fun r : ℝ => r * (1 - r ^ 2) * R₁ r * R₂ r := by fun_prop
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 1)
    (fun r hr => ?_) zero_lt_one
  have hw : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have := hp₁ r hr
  have := hp₂ r hr
  have := hr.1
  positivity

/-- Uniqueness of the first Graetz eigenvalue: two positive modes have the same `q`. -/
theorem graetz_first_mode_unique (q₁ q₂ : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (h₁ : IsGraetzPositiveMode q₁ R₁ J₁) (h₂ : IsGraetzPositiveMode q₂ R₂ J₂) :
    q₁ = q₂ := by
  have hI := graetz_mode_lagrange_integral q₁ q₂ R₁ J₁ R₂ J₂ h₁ h₂
  have hpos := graetz_positive_mode_overlap_pos q₁ q₂ R₁ J₁ R₂ J₂ h₁ h₂
  rcases mul_eq_zero.1 hI with h | h
  · linarith
  · linarith

/-- The first Graetz eigenvalue is a well-defined real number: exactly one `q` admits a
positive mode, and it lies in `(0, 16)`. -/
theorem graetz_first_eigenvalue_existsUnique :
    ∃! q : ℝ, (∃ R J : ℝ → ℝ, IsGraetzPositiveMode q R J) ∧ 0 < q ∧ q < 16 := by
  obtain ⟨q, R, J, hq, hq16, hRc, hJc, hJ0, hR1, hpos, hd⟩ := graetz_positive_mode_exists
  refine ⟨q, ⟨⟨R, J, hRc, hJc, hJ0, hR1, hpos, hd⟩, hq, hq16⟩, ?_⟩
  rintro q' ⟨⟨R', J', h'⟩, -, -⟩
  exact graetz_first_mode_unique q' q R' J' R J h' ⟨hRc, hJc, hJ0, hR1, hpos, hd⟩

end Coelestis.ChemicalEngineering
