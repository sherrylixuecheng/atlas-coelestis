import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MK-29 · Cahn–Hilliard energy dissipation on a bounded interval

For constant mobility, the constitutive law and mass equation read
`μ = W'(u) - uₓₓ` and `uₜ = μₓₓ`. At one time, the derivative of the
energy density is the spatial derivative of `uₓ uₜ + μ μₓ` minus
`μₓ²`. Prescribing equal fluxes at the two ends gives global dissipation.
Identifying this spatial integral with the time derivative of total
energy and proving spatial interpolation are separate steps.

Catalogue id: MK-29 (MK-29.1 `cahnHilliard_interval_energy_rate`, MK-29.2
`cahnHilliard_energy_flux_derivative`), a scoped step toward MK-15. All fields
are supplied real functions of `x`; their link to one profile `u(x, t)` is not
part of the statement.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open MeasureTheory Set Filter
open scoped Topology

/-- The local flux identity from the constitutive law and the
constant-mobility Cahn–Hilliard mass equation in one space dimension. -/
theorem cahnHilliard_energy_flux_derivative
    (W' uₓ uₜ μ μₓ : ℝ → ℝ) (x Uxx Utx : ℝ)
    (hUx : HasDerivAt uₓ Uxx x) (hUt : HasDerivAt uₜ Utx x)
    (hμ : HasDerivAt μ (μₓ x) x) (hμx : HasDerivAt μₓ (uₜ x) x)
    (hConstitutive : μ x = W' x - Uxx) :
    HasDerivAt (fun y => uₓ y * uₜ y + μ y * μₓ y)
      (uₓ x * Utx + W' x * uₜ x + (μₓ x) ^ 2) x := by
  apply ((hUx.fun_mul hUt).fun_add (hμ.fun_mul hμx)).congr_deriv
  rw [hConstitutive]
  ring

/-- Spatially integrated dissipation rate under periodic or zero-flux boundary conditions. -/
theorem cahnHilliard_interval_energy_rate
    (W' uₓ uₜ μ μₓ uₓₓ uₓₜ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hReg : ∀ x ∈ Icc a b, HasDerivAt uₓ (uₓₓ x) x ∧
      HasDerivAt uₜ (uₓₜ x) x ∧ HasDerivAt μ (μₓ x) x ∧ HasDerivAt μₓ (uₜ x) x)
    (hConstitutive : ∀ x ∈ Icc a b, μ x = W' x - uₓₓ x)
    (hIntegrable : IntervalIntegrable (fun x => uₓ x * uₓₜ x + W' x * uₜ x) volume a b)
    (hSquare : IntervalIntegrable (fun x => (μₓ x) ^ 2) volume a b)
    (hBoundary : uₓ b * uₜ b + μ b * μₓ b = uₓ a * uₜ a + μ a * μₓ a) :
    (∫ x in a..b, uₓ x * uₓₜ x + W' x * uₜ x) = -(∫ x in a..b, (μₓ x) ^ 2) := by
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => uₓ x * uₜ x + μ x * μₓ x)
    (f' := fun x => uₓ x * uₓₜ x + W' x * uₜ x + (μₓ x) ^ 2)
    (a := a) (b := b) (fun x hx => by
      rw [uIcc_of_le hab] at hx
      obtain ⟨hUx, hUt, hμ, hμx⟩ := hReg x hx
      exact cahnHilliard_energy_flux_derivative W' uₓ uₜ μ μₓ x (uₓₓ x) (uₓₜ x)
        hUx hUt hμ hμx (hConstitutive x hx)) (hIntegrable.add hSquare)
  rw [intervalIntegral.integral_add hIntegrable hSquare, hBoundary, sub_self] at hIntegral
  linarith

end Coelestis.Microstructure
