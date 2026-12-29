import CoelestisStatements.Electromagnetism.SilverMuellerMaxwellCutoff

/-!
# EL-45 · Lorentz reciprocity for radiating fields under the Silver–Müller condition

Two time-harmonic Maxwell solutions (time factor `e^{−iωt}`, real `ω`) share symmetric complex
permittivity and permeability tensors `ε(x)`, `μ(x)` that equal real vacuum values `ε₀ · 1`,
`μ₀ · 1` for `‖x‖ ≥ R₀`. The fields are `C¹` on `ℝ³` and the sources `J₁`, `J₂` have compact
support. Both field pairs satisfy the Silver–Müller radiation condition in the uniform pointwise
form `‖a Eᵢ − b (Hᵢ × x̂)‖ ≤ δ(R)/R` on the shells `R ≤ ‖x‖ ≤ 2R`, with `δ(R) → 0` and positive
real constants `a`, `b` (in vacuum `a = √ε₀`, `b = √μ₀`). Then
`∫ (E₁ · J₂ − E₂ · J₁) = 0`.

Compared with EL-72 (`lorentz_reciprocity_maxwell_of_silver_mueller_decay`), no electric
far-field bound is assumed. It is derived from the radiation condition and the power balance of
the lossless exterior: `Re ∇ · (E × H̄) = 0` where `ε`, `μ` are real multiples of the identity and
`J = 0`, so the cutoff-weighted outgoing power is independent of the radius, and
`a² |E|² ≤ |r|² + 2ab Re x̂ · (E × H̄)` turns this into the shell energy bound
`R⁻¹ ∫_{R ≤ ‖x‖ ≤ 2R} ‖E‖² ≤ C` (the Rellich-type step).

Not covered: the Silver–Müller condition in its integral or `L²` form on spheres, fields that
are only piecewise smooth across material interfaces, lossy exterior media, and the existence of
radiating solutions.

Catalogue id EL-45.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Rellich-type shell energy bound. In a region `‖x‖ ≥ R₀` where a `C¹` time-harmonic field obeys
the source-free Maxwell equations with real scalar constants `ε₀`, `μ₀` and real `ω`, the uniform
pointwise Silver–Müller condition implies `R⁻¹ ∫_{R ≤ ‖x‖ ≤ 2R} ‖E‖² ≤ C` for all large `R`. -/
theorem silverMueller_shell_energy_of_vacuum_exterior
    (ω a b ε₀ μ₀ R₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (E H : R3 → Fin 3 → ℂ) (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H)
    (hFaraday : ∀ x, R₀ ≤ ‖x‖ → phasorCurl E x = (Complex.I * ω) • ((μ₀ : ℂ) • H x))
    (hAmpere : ∀ x, R₀ ≤ ‖x‖ → phasorCurl H x = -(Complex.I * ω) • ((ε₀ : ℂ) • E x))
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hRadiation : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖silverMuellerResidual (a : ℂ) (b : ℂ) E H x‖ ≤ δ R / R) :
    ∃ C : ℝ, ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E x‖ ^ 2 ≤ C := by
  sorry

/-- EL-45 · Lorentz reciprocity for radiating fields. Symmetric media equal to the real vacuum
values outside a ball, `C¹` fields, compactly supported sources and the uniform pointwise
Silver–Müller condition for both solutions give `∫ (E₁ · J₂ − E₂ · J₁) = 0`. -/
theorem lorentz_reciprocity_silver_mueller_vacuum_exterior
    (ω a b ε₀ μ₀ R₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (hVacuum : ∀ x, R₀ ≤ ‖x‖ → ε x = (ε₀ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      μ x = (μ₀ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hFaraday₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hAmpere₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hFaraday₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hAmpere₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hRadiation : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖silverMuellerResidual (a : ℂ) (b : ℂ) E₁ H₁ x‖ ≤ δ R / R ∧
      ‖silverMuellerResidual (a : ℂ) (b : ℂ) E₂ H₂ x‖ ≤ δ R / R) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  sorry

end Coelestis.Electromagnetism
