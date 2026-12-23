import CoelestisStatements.Electromagnetism.Reciprocity
import CoelestisStatements.Electromagnetism.SilverMuellerCutoffReciprocity

/-!
# EL-72 (scoped result for EL-45) · Maxwell reciprocity with a Silver–Müller residual and electric far-field bound

Two time-harmonic Maxwell solutions have the same symmetric complex permittivity and
permeability tensors, continuously differentiable fields, and compactly supported sources.
In the vacuum interpretation of the radiation residual, the positive coefficients are
`a = √ε₀` and `b = √μ₀`. Both fields obey a uniform electric `O(1/R)` estimate on
`R ≤ ‖x‖ ≤ 2R`, and the Silver–Müller residual is `o(1/R)` on those shells.

The local Maxwell identity supplies the divergence in the cutoff theorem. The shell
volume is `O(R^3)`, so the electric estimate bounds the scaled shell energy. The
electric decay estimate is an explicit hypothesis.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Lorentz reciprocity from the time-harmonic Maxwell equations and specified
far-field estimates, using a smooth radial cutoff. -/
theorem lorentz_reciprocity_maxwell_of_silver_mueller_decay
    (ω a b : ℝ) (_ha : 0 < a) (hb : 0 < b)
    (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hFaraday₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hAmpere₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hFaraday₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hAmpere₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (A : ℝ) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hElectric : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖E₁ x‖ ≤ A / R ∧ ‖E₂ x‖ ≤ A / R)
    (hRadiation : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖silverMuellerResidual a b E₁ H₁ x‖ ≤ δ R / R ∧
      ‖silverMuellerResidual a b E₂ H₂ x‖ ≤ δ R / R) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  sorry

end Coelestis.Electromagnetism
