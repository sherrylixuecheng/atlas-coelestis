import CoelestisStatements.Plasma.LorentzianWidthMismatch
import CoelestisStatements.Plasma.LorentzianVelocityScattering

/-!
# Exponential velocity scattering for the two-width Lorentzian mode (PL-108)

The positive equilibrium width and the positive initial velocity width
give two positive exponential rates for a nonzero spatial Fourier mode.
The exact linear density is bounded by an exponential at the smaller
rate and hence is integrable in forward time. Duhamel reconstruction
identifies the actual self-consistent mode with the mode used in the
velocity L¹ scattering estimate. The construction is linear and uses
one spatial Fourier mode.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Coelestis.Elasticity
open scoped Topology

namespace Coelestis.Plasma

/-- The smaller of the two streaming rates controls the exact density envelope. -/
theorem lorentzian_width_response_exp_bound (a b ω : ℝ) (C : ℂ)
    (hω : ω ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖lorentzianWidthResponse a b ω C t‖ ≤ 2 * ‖C‖ * Real.exp (-(min a b) * t) := by
  sorry

/-- An actual self-consistent two-width Lorentzian mode scatters in velocity
L¹ with exponential error at rate min(w|k|, w₀|k|). -/
theorem lorentzian_kinetic_width_scattering (w w₀ k ω : ℝ) (C : ℂ)
    (hw : 0 < w) (hw₀ : 0 < w₀) (hk : k ≠ 0) (hω : ω ≠ 0) :
    let f₀ := fun v : ℝ => pnLorentzianSlope w₀ v * C
    let a := w * |k|
    let b := w₀ * |k|
    let ρ := lorentzianWidthResponse a b ω C
    let fLimit := lorentzianScatteringProfile f₀ ρ w k ω
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = f₀ v) ∧
      (∀ v s : ℝ, 0 ≤ s → HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
          lorentzianEquilibriumDerivative w v - (Complex.I * k * (v : ℂ)) * f s v) s) ∧
      (∀ t : ℝ, 0 ≤ t → (∫ v : ℝ, f t v) = ρ t) ∧ Integrable fLimit ∧
      let E := fun (t v : ℝ) => Complex.exp (Complex.I * k * t * v) * f t v - fLimit v
      (∀ t : ℝ, 0 ≤ t → Integrable (E t) ∧
        (∫ v : ℝ, ‖E t v‖) ≤
          (2 * ‖C‖ * Real.exp (-(min a b) * t) / min a b) *
            (∫ v : ℝ, ‖(-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v‖)) ∧
      Tendsto (fun t => ∫ v : ℝ, ‖E t v‖) atTop (𝓝 0) := by
  sorry

end Coelestis.Plasma
