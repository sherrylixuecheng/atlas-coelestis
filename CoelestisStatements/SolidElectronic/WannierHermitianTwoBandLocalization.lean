import CoelestisStatements.SolidElectronic.WannierCircleSeed
import CoelestisStatements.SolidElectronic.WannierContinuousSeedLocalization
import CoelestisStatements.SolidElectronic.WannierHermitianTwoBandStrip

/-!
# BS-10 · One-dimensional exponential localization for Hermitian two-band models

A trace-one idempotent matrix has a one-dimensional range. Descend its
real-axis family to the unit circle, construct a normalized continuous
seed, and pass its orbital components to the analytic Fourier construction.
For the Hermitian two-band Hamiltonian the gap supplies the strip projector
and its lower-band eigenvalue algebraically. Clipping the imaginary
coordinate gives the global continuous extension required by the Fourier
construction while preserving the projector on the strip.
-/

set_option autoImplicit false
open Set Matrix Filter
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace Coelestis.SolidElectronic

private theorem wannier_matrix_line {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M * M = M) (ht : M.trace = 1) :
    (∃ v : ι → ℂ, M *ᵥ v ≠ 0) ∧
    ∀ v w : ι → ℂ, M *ᵥ v = v → M *ᵥ w = w → v ≠ 0 → ∃ a : ℂ, w = a • v := by
  sorry

theorem wannier_analytic_line_projector_localization {ι : Type*} [Fintype ι]
    (P : ℂ → Matrix ι ι ℂ) (d : ℝ) (hd : 0 < d)
    (hCont : ∀ i j, Continuous (fun z => P z i j))
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hHol : ∀ i j z, |z.im| < d → DifferentiableAt ℂ (fun w => P w i j) z)
    (hIdem : ∀ x : ℝ, P x * P x = P x) (hTrace : ∀ x : ℝ, (P x).trace = 1) :
    ∃ g : ℂ → ι → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, P x *ᵥ g x = g x ∧ ∑ i, ‖g x i‖ ^ 2 = 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := by
  sorry

/-- The isolated lower band of an entire periodic Hermitian two-band family
has a global normalized Bloch gauge with exponentially decaying Fourier coefficients. -/
theorem wannier_hermitian_two_band_exponential (a b : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hpa : Function.Periodic a (2 * Real.pi : ℂ)) (hpb : Function.Periodic b (2 * Real.pi : ℂ))
    (hReal : ∀ x : ℝ, (a x).im = 0)
    (hGap : ∀ x : ℝ, a x ≠ 0 ∨ b x ≠ 0) :
    ∃ g : ℂ → Fin 2 → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, (∑ i, ‖g x i‖ ^ 2) = 1 ∧
        twoBandCentered (a x) (b x) (wannierHermitianReflection b x) *ᵥ g x =
          (-Complex.sqrt (a x ^ 2 + b x * wannierHermitianReflection b x)) • g x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := by
  sorry

end Coelestis.SolidElectronic
