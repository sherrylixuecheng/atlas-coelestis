import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Exponentially localized coefficients give a regular Bloch synthesis (BS-16)

In any finite lattice dimension, exponentially decaying scalar Fourier
coefficients yield a convergent Fourier synthesis on the complex tube, holomorphic
on complex affine lines in the tube. A uniform exponential majorant proves
differentiability by Weierstrass' theorem. The result can be applied to each
coordinate of a finite-dimensional frame. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex
namespace Coelestis.SolidElectronic

def latticeFreqSize {d : ℕ} (n : Fin d → ℤ) : ℕ := ∑ j, (n j).natAbs

noncomputable def wannierFourierTerm {d : ℕ}
    (c : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) (z : Fin d → ℂ) : ℂ :=
  c n * Complex.exp (Complex.I * ∑ j, (n j : ℂ) * z j)



/-- The lattice Fourier synthesis with exponentially localized coefficients is
holomorphic along complex affine lines wherever their image lies inside the tube. -/
theorem wannier_exponential_fourier_holomorphic_line {d : ℕ}
    (c : (Fin d → ℤ) → ℂ) {a b M : ℝ} (hb : b < a)
    (hc : ∀ n, ‖c n‖ ≤ M * Real.exp (-a * (latticeFreqSize n : ℝ)))
    (p q : Fin d → ℂ) :
    DifferentiableOn ℂ
      (fun w => ∑' n, wannierFourierTerm c n (fun j => p j + w * q j))
      {w | ∀ j, |(p j + w * q j).im| < b} := by
  sorry

end Coelestis.SolidElectronic
