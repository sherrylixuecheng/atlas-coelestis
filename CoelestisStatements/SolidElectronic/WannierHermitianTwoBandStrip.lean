import CoelestisStatements.SolidElectronic.TwoBandGappedProjector
import CoelestisStatements.SolidElectronic.WannierStripOverlap

/-!
# BS-10 · A uniform lower-band projector from a Hermitian two-band gap

The lower off-diagonal coefficient is obtained from the upper coefficient
by conjugating at reflected momentum. A nonzero real-axis discriminant
is equivalent to a nonzero centered Hamiltonian there. Compact
periodicity extends its positive real part to a uniform complex strip,
on which the explicit projector is holomorphic, periodic, idempotent
and has rank one as witnessed by its trace. The section of its image
and the extension to more than two bands are separate steps.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix ComplexConjugate

namespace Coelestis.SolidElectronic

/-- Schwarz reflection of the upper off-diagonal entry. -/
def wannierHermitianReflection (b : ℂ → ℂ) (z : ℂ) : ℂ := conj (b (conj z))

theorem wannier_hermitian_discriminant_re (a b : ℂ → ℂ) (x : ℝ)
    (ha : (a x).im = 0) :
    (a x ^ 2 + b x * wannierHermitianReflection b x).re =
      (a x).re ^ 2 + ‖b x‖ ^ 2 := by sorry

theorem wannier_hermitian_two_band_strip (a b : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hpa : Function.Periodic a (2 * Real.pi : ℂ))
    (hpb : Function.Periodic b (2 * Real.pi : ℂ))
    (hReal : ∀ x : ℝ, (a x).im = 0)
    (hGap : ∀ x : ℝ, a x ≠ 0 ∨ b x ≠ 0) :
    let c := wannierHermitianReflection b
    let P := fun z => twoBandLowerProjector (a z) (b z) (c z)
    Function.Periodic P (2 * Real.pi : ℂ) ∧
      ∃ d : ℝ, 0 < d ∧
        ∀ z : ℂ, |z.im| ≤ d →
          P z * P z = P z ∧ (P z).trace = 1 ∧
          twoBandCentered (a z) (b z) (c z) * P z =
            (-Complex.sqrt (a z ^ 2 + b z * c z)) • P z ∧
          (∀ i j, DifferentiableAt ℂ (fun w => P w i j) z) := by sorry

end Coelestis.SolidElectronic
