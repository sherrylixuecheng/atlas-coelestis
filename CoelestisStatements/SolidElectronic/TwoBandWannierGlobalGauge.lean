import CoelestisStatements.SolidElectronic.TwoBandGappedProjector
import CoelestisStatements.SolidElectronic.WannierStripOverlap
import CoelestisStatements.SolidElectronic.WannierStripDecay

/-!
# BS-10 · A global complex gauge for a real symmetric two-band model

The two real columns of the lower projector combine with a relative factor
of i. The squared norm of this combination is the trace of the real
projector, so it equals one even if either column vanishes somewhere.
A positive discriminant on the real axis extends to a positive-real-part
strip by compact periodicity. Contour shifting gives exponentially
decaying Wannier coefficients of this gauge. The model assumes entire
periodic entries and real symmetry on the real axis.
-/

set_option autoImplicit false
open Matrix Complex Set
open scoped ComplexOrder

namespace Coelestis.SolidElectronic

/-- A fixed complex linear combination of real-projector columns. -/
noncomputable def twoBandWannierGauge (P : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : ℂ :=
  P i 0 + I * P i 1

/-- Real symmetry and trace one normalize the complex two-column gauge. -/
theorem twoBand_wannier_gauge_unit (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hIdem : P * P = P) (hTrace : P.trace = 1)
    (hSym : ∀ i j, P i j = P j i) (hReal : ∀ i j, (P i j).im = 0) :
    ∑ i, ‖twoBandWannierGauge P i‖ ^ 2 = 1 := by
  sorry

/-- A global unit eigenstate with exponentially localized Wannier coefficients
for entire periodic real symmetric two-band Bloch Hamiltonians. -/
theorem twoBand_wannier_global_exponential (a b : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hpa : Function.Periodic a (2 * Real.pi : ℂ)) (hpb : Function.Periodic b (2 * Real.pi : ℂ))
    (hReal : ∀ x : ℝ, (a x).im = 0 ∧ (b x).im = 0)
    (hGap : ∀ x : ℝ, 0 < (a x ^ 2 + b x * b x).re) :
    let u := fun z => twoBandWannierGauge (twoBandLowerProjector (a z) (b z) (b z))
    (∀ x : ℝ, (∑ i, ‖u x i‖ ^ 2 = 1) ∧
      (twoBandCentered (a x) (b x) (b x)) *ᵥ u x =
        (-Complex.sqrt (a x ^ 2 + b x * b x)) • u x) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
      ‖wannierStripCoeff (fun z => u z i) n‖ ≤ M * Real.exp (-d * |(n : ℝ)|) := by
  sorry

end Coelestis.SolidElectronic
