import Hilbert6.Spectral.Unbounded.Integral
import Mathlib.Tactic

/-!
# QF-09 · Dense vacuum-polynomial test for the joint spectrum condition

Given a joint translation projection-valued measure, it suffices to test
the scalar spectral measure of each vacuum-polynomial vector on the complement
of the closed forward cone. If those vectors have dense linear span, the
forbidden spectral projection vanishes on the reconstructed Hilbert space.
The proof uses positivity and idempotence through the norm formula for the
diagonal measures. Construction of the joint PVM from the translation group
and deduction of the diagonal tests from the distributional spectrum axiom
are separate.
-/

set_option autoImplicit false

open MeasureTheory Hilbert6.Spectral Hilbert6.Spectral.Unbounded Set

namespace Coelestis.QuantumFieldTheory

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Diagonal measures on a dense generating family detect the whole forbidden projection. -/
theorem wightman_spectral_projection_iff (P : ProjectionValuedMeasure X H)
    (vectors : Set H) (hDense : Dense (Submodule.span ℂ vectors : Set H))
    (E : Set X) (hE : MeasurableSet E) :
    P E = 0 ↔ ∀ v ∈ vectors, (P.assoc v) E = 0 := by
  sorry

/-- In energy-momentum coordinates, the forbidden joint spectrum is measurable,
and scalar support of the generating vectors gives the Hilbert-space cone condition. -/
theorem wightman_forward_cone_iff
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (P : ProjectionValuedMeasure (ℝ × E) H)
    (vectors : Set H) (hDense : Dense (Submodule.span ℂ vectors : Set H)) :
    P ({p : ℝ × E | ‖p.2‖ ≤ p.1}ᶜ) = 0 ↔
      ∀ v ∈ vectors, (P.assoc v) ({p : ℝ × E | ‖p.2‖ ≤ p.1}ᶜ) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
