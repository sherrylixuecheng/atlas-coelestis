import Mathlib

/-!
# BS-16 · Spinless time reversal cancels the projector Berry flux

Use the projector trace expression of Brouder et al. (2007), Eq. (4),
with a continuous momentum domain and a fixed finite orbital basis.
The supplied matrix family has differentiable entries and spinless
time reversal acts by entrywise complex conjugation and momentum
inversion. Differentiating this symmetry gives a minus sign in each
of the two tangent factors. Their signs cancel in the commutator,
while taking the imaginary part of the conjugate reverses the
curvature. In two real momentum coordinates the integral over any
inversion-invariant region vanishes. This applies to centered
fundamental cells and to restrictions to the central coordinate
planes of a three-dimensional model.

The finite-matrix trace expression makes sense without assuming
idempotence or Hermiticity. Its interpretation as a Berry flux uses
an orthogonal spectral projector. Constructing that projector from
a continuum Hamiltonian and constructing a global frame are separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate Pointwise

namespace Coelestis.SolidElectronic

/-- An entrywise real directional derivative of an orbital matrix family. -/
noncomputable def wannierProjectorDerivative {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : E → Matrix n n ℂ) (k v : E) : Matrix n n ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun q => P q i j) k v

/-- The imaginary part of the trace of the projector times the derivative commutator. -/
noncomputable def wannierProjectorTraceCurvature {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype n] (P : E → Matrix n n ℂ) (u v k : E) : ℝ :=
  (Matrix.trace (P k * (wannierProjectorDerivative P k u * wannierProjectorDerivative P k v -
    wannierProjectorDerivative P k v * wannierProjectorDerivative P k u))).im

theorem wannier_trace_curvature_time_reversal {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype n] (P : E → Matrix n n ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => P k i j))
    (hTimeReversal : ∀ k i j, P (-k) i j = conj (P k i j)) (u v k : E) :
    wannierProjectorTraceCurvature P u v (-k) = -wannierProjectorTraceCurvature P u v k := by
  sorry

theorem wannier_time_reversal_flux_zero {n : Type*} [Fintype n]
    (P : ℝ × ℝ → Matrix n n ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => P k i j))
    (hTimeReversal : ∀ k i j, P (-k) i j = conj (P k i j))
    (s : Set (ℝ × ℝ)) (hSymmetric : (-s : Set (ℝ × ℝ)) = s) :
    (∫ k in s, wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 := by
  sorry

end Coelestis.SolidElectronic
