import Mathlib

/-!
# BS-15 · Spinless time reversal cancels the projector Berry flux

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
  classical
  let C := Complex.conjAe.toRingHom.mapMatrix (m := n)
  have hP : P (-k) = C (P k) := by
    ext i j
    exact hTimeReversal k i j
  have hD (w : E) :
      wannierProjectorDerivative P (-k) w = -C (wannierProjectorDerivative P k w) := by
    ext i j
    let f : E → ℂ := fun q => P q i j
    have hNeg := ((hDiff i j (-k)).hasFDerivAt).comp k (hasFDerivAt_id k).neg
    have hConj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp k
      (hDiff i j k).hasFDerivAt
    have hFun : (fun q => f (-q)) = (fun q => conj (f q)) :=
      funext fun q => hTimeReversal q i j
    have hEqual := congrArg (fun g : E → ℂ => fderiv ℝ g k w) hFun
    have hTangent : fderiv ℝ f (-k) (-w) = conj (fderiv ℝ f k w) := by
      calc
        _ = fderiv ℝ (fun q => f (-q)) k w :=
          congrArg (fun L : E →L[ℝ] ℂ => L w) hNeg.fderiv.symm
        _ = fderiv ℝ (fun q => conj (f q)) k w := hEqual
        _ = _ := congrArg (fun L : E →L[ℝ] ℂ => L w) hConj.fderiv
    rw [map_neg] at hTangent
    change fderiv ℝ f (-k) w = -conj (fderiv ℝ f k w)
    exact neg_eq_iff_eq_neg.mp hTangent
  simp only [wannierProjectorTraceCurvature, hP, hD, neg_mul_neg,
    ← map_mul C, ← map_sub C]
  simp only [C, RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
    ← map_sum]
  exact Complex.conj_im _

theorem wannier_time_reversal_flux_zero {n : Type*} [Fintype n]
    (P : ℝ × ℝ → Matrix n n ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => P k i j))
    (hTimeReversal : ∀ k i j, P (-k) i j = conj (P k i j))
    (s : Set (ℝ × ℝ)) (hSymmetric : (-s : Set (ℝ × ℝ)) = s) :
    (∫ k in s, wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 := by
  let f := wannierProjectorTraceCurvature P (1, 0) (0, 1)
  have hset : (-1 : ℝ) • s = s := by
    rw [Set.neg_smul_set, one_smul, hSymmetric]
  have hChange := Measure.setIntegral_comp_smul (volume : Measure (ℝ × ℝ))
    f s (R := -1) (by norm_num)
  rw [hset] at hChange
  have hEq : (∫ k in s, f (-k)) = ∫ k in s, f k := by
    simpa [abs_pow] using hChange
  simp_rw [show ∀ k, f (-k) = -f k from
    wannier_trace_curvature_time_reversal P hDiff hTimeReversal (1, 0) (0, 1)] at hEq
  rw [integral_neg] at hEq
  change (∫ k in s, f k) = 0
  linarith

end Coelestis.SolidElectronic
