import Coelestis.QuantumDynamics.MagnusNegativeRay
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# QD-11 · Complex coupling and the resolvent segment

For finite-dimensional complex Hilbert-space evolution, the existing
real-sphere path-length argument applies to the underlying real
Hilbert space, with the same operator norm. This excludes every
nonpositive real number from the spectrum at complex coupling `z`
when the integrated norm multiplied by `‖z‖` is less than π.
A scalar rescaling then establishes invertibility along the full
affine segment from the identity to the endpoint propagator. The
propagator is supplied as a solution of the initial-value problem.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.QuantumDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex coupling preserves the negative-ray exclusion up to the
factor `‖z‖` in the integrated operator norm. -/
theorem magnus_coupling_spectrum_avoids_nonpositive
    [FiniteDimensional ℂ E] (A P : ℝ → E →L[ℂ] E)
    (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi)
    (r : ℝ) (hr : r ≤ 0) :
    (r : ℂ) ∉ spectrum ℂ (P T) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hAr : ContinuousOn (fun t => restrict (z • A t)) (Icc 0 T) :=
    restrict.continuous.comp_continuousOn (hA.const_smul z)
  have hPr (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u => restrict (P u))
        ((restrict (z • A t)).comp (restrict (P t))) t :=
    restrict.hasFDerivAt.comp_hasDerivAt t (hP t ht)
  have hIdr : restrict (P 0) = ContinuousLinearMap.id ℝ E := by
    rw [hId]
    ext x
    rfl
  have hπr : (∫ t in 0..T, ‖restrict (z • A t)‖) < Real.pi := by
    simpa only [restrict, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
      norm_smul, intervalIntegral.integral_const_mul] using hπ
  intro hSpec
  rw [ContinuousLinearMap.spectrum_eq] at hSpec
  obtain ⟨x, hx⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hSpec).exists_hasEigenvector
  have hEigen : P T x = r • x := hx.apply_eq_smul
  exact magnus_linear_evolution_no_nonpositive_eigenvalue
    (fun t => restrict (z • A t)) (fun t => restrict (P t))
    T hT hAr hPr hIdr hπr x hx.2 r hr hEigen

/-- An operator with spectrum off the nonpositive real axis has an
invertible identity-to-operator segment, including its two endpoints. -/
theorem magnus_resolvent_segment_isUnit (U : E →L[ℂ] E)
    (hSpectrum : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ U)
    (s : ℝ) (hs : s ∈ Icc 0 1) :
    IsUnit (1 + (s : ℂ) • (U - 1)) := by
  rcases eq_or_lt_of_le hs.1 with hZero | hPos
  · simp [← hZero]
  · let r : ℝ := (s - 1) / s
    have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) hs.1
    have hUnit : IsUnit (U - (r : ℂ) • 1) := by
      have h := (spectrum.notMem_iff.mp (hSpectrum r hr)).neg
      simpa only [neg_sub, Algebra.algebraMap_eq_smul_one] using h
    let sUnit : ℂˣ := Units.mk0 (s : ℂ) (Complex.ofReal_ne_zero.mpr hPos.ne')
    have hScaled : IsUnit ((s : ℂ) • (U - (r : ℂ) • 1)) :=
      hUnit.smul sUnit
    have hScalar : (s : ℂ) * (r : ℂ) = (s : ℂ) - 1 := by
      have hReal : s * r = s - 1 := by
        dsimp [r]
        field_simp
      exact_mod_cast hReal
    convert hScaled using 1
    rw [smul_sub, smul_sub, smul_smul, hScalar, sub_smul, one_smul]
    abel

end Coelestis.QuantumDynamics
