import Mathlib

/-!
# QF-11 · Massless spectral atom from the current Ward condition

At the scalar mass-square spectral level, conservation of a covariant
current gives zero mass-weighted cross spectral measure. This implies
the cross spectral density vanishes almost everywhere away from the
massless shell, even when the density is complex. A nonzero
symmetry-breaking Ward pairing therefore forces a positive underlying
massless atom with nonzero cross weight. The spectral representation
of the current–order-parameter correlator and derivation of the Ward
pairing from a broken symmetry are supplied rather than constructed.
-/

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped NNReal

namespace Coelestis.QuantumFieldTheory

/-- A vanishing mass-weighted Ward spectral measure leaves only the zero-mass
component of the cross spectral density. -/
theorem goldstone_ward_support
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (w : ℝ≥0 → ℂ)
    (hWeighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * w s) μ)
    (hWard : ∀ A : Set ℝ≥0, MeasurableSet A → (∫ s in A, ((s : ℝ) : ℂ) * w s ∂μ) = 0) :
    w =ᵐ[μ] ({0} : Set ℝ≥0).indicator w := by
  have hAE := hWeighted.ae_eq_zero_of_forall_setIntegral_eq_zero
    (fun A hA _ => hWard A hA)
  filter_upwards [hAE] with s hs
  by_cases h : s = 0
  · subst s
    simp
  · have hcast : ((s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by exact_mod_cast h)
    have hw : w s = 0 := (mul_eq_zero.mp hs).resolve_left hcast
    simp [h, hw]

/-- A spectral test kernel only samples the massless atomic weight. -/
theorem goldstone_ward_massless_integral
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (w f : ℝ≥0 → ℂ)
    (hWeighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * w s) μ)
    (hWard : ∀ A : Set ℝ≥0, MeasurableSet A → (∫ s in A, ((s : ℝ) : ℂ) * w s ∂μ) = 0) :
    (∫ s, f s * w s ∂μ) = μ.real {0} • (f 0 * w 0) := by
  have hSupport := goldstone_ward_support μ w hWeighted hWard
  have hEq : (fun s => f s * w s) =ᵐ[μ] ({0} : Set ℝ≥0).indicator (fun s => f s * w s) := by
    filter_upwards [hSupport] with s hs
    by_cases h : s = 0
    · simp [h]
    · have hw : w s = 0 := by simpa [h] using hs
      simp [h, hw]
  rw [integral_congr_ae hEq, integral_indicator (measurableSet_singleton (0 : ℝ≥0)),
    Measure.restrict_singleton, integral_smul_measure, integral_dirac, measureReal_def]

/-- A nonzero order-parameter Ward pairing forces a massless atom. -/
theorem goldstone_massless_atom_of_nonzero_pairing
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (w : ℝ≥0 → ℂ)
    (hWeighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * w s) μ)
    (hWard : ∀ A : Set ℝ≥0, MeasurableSet A → (∫ s in A, ((s : ℝ) : ℂ) * w s ∂μ) = 0)
    (hBroken : (∫ s, w s ∂μ) ≠ 0) :
    0 < μ {0} ∧ w 0 ≠ 0 := by
  have h := goldstone_ward_massless_integral μ w (fun _ => 1) hWeighted hWard
  simp only [one_mul] at h
  rw [h] at hBroken
  refine ⟨pos_iff_ne_zero.mpr ?_, fun hz => hBroken (by simp [hz])⟩
  intro hz
  exact hBroken (by simp [measureReal_def, hz])

theorem goldstone_massless_weight_nonzero
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (w : ℝ≥0 → ℂ)
    (hWeighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * w s) μ)
    (hWard : ∀ A : Set ℝ≥0, MeasurableSet A → (∫ s in A, ((s : ℝ) : ℂ) * w s ∂μ) = 0)
    (hBroken : (∫ s, w s ∂μ) ≠ 0) : w 0 ≠ 0 :=
  (goldstone_massless_atom_of_nonzero_pairing μ w hWeighted hWard hBroken).2

end Coelestis.QuantumFieldTheory
