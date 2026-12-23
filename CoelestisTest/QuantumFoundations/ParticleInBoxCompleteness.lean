import Coelestis.QuantumFoundations.ParticleInBoxCompleteness

/-!
# Tests for completeness of the particle-in-a-box eigenfunctions (proposed QM-28 extension)

* Non-vacuity: the constant wavefunction `1` on a box of length `1` is square integrable, so
  the completeness theorem applies to it; the zero wavefunction meets the hypotheses of the
  orthogonality corollary.
* Known answers: the expansion coefficients of `ψ₁` are `c₁ = 1` and `c₂ = 0` (QM-28.2
  orthonormality), so `ψ₁` itself is not orthogonal to the family.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations.Test

open MeasureTheory Set Filter Coelestis.QuantumFoundations
open scoped Topology

/-- The constant wavefunction on `(0, 1]` is square integrable. -/
private theorem one_memLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
  PDE.Analysis.Fourier.SineSeries.memLp_interval_of_continuousOn continuousOn_const 2

/-- Completeness applied to the constant wavefunction in a box of length `1`. -/
example : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1,
    (1 - ∑ n ∈ Finset.range N,
      boxCoefficient 1 (fun _ => 1) (n + 1) * boxState 1 (n + 1) x) ^ 2) atTop (𝓝 0) :=
  boxState_complete one_pos (fun _ => 1) one_memLp

/-- The zero wavefunction meets the hypotheses of the orthogonality corollary. -/
example : (fun _ : ℝ => (0 : ℝ)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
  boxState_orthogonal_eq_zero one_pos (fun _ => 0) MemLp.zero'
    (fun n _ => by simp)

/-- Known answer: `c₁(ψ₁) = 1`. -/
example : boxCoefficient 1 (boxState 1 1) 1 = 1 := by
  simpa [boxCoefficient] using boxState_orthonormal one_pos (le_refl 1) (le_refl 1)

/-- Known answer: `c₂(ψ₁) = 0`. -/
example : boxCoefficient 1 (boxState 1 1) 2 = 0 := by
  simpa [boxCoefficient] using boxState_orthonormal one_pos (le_refl 1) (by norm_num : 1 ≤ 2)

/-- Box of length `L = 3`: known answers `c₂(ψ₂) = 1` and `c₅(ψ₂) = 0`. -/
example : boxCoefficient 3 (boxState 3 2) 2 = 1 ∧ boxCoefficient 3 (boxState 3 2) 5 = 0 := by
  constructor
  · simpa [boxCoefficient] using
      boxState_orthonormal (by norm_num : (0 : ℝ) < 3) (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 2)
  · simpa [boxCoefficient] using
      boxState_orthonormal (by norm_num : (0 : ℝ) < 3) (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 5)

/-- Completeness on the box of length `3` for the non-constant wavefunction `f x = x`. -/
example : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..3,
    (x - ∑ n ∈ Finset.range N, boxCoefficient 3 (fun y => y) (n + 1) * boxState 3 (n + 1) x) ^ 2)
    atTop (𝓝 0) := by
  have hf : MemLp (fun y : ℝ => y) 2 (volume.restrict (Ioc (0 : ℝ) 3)) := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 3 ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  exact boxState_complete (by norm_num) (fun y => y) hf

end Coelestis.QuantumFoundations.Test
