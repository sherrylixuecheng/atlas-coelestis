import Coelestis.Plasma.MHDVirialTrace

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Coelestis.Plasma

example : (∑ i, mhdStress 1 2 (fun _ ↦ 1) i i) = 15 / 2 := by
  rw [mhdStress_trace _ _ _ (by norm_num)]
  norm_num

example : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), (fun _ : ℝ ↦ (0 : ℝ)) x = 0 ∧
    ∀ i : Fin 3, (fun (_ : ℝ) (_ : Fin 3) ↦ (0 : ℝ)) x i = 0 := by
  apply mhd_ae_zero_of_zero_virial _ 1 _ _ (by norm_num)
  · exact Filter.Eventually.of_forall (by simp)
  · simp [mhdStress]
  · simp [mhdStress]

/-- Contrapositive use of the no-confinement theorem: a point mass of plasma (Dirac measure)
carrying the nonzero field `B = e₀` with zero pressure cannot have zero integrated stress trace,
because the theorem would force `B = 0` there. -/
example : (∫ x, ∑ i, mhdStress 1 ((fun _ : ℝ ↦ (0 : ℝ)) x)
    ((fun (_ : ℝ) (j : Fin 3) ↦ if j = 0 then (1 : ℝ) else 0) x) i i
      ∂(Measure.dirac (0 : ℝ))) ≠ 0 := by
  intro hVirial
  have h := mhd_ae_zero_of_zero_virial (Measure.dirac (0 : ℝ)) 1 (fun _ : ℝ ↦ (0 : ℝ))
    (fun (_ : ℝ) (j : Fin 3) ↦ if j = 0 then (1 : ℝ) else 0) (by norm_num)
    (Filter.Eventually.of_forall (by simp)) (integrable_const _) hVirial
  rw [ae_dirac_eq, Filter.eventually_pure] at h
  simpa using h.2 0

/-- Known answer for that configuration: the trace is `3·0 + 1/(2·1) = 1/2`. -/
example : (∑ i, mhdStress 1 0 (fun j : Fin 3 ↦ if j = 0 then (1 : ℝ) else 0) i i) = 1 / 2 := by
  rw [mhdStress_trace _ _ _ (by norm_num)]
  simp

end Coelestis.Plasma
