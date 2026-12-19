import Coelestis.Plasma.VlasovPoissonConservation
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- A spatially varying test field and current satisfy the field-work cancellation. -/
example :
    (∫ x in (0 : ℝ)..1, (2 * x - 1) * x) +
      (∫ x in (0 : ℝ)..1, (2 * x - 1) * (1 - x)) = 0 := by
  have hE : Continuous (fun x : ℝ ↦ 2 * x - 1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  apply vlasov_poisson_field_work_cancel
    (E := fun x ↦ 2 * x - 1) (Et := id) (j := fun x ↦ 1 - x)
  · have hprim (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 - y) (2 * x - 1) x := by
      have h := ((hasDerivAt_id' x).fun_pow 2).fun_sub (hasDerivAt_id' x)
      norm_num at h
      exact h
    rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x) (hE.intervalIntegrable 0 1)]
    norm_num
  · exact (hE.mul continuous_id).intervalIntegrable _ _
  · exact (hE.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  · intro x
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hj : deriv (fun y : ℝ ↦ 1 - y) x = 0 - 1 := h.deriv
    rw [hj]
    simpa using hasDerivAt_id x
  · intro x
    exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).differentiableAt

/-- A stationary nonnegative distribution on the unit velocity interval satisfies
the Casimir assumptions for the identity (mass) functional. -/
example (t s : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (fun _ _ z : ℝ ↦ z * (1 - z)) t x v) =
      (∫ x in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (fun _ _ z : ℝ ↦ z * (1 - z)) s x v) := by
  apply vlasov_periodic_casimir_conserved
    (f := fun _ _ v ↦ v * (1 - v)) (a := 0) (b := 1) (t := t) (s := s)
    (C := id) (ft := fun _ _ _ ↦ 0) (fx := fun _ _ _ ↦ 0)
    (fv := fun _ _ v ↦ 1 - 2 * v) (E := fun _ _ ↦ 0)
  · exact differentiable_id
  · intro _ x v
    exact hasDerivAt_const x (v * (1 - v))
  · intro _ _ v
    convert (hasDerivAt_id v).mul ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)) using 1
    · funext z
      simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      ring
  · intros
    simp
  · intros
    rfl
  · intros
    norm_num
  · intros
    norm_num
  · intros
    simp
  · intros
    simp
  · intros
    simp
  · intro _
    simp
  · intro t
    simpa using hasDerivAt_const t
      (∫ _ in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, v * (1 - v))

end Coelestis.Plasma
