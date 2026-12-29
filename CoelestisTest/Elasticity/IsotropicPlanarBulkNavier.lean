import Coelestis.Elasticity.IsotropicPlanarBulkNavier

/-!
# EA-24 · Non-affine planar bulk waves

The quadratic waveform in the principal Cartesian direction supports both
pure polarizations at distinct speeds for `λ = 2`, `μ = ρ = 1`.
The fixture checks the actual zero-body-force dynamic Navier equation.
-/

namespace Coelestis.Elasticity.IsotropicPlanarBulkNavierTest

open Matrix

private def e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

private def shape (s : ℝ) : ℝ := s ^ 2

private lemma smooth_shape : ContDiff ℝ 2 shape := by
  unfold shape
  fun_prop

private lemma nonaffine_shape : ∃ s, deriv (deriv shape) s ≠ 0 := by
  have heq : deriv shape = fun x => 2 * x := by
    funext x
    change deriv (fun y : ℝ => y ^ 2) x = 2 * x
    exact (hasDerivAt_pow 2 x).deriv.trans (by norm_num)
  have hd : deriv (fun x : ℝ => 2 * x) 0 = 2 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).deriv
  exact ⟨0, by rw [heq, hd]; norm_num⟩

private lemma axis_unit : e 0 ⬝ᵥ e 0 = 1 := by
  simp [e, dotProduct, Fin.sum_univ_three]

/-- Actual longitudinal motion propagates at speed 2. -/
example : SolvesBulkNavier 2 1 1
    (planarBulkField (e 0) (fun t s i => e 0 i * shape (s - 2 * t))) := by
  apply (isotropic_planar_traveling_shape_iff 2 1 1 2 (e 0) (e 0) axis_unit
    shape smooth_shape nonaffine_shape).mpr
  have h := (isotropic_acoustic_polarizations 2 1 axis_unit).1
  norm_num at h ⊢
  exact h

/-- Actual transverse motion propagates at speed 1. -/
example : SolvesBulkNavier 2 1 1
    (planarBulkField (e 0) (fun t s i => e 1 i * shape (s - 1 * t))) := by
  have hOrth : e 0 ⬝ᵥ e 1 = 0 := by
    simp [e, dotProduct, Fin.sum_univ_three]
  apply (isotropic_planar_traveling_shape_iff 2 1 1 1 (e 0) (e 1) axis_unit
    shape smooth_shape nonaffine_shape).mpr
  simpa using (isotropic_acoustic_polarizations 2 1 axis_unit).2 (e 1) hOrth

/-- The nonzero starting displacement is the longitudinal unit basis value. -/
example : planarBulkField (e 0) (fun t s i => e 0 i * shape (s - 2 * t)) 0 (e 0) 0 = 1 := by
  simp [planarBulkField, shape, e]

end Coelestis.Elasticity.IsotropicPlanarBulkNavierTest
