import Coelestis.GeneralRelativity.LovelockCoefficientDimension

/-!
# GR-15 · Affineness on the metric second-derivative fiber

The repeated-index property kills each four-dimensional normal Hessian
component. When the Hessian is assembled from these components, it
vanishes and the coefficient is affine throughout the second-derivative
fiber. This argument requires no a priori polynomial assumption.
Deriving the normal component symmetries and classifying the affine
part require naturality and divergence identities.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Vanishing of the four-dimensional normal Hessian forces a smooth
coefficient to be affine in its second-derivative variables. -/
theorem lovelock_normal_fiber_affine {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x)
    (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin (4 * 2 + 2) → Fin 4) → ℝ)
    (hRepeat : ∀ x a i j k, i ≠ j → i ≠ k → j ≠ k →
      a i = a j → a i = a k → C x a = 0)
    (hCoordinates : ∀ x u v, ∃ w : (Fin (4 * 2 + 2) → Fin 4) → ℝ,
      H x u v = ∑ a, w a * C x a) :
    ∀ x, f x = f 0 + D 0 x := by
  have hZero (x : E) : H x = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, hw⟩ := hCoordinates x u v
    have hC (a : Fin (4 * 2 + 2) → Fin 4) : C x a = 0 :=
      lovelock_normal_coefficient_dimension_cutoff (k := 2) (by decide)
        (C x) (hRepeat x) a
    simp only [hC, mul_zero, Finset.sum_const_zero] at hw
    simpa only [ContinuousLinearMap.zero_apply] using hw
  have hConstant : D = fun _ => D 0 :=
    eq_of_fderiv_eq (𝕜 := ℝ) (fun x => (hH x).differentiableAt) (differentiable_const _)
      (fun x => by
        rw [(hH x).fderiv, fderiv_fun_const, hZero]
        rfl) 0 rfl
  let g : E → ℝ := fun x => f 0 + D 0 x
  have hg (x : E) : HasFDerivAt g (D 0) x := (D 0).hasFDerivAt.const_add (f 0)
  have hEq : f = g :=
    eq_of_fderiv_eq (𝕜 := ℝ) (fun x => (hD x).differentiableAt) (fun x => (hg x).differentiableAt)
      (fun x => by rw [(hD x).fderiv, (hg x).fderiv]; exact congrFun hConstant x)
      0 (by simp [g])
  exact congrFun hEq

end Coelestis.GeneralRelativity
