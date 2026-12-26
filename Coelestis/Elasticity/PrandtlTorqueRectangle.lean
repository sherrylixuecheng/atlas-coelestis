import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# EA-19 · Torque as twice the integral of the Prandtl function on a rectangular section

Theory: Saint-Venant torsion with Prandtl stresses `τ₁₃ = ∂₂Φ`, `τ₂₃ = -∂₁Φ`. The torque density is
`x τ₂₃ - y τ₁₃ = -(x ∂₁Φ + y ∂₂Φ)`.

Result: on `[a, b] × [c, d]`, for `Φ` with continuous partial derivatives and `Φ = 0` on the four
sides, the torque equals `2 ∬ Φ`. No sign, harmonicity or symmetry assumption on `Φ` is used.
The rectangle is a first simply connected section beyond the ellipse. For a section with a hole the
formula acquires the extra term `2 Φ_inner A_hole` (see the handoff note).

Proof idea: integrate by parts in each variable along the lines parallel to it and exchange the
order of integration in one of the two terms.
Catalogue id: EA-19. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

/-- One-dimensional identity `∫ s f' = -∫ f` when `f` vanishes at both ends. -/
theorem integral_id_mul_deriv_of_vanishing {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (ha : f a = 0) (hb : f b = 0) :
    (∫ s in a..b, s * f' s) = -∫ s in a..b, f s := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun s : ℝ => s) (v := f) (u' := fun _ => 1) (v' := f')
    (fun s _ => hasDerivAt_id' s) (fun s _ => hf s)
    (continuous_const.intervalIntegrable _ _) (hf'.intervalIntegrable _ _)
  rw [h, ha, hb]
  simp only [mul_zero, sub_zero, zero_sub, one_mul]

/-- **`T = 2∬Φ` on a rectangle.** `Φ₁`, `Φ₂` are the partial derivatives of `Φ`. -/
theorem prandtl_torque_rectangle {Φ Φ₁ Φ₂ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) (hΦ₁ : Continuous (Function.uncurry Φ₁))
    (hΦ₂ : Continuous (Function.uncurry Φ₂))
    (hD₁ : ∀ x y, HasDerivAt (fun s => Φ s y) (Φ₁ x y) x)
    (hD₂ : ∀ x y, HasDerivAt (fun s => Φ x s) (Φ₂ x y) y)
    (hLeft : ∀ y ∈ uIcc c d, Φ a y = 0) (hRight : ∀ y ∈ uIcc c d, Φ b y = 0)
    (hBottom : ∀ x ∈ uIcc a b, Φ x c = 0) (hTop : ∀ x ∈ uIcc a b, Φ x d = 0) :
    (∫ x in a..b, ∫ y in c..d, (x * -Φ₁ x y - y * Φ₂ x y)) =
      2 * ∫ x in a..b, ∫ y in c..d, Φ x y := by
  have hInt : ∀ G : ℝ → ℝ → ℝ, Continuous (Function.uncurry G) →
      IntegrableOn (Function.uncurry G) (uIoc a b ×ˢ uIoc c d) := by
    intro G hG
    exact (hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hx₁ : Continuous (Function.uncurry fun x y => x * Φ₁ x y) :=
    (continuous_fst.mul hΦ₁ : Continuous fun p : ℝ × ℝ => p.1 * Function.uncurry Φ₁ p)
  have hy₂ : Continuous (Function.uncurry fun x y => y * Φ₂ x y) :=
    (continuous_snd.mul hΦ₂ : Continuous fun p : ℝ × ℝ => p.2 * Function.uncurry Φ₂ p)
  have hSecond : (∫ x in a..b, ∫ y in c..d, y * Φ₂ x y) =
      -∫ x in a..b, ∫ y in c..d, Φ x y := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    exact integral_id_mul_deriv_of_vanishing (hD₂ x)
      (hΦ₂.comp (Continuous.prodMk_right x)) (hBottom x hx) (hTop x hx)
  have hFirst : (∫ x in a..b, ∫ y in c..d, x * Φ₁ x y) =
      -∫ x in a..b, ∫ y in c..d, Φ x y := by
    rw [intervalIntegral_intervalIntegral_swap (hInt _ hx₁),
      intervalIntegral_intervalIntegral_swap (hInt Φ hΦ), ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y hy
    exact integral_id_mul_deriv_of_vanishing (fun x => hD₁ x y)
      (hΦ₁.comp (Continuous.prodMk_left y)) (hLeft y hy) (hRight y hy)
  have hSplit : ∀ x, (∫ y in c..d, (x * -Φ₁ x y - y * Φ₂ x y)) =
      -(∫ y in c..d, x * Φ₁ x y) - ∫ y in c..d, y * Φ₂ x y := by
    intro x
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro y _
      change x * -Φ₁ x y - y * Φ₂ x y = -(x * Φ₁ x y) - y * Φ₂ x y
      ring
    · exact ((hx₁.comp (Continuous.prodMk_right x)).neg).intervalIntegrable _ _
    · exact (hy₂.comp (Continuous.prodMk_right x)).intervalIntegrable _ _
  have hOuter : ∀ G : ℝ → ℝ → ℝ, Continuous (Function.uncurry G) →
      IntervalIntegrable (fun x => ∫ y in c..d, G x y) volume a b := by
    intro G hG
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG
      c d).intervalIntegrable _ _
  simp_rw [hSplit]
  rw [intervalIntegral.integral_sub (hOuter _ hx₁).neg (hOuter _ hy₂),
    intervalIntegral.integral_neg, hFirst, hSecond]
  ring

end Coelestis.Elasticity
