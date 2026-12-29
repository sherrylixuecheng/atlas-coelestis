import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.LinearCombination

/-!
# EA-19 · Torque as twice the integral of the Prandtl function on a rectangular section

Theory: Saint-Venant torsion with Prandtl stresses `τ₁₃ = ∂₂Φ`, `τ₂₃ = -∂₁Φ`. The torque density is
`x τ₂₃ - y τ₁₃ = -(x ∂₁Φ + y ∂₂Φ)`.

For a globally continuously differentiable `Φ` with zero trace on all four sides, the integral of
this torque density equals `2 ∬ Φ`. The interval integrals are oriented, so the identity also
allows either pair of endpoints to be reversed. The Prandtl boundary value problem and torque
identities on other cross-sections are outside this result.

The set-integral formulation uses the closed rectangle with product Lebesgue measure and the
vendored torque evaluated at the section `x₃ = 0`. Each reversed interval contributes one minus
sign when converting to oriented iterated integration.

Proof idea: integrate by parts in each variable along the lines parallel to it and exchange the
order of integration in one of the two terms.
Catalogue id: EA-19. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

private theorem interval_rectangle_integrable {g : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hg : Continuous (Function.uncurry g)) :
    IntervalIntegrable (fun x => ∫ y in c..d, g x y) volume a b := by
  have hOn := (hg.continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono (uIoc_subset_uIcc (a := a) (b := b)) (uIoc_subset_uIcc (a := c) (b := d)))
  have hProd : Integrable (Function.uncurry g)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hOn
  rw [intervalIntegrable_iff]
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  have hInner : Integrable (fun x => ∫ y in uIoc c d, g x y) (volume.restrict (uIoc a b)) :=
    hProd.integral_prod_left
  exact hInner.smul (if c ≤ d then (1 : ℝ) else -1)

private theorem oriented_rectangle_integral {g : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hg : IntegrableOn (Function.uncurry g) (uIcc a b ×ˢ uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, g x y) =
      (if a ≤ b then 1 else -1) * (if c ≤ d then 1 else -1) *
        ∫ p in uIcc a b ×ˢ uIcc c d, Function.uncurry g p := by
  have hMeasure : (volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d)) =
      (volume : Measure (ℝ × ℝ)).restrict (uIcc a b ×ˢ uIcc c d) := by
    simp only [uIoc, uIcc, restrict_Ioc_eq_restrict_Icc, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hProd : Integrable (Function.uncurry g)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := hMeasure.symm ▸ hg
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul, integral_const_mul,
    ← mul_assoc]
  congr 1
  calc
    _ = ∫ p, Function.uncurry g p ∂((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) :=
      (integral_prod _ hProd).symm
    _ = _ := by rw [hMeasure]

/-- One-dimensional identity `∫ s f' = -∫ f` when `f` vanishes at both ends. -/
theorem integral_id_mul_deriv_of_vanishing {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (ha : f a = 0) (hb : f b = 0) :
    (∫ s in a..b, s * f' s) = -∫ s in a..b, f s := by
  have hCont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  simpa [ha, hb] using intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := id) (u' := fun _ => 1) (v := f) (v' := f')
    continuous_id.continuousOn hCont.continuousOn (fun s _ => hasDerivAt_id s) (fun s _ => hf s)
      (continuous_const.intervalIntegrable a b) (hf'.intervalIntegrable a b)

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
  let X (x y : ℝ) := x * Φ₁ x y
  let Y (x y : ℝ) := y * Φ₂ x y
  have hX : Continuous (Function.uncurry X) := continuous_fst.mul hΦ₁
  have hY : Continuous (Function.uncurry Y) := continuous_snd.mul hΦ₂
  have hCompact : IsCompact (uIcc a b ×ˢ uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  have hSubset : uIoc a b ×ˢ uIoc c d ⊆ uIcc a b ×ˢ uIcc c d :=
    Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have hXInt : IntegrableOn (Function.uncurry X) (uIoc a b ×ˢ uIoc c d) :=
    (hX.continuousOn.integrableOn_compact hCompact).mono_set hSubset
  have hΦInt : IntegrableOn (Function.uncurry Φ) (uIoc a b ×ˢ uIoc c d) :=
    (hΦ.continuousOn.integrableOn_compact hCompact).mono_set hSubset
  have hXswap : (∫ x in a..b, ∫ y in c..d, X x y) = ∫ y in c..d, ∫ x in a..b, X x y :=
    intervalIntegral_intervalIntegral_swap hXInt
  have hΦswap : (∫ x in a..b, ∫ y in c..d, Φ x y) = ∫ y in c..d, ∫ x in a..b, Φ x y :=
    intervalIntegral_intervalIntegral_swap hΦInt
  have hXParts :
      (∫ x in a..b, ∫ y in c..d, X x y) = -(∫ x in a..b, ∫ y in c..d, Φ x y) := by
    rw [hXswap, hΦswap, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y hy
    exact integral_id_mul_deriv_of_vanishing (fun x => hD₁ x y)
      (hΦ₁.comp (continuous_id.prodMk continuous_const)) (hLeft y hy) (hRight y hy)
  have hYParts :
      (∫ x in a..b, ∫ y in c..d, Y x y) = -(∫ x in a..b, ∫ y in c..d, Φ x y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    exact integral_id_mul_deriv_of_vanishing (hD₂ x)
      (hΦ₂.comp (continuous_const.prodMk continuous_id)) (hBottom x hx) (hTop x hx)
  have hInner (x : ℝ) :
      (∫ y in c..d, x * -Φ₁ x y - y * Φ₂ x y) = -(∫ y in c..d, X x y) - ∫ y in c..d, Y x y := by
    have hXi : IntervalIntegrable (X x) volume c d := (hX.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x, y)))).intervalIntegrable (μ := volume) c d
    have hYi : IntervalIntegrable (Y x) volume c d := (hY.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x, y)))).intervalIntegrable (μ := volume) c d
    simp_rw [mul_neg]
    refine (intervalIntegral.integral_sub hXi.neg hYi).trans ?_
    change (∫ y in c..d, -X x y) - (∫ y in c..d, Y x y) =
      -(∫ y in c..d, X x y) - (∫ y in c..d, Y x y)
    rw [intervalIntegral.integral_neg]
  simp_rw [hInner]
  have hOuter := intervalIntegral.integral_sub (interval_rectangle_integrable (a := a) (b := b)
    (c := c) (d := d) hX).neg (interval_rectangle_integrable (a := a) (b := b)
    (c := c) (d := d) hY)
  simp only [Pi.neg_apply] at hOuter
  rw [hOuter, intervalIntegral.integral_neg, hXParts, hYParts]
  ring

open ContinuumMechanics.Torsion

/-- The oriented iterated integral of the shear torque density is the vendored set-integral
torque, with one sign for each direction of integration. The integrability hypothesis uses
the product Lebesgue measure on the closed section. -/
theorem rectangle_iterated_integral_eq_signed_torque
    {τ₁₃ τ₂₃ : (Fin 3 → ℝ) → ℝ} {a b c d : ℝ}
    (hDensity : IntegrableOn (fun p => p.1 * τ₂₃ (pt p) - p.2 * τ₁₃ (pt p))
      (uIcc a b ×ˢ uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, (x * τ₂₃ (pt (x, y)) - y * τ₁₃ (pt (x, y)))) =
      (if a ≤ b then 1 else -1) * (if c ≤ d then 1 else -1) *
        torque τ₁₃ τ₂₃ (uIcc a b ×ˢ uIcc c d) := by
  exact oriented_rectangle_integral (g := fun x y => x * τ₂₃ (pt (x, y)) - y * τ₁₃ (pt (x, y))) hDensity

/-- For a globally C¹ Prandtl function with zero trace on the four sides, the vendored torque
of its Prandtl stresses equals twice its area integral over the closed rectangular section. -/
theorem prandtl_torque_rectangle_setIntegral {Φ Φ₁ Φ₂ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) (hΦ₁ : Continuous (Function.uncurry Φ₁))
    (hΦ₂ : Continuous (Function.uncurry Φ₂))
    (hD₁ : ∀ x y, HasDerivAt (fun s => Φ s y) (Φ₁ x y) x)
    (hD₂ : ∀ x y, HasDerivAt (fun s => Φ x s) (Φ₂ x y) y)
    (hLeft : ∀ y ∈ uIcc c d, Φ a y = 0) (hRight : ∀ y ∈ uIcc c d, Φ b y = 0)
    (hBottom : ∀ x ∈ uIcc a b, Φ x c = 0) (hTop : ∀ x ∈ uIcc a b, Φ x d = 0) :
    torque (fun z => Φ₂ (z 0) (z 1)) (fun z => -Φ₁ (z 0) (z 1)) (uIcc a b ×ˢ uIcc c d) =
      2 * ∫ p in uIcc a b ×ˢ uIcc c d, Function.uncurry Φ p := by
  have hDensity : IntegrableOn (fun p : ℝ × ℝ => p.1 * -Φ₁ p.1 p.2 - p.2 * Φ₂ p.1 p.2)
      (uIcc a b ×ˢ uIcc c d) :=
    (continuous_fst.mul hΦ₁.neg |>.sub (continuous_snd.mul hΦ₂)).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)
  have hT := rectangle_iterated_integral_eq_signed_torque (a := a) (b := b) (c := c) (d := d)
    (τ₁₃ := fun z => Φ₂ (z 0) (z 1)) (τ₂₃ := fun z => -Φ₁ (z 0) (z 1))
    (by simpa [pt] using hDensity)
  have hΦRect := oriented_rectangle_integral (a := a) (b := b) (c := c) (d := d)
    (hΦ.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hPart := prandtl_torque_rectangle hΦ hΦ₁ hΦ₂ hD₁ hD₂ hLeft hRight hBottom hTop
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at hT
  rw [hPart, hΦRect] at hT
  split_ifs at hT <;> linarith only [hT]

end Coelestis.Elasticity
