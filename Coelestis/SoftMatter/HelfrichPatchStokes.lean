import Mathlib

/-!
# PS-20 · Local Gauss–Bonnet calculation in a quadrilateral chart

Use an oriented orthonormal tangent frame with first vector along the
positive x coordinate line. A and B are its connection components,
θ ∈ (0, π) the angle from the x tangent to the y tangent. The signed
turning rates along coordinate edges are A and B + ∂y θ. Stokes on
the parameter square gives the integral of the Gaussian curvature
density ∂y A − ∂x B, including the four non-right corner angles.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.SoftMatter

structure HelfrichPatch where
  A : ℝ × ℝ → ℝ
  B : ℝ × ℝ → ℝ
  Ay : ℝ × ℝ → ℝ
  Bx : ℝ × ℝ → ℝ
  θ : ℝ × ℝ → ℝ
  θy : ℝ × ℝ → ℝ

def HelfrichPatch.Regular (p : HelfrichPatch) : Prop :=
  Continuous p.A ∧ Continuous p.B ∧ Continuous p.Ay ∧ Continuous p.Bx ∧
  Continuous p.θy ∧
  (∀ x y, HasDerivAt (fun t => p.A (x,t)) (p.Ay (x,y)) y) ∧
  (∀ x y, HasDerivAt (fun t => p.B (t,y)) (p.Bx (x,y)) x) ∧
  (∀ x y, HasDerivAt (fun t => p.θ (x,t)) (p.θy (x,y)) y) ∧
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, p.θ (x,y) ∈ Ioo 0 Real.pi

noncomputable def HelfrichPatch.corner (p : HelfrichPatch) : Fin 4 → ℝ :=
  ![p.θ (0,0), Real.pi - p.θ (1,0), p.θ (1,1), Real.pi - p.θ (0,1)]

noncomputable def HelfrichPatch.turn (p : HelfrichPatch) : Fin 4 → ℝ → ℝ :=
  ![fun t => p.A (t,0), fun t => p.B (1,t) + p.θy (1,t),
    fun t => -p.A (1-t,1), fun t => -(p.B (0,1-t) + p.θy (0,1-t))]

noncomputable def HelfrichPatch.total (p : HelfrichPatch) : ℝ :=
  ∫ z, p.Ay z - p.Bx z ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Ioc (0 : ℝ) 1)))

theorem helfrich_patch_stokes (p : HelfrichPatch) (hp : p.Regular) :
    p.total + (∑ i, ∫ t in (0 : ℝ)..1, p.turn i t) =
      (∑ i, p.corner i) - 2 * Real.pi := by
  rcases hp with ⟨hA, hB, hAy, hBx, hθy, dA, dB, dθ, -⟩
  let I (g : ℝ → ℝ) := ∫ t in (0 : ℝ)..1, g t
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have square_integrable {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
      Integrable g (μ.prod μ) := by
    change Integrable g ((volume.restrict _).prod (volume.restrict _))
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have interval_eq (g : ℝ → ℝ) : (∫ t, g t ∂μ) = I g :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have ftc {g dg : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (dg t) t)
      (hc : Continuous dg) : I dg = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable 0 1)
  have flux {g dg : ℝ × ℝ → ℝ} (hg : Continuous g) (hdg : Continuous dg)
      (hd : ∀ x y, HasDerivAt (fun t => g (x,t)) (dg (x,y)) y) :
      (∫ z, dg z ∂(μ.prod μ)) = I (fun t => g (t,1)) - I (fun t => g (t,0)) := by
    rw [integral_prod _ (square_integrable hdg), interval_eq]
    have fibre (x : ℝ) : (∫ y, dg (x,y) ∂μ) = g (x,1) - g (x,0) :=
      (interval_eq _).trans (ftc (hd x) (hdg.comp (continuous_const.prodMk continuous_id)))
    simp_rw [fibre]
    exact intervalIntegral.integral_sub
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have fluxB : (∫ z, p.Bx z ∂(μ.prod μ)) =
      I (fun t => p.B (1,t)) - I (fun t => p.B (0,t)) := by
    calc
      _ = ∫ z, p.Bx z.swap ∂(μ.prod μ) := by
        change _ = ∫ z, (p.Bx ∘ Prod.swap) z ∂(μ.prod μ)
        rw [integral_prod_symm _ (square_integrable hBx),
          integral_prod _ (square_integrable (hBx.comp continuous_swap))]
        rfl
      _ = _ := flux (hB.comp continuous_swap) (hBx.comp continuous_swap) (fun x y => dB y x)
  have total : p.total = I (fun t => p.A (t,1)) - I (fun t => p.A (t,0)) -
      (I (fun t => p.B (1,t)) - I (fun t => p.B (0,t))) := by
    change (∫ z, p.Ay z - p.Bx z ∂(μ.prod μ)) = _
    rw [integral_sub (square_integrable hAy) (square_integrable hBx), flux hA hAy dA, fluxB]
  have corrected (x : ℝ) : I (fun t => p.B (x,t) + p.θy (x,t)) =
      I (fun t => p.B (x,t)) + (p.θ (x,1) - p.θ (x,0)) := by
    have hc : Continuous (fun t : ℝ => p.θy (x,t)) :=
      hθy.comp (continuous_const.prodMk continuous_id)
    unfold I
    have hb : IntervalIntegrable (fun t => p.B (x,t)) volume 0 1 :=
      (hB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hb (hc.intervalIntegrable 0 1)]
    exact congrArg (_ + ·) (ftc (dθ x) hc)
  have reversed (g : ℝ → ℝ) : I (fun t => -g (1-t)) = -I g := by
    unfold I
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  change p.total + (∑ i, I (p.turn i)) = _
  rw [total]
  simp only [Fin.sum_univ_four, HelfrichPatch.turn, HelfrichPatch.corner,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  rw [reversed (fun t => p.A (t,1)),
    reversed (fun t => p.B (0,t) + p.θy (0,t)), corrected, corrected]
  ring

end Coelestis.SoftMatter
