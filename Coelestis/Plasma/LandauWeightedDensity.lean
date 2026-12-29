import LandauDamping.Limit.Existence.Barrier.L2Class
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Words

/-!
# Velocity integration for the physical uniqueness norm (PL-16)

Taking the velocity density is bounded from the phase-space norm with weight
`⟨v⟩^L` to the unweighted position norm when `L > d/2`. This estimate applies
to the difference of two solutions in the physical uniqueness argument.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open CylinderFourier MeasureTheory
open scoped ENNReal

/-- The squared position norm of the velocity density is bounded by the squared weighted
phase-space norm, with the integrable inverse-velocity-weight constant. -/
theorem landauDensity_sqIntegral_le {d L : ℕ} (hL : d < 2 * L)
    (mu : Measure (Fin d → ℝ)) [SFinite mu]
    {u : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℂ} (hu : AEStronglyMeasurable u (mu.prod volume))
    (hweight : MemLp (fun p => velocityBracket p.2 ^ L * ‖u p‖) 2 (mu.prod volume)) :
    Integrable (fun x => ‖∫ v, u (x, v)‖ ^ 2) mu ∧
    (∫ x, ‖∫ v, u (x, v)‖ ^ 2 ∂mu) ≤
      (∫ v : EuclideanSpace ℝ (Fin d), ((velocityBracket v ^ L)⁻¹ : ℝ) ^ 2) *
        ∫ p, (velocityBracket p.2 ^ L * ‖u p‖) ^ 2 ∂(mu.prod volume) := by
  let a (v : EuclideanSpace ℝ (Fin d)) : ℝ := (velocityBracket v ^ L)⁻¹
  let b (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    velocityBracket p.2 ^ L * ‖u p‖
  have ha (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ a v := by
    exact inv_nonneg.mpr (pow_nonneg (velocityBracket_pos v).le L)
  have hb (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) : 0 ≤ b p :=
    mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le L) (norm_nonneg _)
  have hAsq : Integrable (fun v => a v ^ 2) volume := by
    have hR : (d : ℝ) < 2 * (L : ℝ) := by exact_mod_cast hL
    refine (LandauDamping.Limit.integrable_jbr_rpow_neg hR).congr (ae_of_all _ fun v => ?_)
    change LandauDamping.jbr v ^ (-(2 * (L : ℝ))) =
      ((velocityBracket v ^ L)⁻¹ : ℝ) ^ 2
    have hv : LandauDamping.jbr v = velocityBracket v := (velocityBracket_eq_sqrt v).symm
    rw [hv]
    rw [Real.rpow_neg (velocityBracket_pos v).le, inv_pow]
    congr 1
    rw [mul_comm, Real.rpow_mul (velocityBracket_pos v).le, Real.rpow_natCast, Real.rpow_two]
  have hAm : AEStronglyMeasurable a volume :=
    ((continuous_velocityBracket.pow L).inv₀
      (fun v => (pow_pos (velocityBracket_pos v) L).ne')).aestronglyMeasurable
  have hAp : MemLp a 2 volume := (memLp_two_iff_integrable_sq_norm hAm).2
    (by simpa only [Real.norm_of_nonneg (ha _)] using hAsq)
  have hBsq : Integrable (fun p => b p ^ 2) (mu.prod volume) := by
    have hBp : MemLp b 2 (mu.prod volume) := hweight
    exact ((memLp_two_iff_integrable_sq_norm hBp.aestronglyMeasurable).1 hBp).congr
      (ae_of_all _ fun p => by
        change ‖b p‖ ^ 2 = b p ^ 2
        rw [Real.norm_of_nonneg (hb p)])
  let A : ℝ := ∫ v, a v ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hmajor : Integrable (fun x => A * ∫ v, b (x, v) ^ 2) mu :=
    hBsq.integral_prod_left.const_mul A
  have hpoint : ∀ᵐ x ∂mu, ‖∫ v, u (x, v)‖ ^ 2 ≤ A * ∫ v, b (x, v) ^ 2 := by
    filter_upwards [hweight.aestronglyMeasurable.prodMk_left, hBsq.prod_right_ae] with x hBm hBi
    have hBm' : AEStronglyMeasurable (fun v => b (x, v)) volume := hBm
    have hBp : MemLp (fun v => b (x, v)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hBm').2
        (hBi.congr (ae_of_all _ fun v => by
          change b (x, v) ^ 2 = ‖b (x, v)‖ ^ 2
          rw [Real.norm_of_nonneg (hb (x, v))]))
    have htwo : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg htwo
      (ae_of_all _ ha) (ae_of_all _ fun v => hb (x, v))
      (by simpa using hAp) (by simpa using hBp)
    have hcancel (v : EuclideanSpace ℝ (Fin d)) : a v * b (x, v) = ‖u (x, v)‖ := by
      dsimp only [a, b]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_pos (velocityBracket_pos v) L).ne', one_mul]
    simp only [hcancel, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
    have hnorm := (norm_integral_le_integral_norm (fun v => u (x, v))).trans hcs
    have hb0 : 0 ≤ ∫ v, b (x, v) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    calc
      ‖∫ v, u (x, v)‖ ^ 2 ≤ (Real.sqrt A * Real.sqrt (∫ v, b (x, v) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = A * ∫ v, b (x, v) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hb0]
  have hRho : Integrable (fun x => ‖∫ v, u (x, v)‖ ^ 2) mu := by
    apply Integrable.mono' hmajor (hu.integral_prod_right'.norm.pow 2)
    filter_upwards [hpoint] with x hx
    change ‖‖∫ v, u (x, v)‖ ^ 2‖ ≤ A * ∫ v, b (x, v) ^ 2
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hRho, (integral_mono_ae hRho hmajor hpoint).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_prod _ hBsq]

end Coelestis.Plasma
