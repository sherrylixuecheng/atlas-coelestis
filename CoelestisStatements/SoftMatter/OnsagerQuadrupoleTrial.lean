import CoelestisStatements.SoftMatter.MaierSaupeAngularMoments

/-!
# A continuum quadrupolar trial in the Onsager free energy (PS-13)

On the uniform polar-cosine measure, the nonnegative trial density 1 + P₂
is normalized and has mean P₂ equal to 1/5. Its entropy cost is at most 1/5
by the scalar logarithm inequality. For a supplied quadrupolar interaction
gain greater than that amount, the trial has lower energy than the isotropic
density. The gain is an input from the spherical interaction operator.
The result does not locate a coexistence threshold or prove a jump.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Quadrupole evaluated on the cosine of the polar angle. -/
noncomputable def onsagerTrialQuadrupole (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2

/-- One nonisotropic probability density, relative to uniform polar cosine. -/
noncomputable def onsagerQuadrupoleTrial (x : ℝ) : ℝ := 1 + onsagerTrialQuadrupole x

/-- The ordered trial is admissible and beats isotropy for sufficient interaction gain. -/
theorem onsager_quadrupole_trial_beats_isotropy (gain : ℝ) (hgain : 1 / 5 < gain) :
    (∀ x : ℝ, 0 < onsagerQuadrupoleTrial x) ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x / 2) = 1 ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * onsagerTrialQuadrupole x / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * Real.log (onsagerQuadrupoleTrial x) / 2)
      - gain < 0 := by
  have hpos (x : ℝ) : 0 < onsagerQuadrupoleTrial x := by
    unfold onsagerQuadrupoleTrial onsagerTrialQuadrupole
    nlinarith [sq_nonneg x]
  have hp : Continuous onsagerTrialQuadrupole := by
    unfold onsagerTrialQuadrupole
    fun_prop
  have hr : Continuous onsagerQuadrupoleTrial := by
    unfold onsagerQuadrupoleTrial
    exact continuous_const.add hp
  have hlin := (hp.div_const 2).intervalIntegrable (μ := MeasureTheory.volume) (-1 : ℝ) 1
  have hquad : IntervalIntegrable (fun x => onsagerTrialQuadrupole x ^ 2 / 2)
      MeasureTheory.volume (-1 : ℝ) 1 :=
    ((hp.pow 2).div_const 2).intervalIntegrable (-1 : ℝ) 1
  have hm := maierSaupe_isotropic_moments
  change (∫ x in (-1 : ℝ)..1, onsagerTrialQuadrupole x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, onsagerTrialQuadrupole x ^ 2 / 2) = 1 / 5 ∧ _ at hm
  refine ⟨hpos, ?_, ?_, ?_⟩
  · calc
      _ = ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) + onsagerTrialQuadrupole x / 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold onsagerQuadrupoleTrial
        ring
      _ = 1 := by
        rw [intervalIntegral.integral_add (by simp) hlin, hm.1, intervalIntegral.integral_const]
        norm_num
  · calc
      _ = ∫ x in (-1 : ℝ)..1, onsagerTrialQuadrupole x / 2 +
          onsagerTrialQuadrupole x ^ 2 / 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold onsagerQuadrupoleTrial
        ring
      _ = 1 / 5 := by
        rw [intervalIntegral.integral_add hlin hquad, hm.1, hm.2.1, zero_add]
  · have hEntropy : Continuous (fun x : ℝ => onsagerQuadrupoleTrial x *
        Real.log (onsagerQuadrupoleTrial x) / 2) :=
      (hr.mul (hr.log (fun x => (hpos x).ne'))).div_const 2
    have hCost := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (show (-1 : ℝ) ≤ 1 by norm_num) (hEntropy.intervalIntegrable _ _)
      (hlin.add hquad) (fun x _ => by
        have hx := Real.log_le_sub_one_of_pos (hpos x)
        have hx' := mul_le_mul_of_nonneg_left hx (hpos x).le
        unfold onsagerQuadrupoleTrial at hx' ⊢
        nlinarith)
    rw [intervalIntegral.integral_add hlin hquad, hm.1, hm.2.1, zero_add] at hCost
    linarith

end Coelestis.SoftMatter
