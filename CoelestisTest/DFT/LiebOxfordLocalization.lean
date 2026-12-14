import Coelestis.DFT.LiebOxfordLocalization

/-! Non-vacuity and known answers for the DF-07 localization results. -/

namespace Coelestis.DFT

open MeasureTheory Set

set_option autoImplicit false

private noncomputable def oneParticleCount (r : ℝ) (_ : Unit) : ℕ :=
  if 1 < r then 1 else 0

private theorem oneParticle_localIndirectPair (r : ℝ) :
    localIndirectPair (Measure.dirac ()) (oneParticleCount r) =
      if 1 < r then -(1 / 2 : ℝ) else 0 := by
  by_cases hr : 1 < r <;>
    norm_num [localIndirectPair, oneParticleCount, hr, integral_const]

/-- A deterministic particle that enters the ball only above radius one.
All the assumptions of the radius theorem hold with a nonzero majorant. -/
example :
    -(3 / 4 : ℝ) ≤ ∫ r in Ioi (0 : ℝ),
      localIndirectPair (Measure.dirac ()) (oneParticleCount r) / r ^ 5 := by
  have hindicator :
      (fun r ↦ localIndirectPair (Measure.dirac ()) (oneParticleCount r) / r ^ 5) =
        (Ioi (1 : ℝ)).indicator (fun r ↦ -(1 / 2 : ℝ) * r ^ (-5 : ℝ)) := by
    funext r
    rw [oneParticle_localIndirectPair]
    by_cases hr : 1 < r
    · rw [ite_eq_left hr, indicator_of_mem hr, Real.rpow_neg (by linarith : 0 ≤ r)]
      rw [show r ^ (5 : ℝ) = r ^ (5 : ℕ) from Real.rpow_natCast _ _]
      ring
    · simp [hr]
  have henergy :
      IntegrableOn (fun r ↦ localIndirectPair (Measure.dirac ()) (oneParticleCount r) / r ^ 5)
        (Ioi (0 : ℝ)) := by
    rw [hindicator]
    refine Integrable.integrableOn (IntegrableOn.integrable_indicator ?_ measurableSet_Ioi)
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)).const_mul _
  have h :=
    localIndirectPair_radius_lower_bound (Measure.dirac ()) oneParticleCount
      (a := 1) zero_le_one
      (fun r _ ↦ by simp [oneParticleCount])
      (fun r _ ↦ by simp [oneParticleCount])
      (fun r hr ↦ by
        by_cases h : 1 < r
        · simpa [oneParticleCount, h, integral_const] using
            pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) h.le 3
        · simp [oneParticleCount, h, pow_nonneg hr.le]) henergy
  simpa using h

/-- The radius envelope has a nonzero known integral at unit majorant. -/
example : (∫ r in Ioi (0 : ℝ), liebOxfordRadiusEnvelope 1 r) = 3 / 2 := by
  simpa using (integral_liebOxfordRadiusEnvelope zero_le_one).2

end Coelestis.DFT
