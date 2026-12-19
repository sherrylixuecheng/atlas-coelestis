import LandauDamping.Book.Independent.PhysicalCompetitor

/-! # The stationary equilibrium as a physical competitor

A spatially homogeneous Schwartz equilibrium has constant density and zero field. Its
physical Sobolev membership is the sole internal class input to this assembly helper.
-/

namespace LandauDamping.IndepMV
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {d : ℕ}

/-- Density coefficients of a stationary homogeneous equilibrium. -/
def stationaryDensityCoeff (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (_t : ℝ) (k : Fin d → ℤ) : ℂ := if k = 0 then ∫ v, f0 v else 0

/-- A real Schwartz equilibrium with physical class membership is a full physical competitor
on every finite horizon. Its field vanishes for every potential, since only mode zero remains. -/
theorem isPhysicalCompetitor_stationary
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf0 : ∀ v, starRingEnd ℂ (f0 v) = f0 v)
    {K L : ℕ} (hclass : MemPhysicalHkEll K L (fun _ v => f0 v))
    (W : (Fin d → ℤ) → ℂ) (T : ℝ) :
    IsPhysicalCompetitor W T K L
      (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v)
      (fun _ _ v => f0 v) (stationaryDensityCoeff f0) (fun _ _ _ => 0) := by
  classical
  refine ⟨by intros; rfl, ?_, fun _ _ v => hf0 v, ?_, continuousOn_const,
    fun _ _ _ => f0.integrable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (f0.smooth 1).comp
      (contDiff_snd.comp contDiff_snd) |>.contDiffOn
  · refine ⟨fun _ _ => hclass, ?_⟩
    intro t ht
    have hd : physicalHkEllDistance K L (fun _ v => f0 v) (fun _ v => f0 v) = 0 := by
      apply Finset.sum_eq_zero
      intro alpha halpha
      apply Finset.sum_eq_zero
      intro j hj
      rw [sub_self]
      have hz := eLpNorm_zero (p := 2) (μ := physicalMeasure d)
        (ε := ContinuousMultilinearMap ℝ
          (fun _ : Fin j => (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) ℂ)
      exact congrArg ENNReal.toReal hz
    simp_rw [hd]
    exact tendsto_const_nhds
  · intro t ht
    rw [integral_const, MeasureTheory.measureReal_def]
    simp [Real.volume_pi_Ioc, ENNReal.toReal_ofReal, Real.pi_pos.le]
  · intro t x
    change (∫ v, f0 v) = ∑' k, stationaryDensityCoeff f0 t k * posChar k x
    rw [tsum_eq_single (0 : Fin d → ℤ)]
    · simp [stationaryDensityCoeff, posChar]
    · intro k hk
      simp [stationaryDensityCoeff, hk]
  · intro t ht
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [stationaryDensityCoeff, hk]
  · intro t k j
    by_cases hk : k = 0
    · subst k
      simp
    · simp [stationaryDensityCoeff, hk]
  · intro t ht j
    simp
  · intro t ht x v
    let A : (ℝ × (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (EuclideanSpace ℝ (Fin d))).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)))
    refine ⟨(fderiv ℝ f0 v).comp A, ?_, ?_⟩
    · exact (f0.differentiableAt.hasFDerivAt).comp (t, x, v) A.hasFDerivAt
    · simp [A]

end
end LandauDamping.IndepMV
