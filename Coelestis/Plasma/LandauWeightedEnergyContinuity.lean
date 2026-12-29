import LandauDamping.Book.Independent.PhysicalClassSub
import LandauDamping.Book.Independent.PhysicalClassBridge
import LandauDamping.Physical.ClassVelocityBounds
import LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv

/-!
# Continuity of weighted difference energy in the physical class (PL-16)

The polynomial velocity moments defining the pinned physical class control the
Japanese-bracket weighted distribution in phase-space L². Strong continuity
in the physical class therefore implies continuity of the squared difference
energy, including the initial trace.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter CylinderFourier LandauDamping.IndepMV LandauDamping.Limit
open scoped Topology ENNReal

/-- The full Japanese-bracket weighted physical state. -/
noncomputable def landauWeightedState {d : ℕ} (L : ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) → ℂ :=
  fun p => ((velocityBracket p.2 ^ L : ℝ) : ℂ) * u p.1 p.2

private theorem landauWeightedState_bound {d K L : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}, MemPhysicalHkEll K L u →
        MemLp (landauWeightedState L u) 2 (physicalMeasure d) ∧
        (eLpNorm (landauWeightedState L u) 2 (physicalMeasure d)).toReal ≤
          C * physicalHkEllNorm K L u := by
  obtain ⟨C, hC, hBound⟩ := exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv
    (d := d) K L L 0 0 (Nat.zero_le _) (by simp)
  refine ⟨C, hC, ?_⟩
  intro u hu
  obtain ⟨hMem, hSize⟩ := hBound u ((memPhysicalHkEll_iff K L u).mp hu)
  have hNorm (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :
      ‖landauWeightedState L u p‖ =
        velocityBracket p.2 ^ L * ‖iteratedFDeriv ℝ 0 (physMoment 0 u) p‖ := by
    rw [landauWeightedState, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (pow_nonneg (velocityBracket_pos _).le _), physMoment_zero]
    simp
  simp_rw [← hNorm] at hMem hSize
  rw [← physicalMeasure_eq_physProdMeasure] at hMem hSize
  have hCont : Continuous (landauWeightedState L u) := by
    have hVel : Continuous (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
        velocityBracket p.2 ^ L) := by
      simp only [velocityBracket_eq_sqrt]
      fun_prop
    exact (Complex.continuous_ofReal.comp hVel).mul hu.1.continuous
  have hMeas := hCont.aestronglyMeasurable (μ := physicalMeasure d)
  exact ⟨(memLp_norm_iff hMeas).mp hMem, by
    rw [← eLpNorm_norm _ hMeas, physicalHkEllNorm_eq_physHkEllNorm]; exact hSize⟩

/-- The physical difference energy is integrable at each time and continuous on the
same time set as the two physical-class trajectories. -/
theorem landauWeightedDifference_energy_continuous {d K L : ℕ} {I : Set ℝ}
    {f g : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContinuousPhysicalHkEllOn K L f I) (hg : ContinuousPhysicalHkEllOn K L g I) :
    (∀ t ∈ I, Integrable (fun p => ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2)
      (physicalMeasure d)) ∧
      ContinuousOn (fun t => ∫ p,
        ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2 ∂(physicalMeasure d)) I := by
  classical
  obtain ⟨C, hC, hBound⟩ := landauWeightedState_bound (d := d) (K := K) (L := L)
  let mu := physicalMeasure d
  have hSub (u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
      landauWeightedState L (fun x v => u x v - w x v) =
        landauWeightedState L u - landauWeightedState L w := by
    funext p
    exact mul_sub _ _ _
  have hLift (u : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
      (hu : ContinuousPhysicalHkEllOn K L u I) :
      ∃ U : ℝ → Lp ℂ 2 mu, ContinuousOn U I ∧
        ∀ t (ht : t ∈ I), U t = ((hBound (hu.1 t ht)).1).toLp (landauWeightedState L (u t)) := by
    let U (t : ℝ) : Lp ℂ 2 mu :=
      if ht : t ∈ I then ((hBound (hu.1 t ht)).1).toLp (landauWeightedState L (u t)) else 0
    have hU (t : ℝ) (ht : t ∈ I) :
        U t = ((hBound (hu.1 t ht)).1).toLp (landauWeightedState L (u t)) := dif_pos ht
    refine ⟨U, ?_, hU⟩
    intro t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (g := fun tau => C * physicalHkEllDistance K L (u tau) (u t))
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with tau hTau
      rw [hU t ht, hU tau hTau, Lp.dist_edist, Lp.edist_toLp_toLp, ← hSub,
        ← physicalHkEllNorm_sub_eq_distance (hu.1 tau hTau) (hu.1 t ht)]
      exact (hBound ((hu.1 tau hTau).sub (hu.1 t ht))).2
    · simpa only [mul_zero] using (hu.2 t ht).const_mul C
  obtain ⟨F, hF, hFid⟩ := hLift f hf
  obtain ⟨G, hG, hGid⟩ := hLift g hg
  refine ⟨?_, ?_⟩
  · intro t ht
    have hMem := (hBound ((hg.1 t ht).sub (hf.1 t ht))).1
    exact (memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem
  · refine ((hG.sub hF).norm.pow 2).congr fun t ht => ?_
    change (∫ p, ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2 ∂mu) =
      ‖G t - F t‖ ^ 2
    rw [hGid t ht, hFid t ht, ← MemLp.toLp_sub, Lp.norm_toLp, hSub,
      FieldTrace.integral_norm_sq_eq_eLpNorm_sq ((hBound (hg.1 t ht)).1.sub (hBound (hf.1 t ht)).1)]

end Coelestis.Plasma
