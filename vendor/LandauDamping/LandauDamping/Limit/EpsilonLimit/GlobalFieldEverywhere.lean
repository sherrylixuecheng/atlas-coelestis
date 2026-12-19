import LandauDamping.Limit.EpsilonLimit.GlobalTraceContinuity

/-!
# R12 Packet A — the global field estimate at every forward time

The epsilon-limit construction initially supplies the weighted field estimate only almost
everywhere on positive time.  This module names its individual mode summand and proves continuity
of every finite partial sum.  Continuity then upgrades the almost-everywhere estimate to every
time in `[0, ∞)`, without asserting continuity of the infinite series.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox Set

open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- One mode of the squared exponentially weighted global electric-field display. -/
noncomputable def fieldDampingTerm {P : LDParameters d} (H : GlobalEquationFamily P) (t : ℝ)
    (j : Fin d) (k : {k : LatticeVec d // k ≠ 0}) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * P.lam2 *
      mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) *
    ‖bareFieldCoeff H.kernel (H.globalCoeff t) t k.1 j‖ ^ 2)

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- Every finite partial sum of the weighted field display is continuous on forward time. -/
theorem continuousOn_fieldDampingPartialSum (H : GlobalEquationFamily P)
    {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    (F : Finset {k : LatticeVec d // k ≠ 0}) (j : Fin d) :
    ContinuousOn (fun t : ℝ => ∑ k ∈ F, fieldDampingTerm H t j k) (Set.Ici 0) := by
  classical
  refine continuousOn_finsetSum F fun k _ => ?_
  have hvel : Continuous (fun t : ℝ =>
      t • (latticeToEuclidean k.1 : EuclideanSpace ℝ (Fin d))) :=
    continuous_id.smul continuous_const
  have hbracket : Continuous (fun t : ℝ =>
      mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) :=
    ((continuous_mixedBracket k.1).comp hvel).rpow_const
      (fun t => Or.inl (mixedBracket_pos k.1 _).ne')
  have hweight : Continuous (fun t : ℝ =>
      Real.exp (2 * P.lam2 * mixedBracket k.1
        (t • latticeToEuclidean k.1) ^ P.s)) :=
    Real.continuous_exp.comp (continuous_const.mul hbracket)
  have htrace := H.continuousOn_globalTrace hq hq0 k.1
  have hfield : ContinuousOn (fun t : ℝ =>
      bareFieldCoeff H.kernel (H.globalCoeff t) t k.1 j) (Set.Ici 0) := by
    simpa only [bareFieldCoeff, Pi.mul_def] using
      (((continuousOn_const.mul continuousOn_const).mul continuousOn_const).mul htrace)
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (hweight.continuousOn.mul (hfield.norm.pow 2))

/-- An almost-everywhere bound for the global weighted field display holds at every forward time.

Only finite partial sums are passed through continuity.  The final infinite-series conclusion is
then `ENNReal.tsum_eq_iSup_sum`, so no continuity or summability premise for the full series is
introduced. -/
theorem fieldDamping_everywhere_of_ae (H : GlobalEquationFamily P)
    {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) {B : ℝ≥0∞}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0}, fieldDampingTerm H t j k ≤ B) :
    ∀ t : ℝ, 0 ≤ t → ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0}, fieldDampingTerm H t j k ≤ B := by
  classical
  intro t ht j
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun (F : Finset {k : LatticeVec d // k ≠ 0}) => ?_
  let partSum : ℝ → ℝ≥0∞ := fun s => ∑ k ∈ F, fieldDampingTerm H s j k
  have hcontinuous : ContinuousOn partSum (Set.Ici 0) :=
    H.continuousOn_fieldDampingPartialSum hq hq0 F j
  have haeIci : ∀ᵐ s ∂volume.restrict (Set.Ici 0), partSum s ≤ B := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici]
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi] at hae
    filter_upwards [hae, (volume : Measure ℝ).ae_ne 0] with s hs hs0 hsIci
    have hspos : 0 < s := lt_of_le_of_ne hsIci (Ne.symm hs0)
    exact (ENNReal.sum_le_tsum F).trans (hs hspos j)
  have haeEq : partSum =ᵐ[volume.restrict (Set.Ici 0)] fun s => min (partSum s) B :=
    haeIci.mono fun s hs => (min_eq_left hs).symm
  have hEqOn : Set.EqOn partSum (fun s => min (partSum s) B) (Set.Ici 0) := by
    refine Measure.eqOn_of_ae_eq haeEq hcontinuous
      (continuous_min.comp_continuousOn (hcontinuous.prodMk continuousOn_const)) ?_
    rw [interior_Ici, closure_Ioi]
  calc
    partSum t = min (partSum t) B := hEqOn ht
    _ ≤ B := min_le_right _ _

end GlobalEquationFamily

end

end Limit

end LandauDamping
