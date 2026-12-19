import LandauDamping.Book.Independent.SourceNormAgreement
import LandauDamping.Limit.SourceApproximation.CombinedConvergence
import LandauDamping.Gevrey.SourceSmallData

/-! # The signed source approximation at its quantitative budget
Only the retained source coefficients enter. Zero extension supplies harmless measurable
representatives at higher indices, and is used only inside the finite algebraic norm estimates.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal Topology
noncomputable section
variable {d : ℕ}

/-- The finite-source expression to which the physical approximation is compared. -/
def signedSourceApproximation (P : LDParameters d) (eps : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : (Fin d → ℕ) → MixedCoeffField d d :=
  sepsMoment eps (fun alpha => Jeps eps (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha))

variable {P : LDParameters d}
variable {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → MixedCoeffField d d}

/-- The positive source radius required by the independent datum lemmas. -/
theorem source_lam1_pos (P : LDParameters d) : 0 < P.lam1 :=
  (lam_pos P 0).trans (lam_zero_lt_lam1 P)

theorem source_signed_finite
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s)
      (mixedCoeffUncurry (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)) ≠ ⊤ :=
  D.weightedCoeffSq_signedRetainedSource_ne_top (by
    simpa only [IndepMV.mem_multiIdx, mem_multiIndexLeDeg] using ha)

theorem source_signed_finite_one
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (alpha : Fin d → ℕ) :
    weightedCoeffSq (fun _ _ => 1)
      (mixedCoeffUncurry (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)) ≠ ⊤ := by
  classical
  by_cases ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)
  · apply ne_top_of_le_ne_top (source_signed_finite D ha)
    apply weightedCoeffSq_mono_weight
    intro k eta
    simp only [sobolevGevreyWeight, Real.rpow_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg (source_lam1_pos P).le
      (Real.rpow_nonneg (mixedBracket_nonneg k eta) _))
  · have hn : alpha ∉ IndepMV.multiIdx d (Nat.floor P.m) := by
      simpa only [IndepMV.mem_multiIdx, mem_multiIndexLeDeg] using ha
    simp only [IndepMV.signedRetainedSource, if_neg hn]
    change weightedCoeffSq (fun _ _ => 1) (0 : CoeffIndex d d → ℂ) ≠ ⊤
    rw [weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top

theorem memLp_source_signed_fibre
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (alpha : Fin d → ℕ) (k : LatticeVec d) :
    MemLp (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha k) 2 volume := by
  apply memLp_fiber _ _ k
    (aestronglyMeasurable_slice_of_coeffMeasure
      (D.aestronglyMeasurable_signedRetainedSource alpha) k)
  have h := (source_signed_finite_one D alpha).lt_top
  simpa only [MixedCoeffL2, mixedCoeffSquare, weightedCoeffSq, Pi.one_apply, ENNReal.ofReal_one,
    one_pow, one_mul] using h

theorem aestronglyMeasurable_Jeps_source_signed
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    {eps : ℝ} (heps : 0 < eps) (alpha : Fin d → ℕ) (k : LatticeVec d) :
    AEStronglyMeasurable (Jeps eps
      (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha) k) volume :=
  aestronglyMeasurable_slice_of_coeffMeasure
    (aestronglyMeasurable_Jeps_of_memLp heps _
      (memLp_source_signed_fibre D alpha) (source_signed_finite_one D alpha)) k

/-- The exact source-size bound after both approximation operators. -/
theorem sum_sqrt_signedSourceApproximation_le
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s)
        (mixedCoeffUncurry (signedSourceApproximation P eps a alpha))).toReal) ≤
      sourceApproximationConst d P (Nat.floor P.m) * IndepMV.sourceDatumSize D := by
  have hb : ∀ alpha k, AEStronglyMeasurable
      (IndepMV.signedRetainedSource (Nat.floor P.m) a alpha k) volume :=
    fun alpha k => aestronglyMeasurable_slice_of_coeffMeasure
      (D.aestronglyMeasurable_signedRetainedSource alpha) k
  have h := sum_sqrt_weightedCoeffSq_sepsMoment_Jeps_le P (Nat.floor P.m)
    (source_lam1_pos P).le le_rfl heps heps1
    (IndepMV.signedRetainedSource (Nat.floor P.m) a) hb
    (aestronglyMeasurable_Jeps_source_signed D heps)
    (fun _ ha => source_signed_finite D ha)
  rw [D.sum_sqrt_weightedCoeffSq_signedRetainedSource] at h
  exact h

/-- Norm convergence of the finite-source expression at every nonnegative polynomial order. -/
theorem tendsto_xlowNorm_signedSourceApproximation
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    {q : ℝ} (hq : 0 ≤ q) :
    Filter.Tendsto (fun eps => xlowNorm P q (fun alpha => mixedCoeffUncurry
      (signedSourceApproximation P eps a alpha -
        IndepMV.signedRetainedSource (Nat.floor P.m) a alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_xlowNorm_sepsMoment_Jeps_sub P hq (source_lam1_pos P) le_rfl _
    (fun alpha _ => D.aestronglyMeasurable_signedRetainedSource alpha)
    (fun alpha _ => memLp_source_signed_fibre D alpha)
    (fun _ ha => source_signed_finite D ha)

end
end LandauDamping.Limit
