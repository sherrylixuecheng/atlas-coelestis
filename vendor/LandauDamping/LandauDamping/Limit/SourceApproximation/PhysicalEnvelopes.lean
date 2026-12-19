import LandauDamping.Limit.DatumBridge.Datum
import LandauDamping.Limit.FieldModeSum
import LandauDamping.Physical.ClassFieldSize

/-! # Qualitative polynomial envelopes for physical source data -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- A smooth periodic physical datum has a monotone polynomial envelope for all members of its
coefficient moment family, at the public order `d + 2`. -/
theorem exists_monotone_envBound_physCompetitorFamily
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysSchwartz u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v) :
    ∃ S : ℕ → ℝ, Monotone S ∧ ∀ alpha : Fin d → ℕ,
      EnvBound ((d : ℝ) + 2) (S (∑ i, alpha i)) (physCompetitorFamily u alpha) := by
  classical
  let r : ℝ := 2 * (d : ℝ) + 3
  let Ein : ℕ → ℝ := fun N => ∑ alpha ∈ multiIndexLeDeg d N,
    sobolevNormQ r (mixedCoeffUncurry (physCompetitorFamily u alpha))
  have hEinMono : Monotone Ein := by
    intro N M hNM
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun alpha halpha => mem_multiIndexLeDeg.mpr
        ((mem_multiIndexLeDeg.mp halpha).trans hNM))
      (fun _ _ _ => sobolevNormQ_nonneg _ _)
  have hfibre (alpha : Fin d → ℕ) (k : LatticeVec d) :
      Real.sqrt (fibreSq r (physCompetitorFamily u alpha) k) ≤
        sobolevNormQ r (mixedCoeffUncurry (physCompetitorFamily u alpha)) := by
    let L := (∑ i, alpha i) + d + 1
    have hdeg : (∑ i, alpha i) ≤ L := by dsimp [L]; omega
    have hslack : d < 2 * (L - ∑ i, alpha i) := by simp [L]; omega
    have hint : ∀ k' : LatticeVec d, Integrable
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          (sobolevWeight r k' eta * ‖physCompetitorFamily u alpha k' eta‖) ^ 2) := by
      intro k'
      simpa only [sobolevGevreyWeight_zero_zero] using
        integrable_sq_weighted_physCompetitorFamily (K := 2 * d + 3) (L := L)
          (n := 2 * d + 3) le_rfl (by simp [r]) (hu (2 * d + 3) L) hper hdeg hslack k'
    have hfin : weightedCoeffSq (sobolevWeight r)
        (mixedCoeffUncurry (physCompetitorFamily u alpha)) ≠ ⊤ :=
      weightedCoeffSq_physCompetitorFamily_ne_top (K := 2 * d + 3) (L := L)
        (n := 2 * d + 3) le_rfl (by simp [r]) (hu (2 * d + 3) L) hper hdeg hslack
    obtain ⟨hsum, htotal⟩ := summable_fibreSq_and_tsum r
      (physCompetitorFamily u alpha) hint hfin
    have hk : fibreSq r (physCompetitorFamily u alpha) k ≤
        ∑' k', fibreSq r (physCompetitorFamily u alpha) k' :=
      hsum.le_tsum k (fun k' _ => fibreSq_nonneg r _ k')
    calc
      Real.sqrt (fibreSq r (physCompetitorFamily u alpha) k) ≤
          Real.sqrt (∑' k', fibreSq r (physCompetitorFamily u alpha) k') :=
        Real.sqrt_le_sqrt hk
      _ = sobolevNormQ r (mixedCoeffUncurry (physCompetitorFamily u alpha)) := by
        rw [htotal, sobolevNormQ_def]
  let hD : PhysicalInitialDatum r 0 0 Ein u := {
    hr := by dsimp [r]; linarith
    hlam := le_rfl
    hs := by norm_num
    hclass := hu
    hper := hper
    hL2 := by
      intro alpha k
      let L := (∑ i, alpha i) + d + 1
      have hdeg : (∑ i, alpha i) ≤ L := by dsimp [L]; omega
      have hslack : d < 2 * (L - ∑ i, alpha i) := by simp [L]; omega
      exact integrable_sq_weighted_physCompetitorFamily (K := 2 * d + 3) (L := L)
        (n := 2 * d + 3) le_rfl (by simp [r]) (hu (2 * d + 3) L) hper hdeg hslack k
    hsum := by
      intro N k
      rw [physicalDatumModeSum]
      refine Finset.sum_le_sum fun alpha halpha => ?_
      rw [show (∫ xi : EuclideanSpace ℝ (Fin d),
          (sobolevGevreyWeight r 0 0 k xi * ‖physCompetitorFamily u alpha k xi‖) ^ 2) =
          fibreSq r (physCompetitorFamily u alpha) k by
        apply integral_congr_ae
        filter_upwards with xi
        rw [sobolevGevreyWeight_zero_zero]]
      exact hfibre alpha k
    hmono := hEinMono }
  refine ⟨physDatumConst d r 0 0 Ein, physDatumConst_mono d r 0 0 hEinMono, ?_⟩
  intro alpha k eta
  have hshift := (hD.momentShift alpha).weightedSup_le k eta
  have hnorm : ‖physCompetitorFamily
      (fun x v => velMonomial alpha v * u x v) 0 k eta‖ =
      ‖physCompetitorFamily u alpha k eta‖ := by
    rw [norm_physCompetitorFamily_velMoment, zero_add]
  rw [hnorm] at hshift
  have hconst : physDatumConst d r 0 0 (fun N => Ein (N + ∑ i, alpha i)) 0 =
      physDatumConst d r 0 0 Ein (∑ i, alpha i) := by
    simp only [physDatumConst]
    congr 2
    omega
  rw [hconst] at hshift
  have hrorder : (d : ℝ) + 2 = datumEmbedOrder d r := by
    simp [datumEmbedOrder, r]
    ring
  simp only [sobolevGevreyWeight, zero_mul, Real.exp_zero, mul_one] at hshift
  rw [← hrorder] at hshift
  exact hshift

end
end LandauDamping.Limit
