import LandauDamping.Book.PublicAssembly.IndependentConstruction
import LandauDamping.Book.PublicAssembly.SourcePositiveConclusion
import LandauDamping.Book.PublicAssembly.SourceZeroConclusion
import LandauDamping.Book.Independent.SourceZero

/-! # The independent public theorem

All construction licences are derived from the displayed public assumptions. Constants are
chosen before the class orders, potential, equilibrium, and perturbation.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate
noncomputable section

/-- The full independent statement, including membership, uniqueness, and exact-size bounds. -/
theorem thm_MV_public_implies_independent (d : ℕ) (C_W s lam0 lam1 lam2 : ℝ) (M0 m : ℕ) :
    IndepMV.MVStatement d C_W s lam0 lam1 lam2 M0 m := by
  intro hd hCW hslo hshi hlam2 hlam21 hlam10 hm hmM0
  have hmCompletion : completionMomentOrder d ≤ m :=
    (le_max_left _ _).trans hm
  have hmstrong : 2 * d + 4 + d / 2 + 2 ≤ m := (le_max_right _ _).trans hm
  have hM0nat : d + 3 ≤ M0 := by omega
  have hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ) := by
    have hn : (d : ℝ) + 3 ≤ M0 := by exact_mod_cast hM0nat
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  let P := publicLDParameters d s lam1 lam2 m hd hslo hshi hlam2 hlam21
    (oldMomentBound_of_completion hmCompletion)
  have hfloor : Nat.floor P.m = m := by
    simp only [P, publicLDParameters_m, Nat.floor_natCast]
  have hsstar : P.sstar < 1 := by
    change publicSstar s < 1
    unfold publicSstar
    linarith
  have hq0 : q0Admissible P ((d : ℝ) + 1) :=
    publicLDParameters_s3Admissible.q0Admissible
  have hradius : scatDecayRate P ≤ P.lamInf :=
    publicLDParameters_scatDecayRate_le_lamInf
  refine ⟨bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W,
    bridgeDelta0_pos d (publicQ M0) (publicQ_spec hM0)
      (publicLamEq_pos (hlam2.trans hlam21) hlam10) C_W, ?_⟩
  intro B hB hBsmall
  obtain ⟨KF, threshold, hKF, hthreshold, hconstruct⟩ :=
    exists_sourceConstruction_independent hd hslo hshi hlam2 hlam21 hlam10
      hM0 hmCompletion hmM0 hCW hB hBsmall
  let C := sourceConclusionConst d P KF C_W
    (bridgeC_f0 d (publicQ M0) (publicLamEq lam0 lam1) B)
    (publicLamEq lam0 lam1) threshold lam0 B
  have hcost := sourceConstructionCost_pos d P
  refine ⟨threshold / sourceConstructionCost d P, C, div_pos hthreshold hcost,
    sourceConclusionConst_pos P _ _ _ _ _ _ _, ?_⟩
  intro K L hK hL hbudget W hW0 hWconj hW f0 f0hat hf0real hsynth hfinite hsum
    u a D hsize hzero
  obtain ⟨hfin, hmom, ⟨R⟩⟩ :=
    hconstruct W hW hWconj f0 f0hat hf0real hsynth hfinite hsum u a D hsize
  have D' : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a := by
    simpa only [hfloor, P, publicLDParameters_lam1, publicLDParameters_s] using D
  have hsizeEq : IndepMV.sourceDatumSize D' = IndepMV.sourceDatumSize D := by
    simp only [IndepMV.sourceDatumSize, hfloor, P, publicLDParameters_lam1,
      publicLDParameters_s]
  have hnegW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖(-W) k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)) := by
    intro k hk
    simpa only [Pi.neg_apply, norm_neg, IndepMV.freqNorm_eq_latticeNorm] using hW k hk
  have hnegConj : ∀ k : LatticeVec d, (-W) (-k) = conj ((-W) k) := by
    intro k
    simp only [Pi.neg_apply, map_neg, hWconj k]
    rfl
  have hsmall : sourceConstructionCost d P * IndepMV.sourceDatumSize D' ≤ threshold := by
    rw [hsizeEq, mul_comm]
    exact (le_div_iff₀ hcost).mp hsize
  by_cases hz : IndepMV.sourceDatumSize D' = 0
  · have hu := D'.eq_zero_of_sourceDatumSize_eq_zero hz
    have hc := R.mvConclusion_zero D' hu (by rw [hfloor]; omega) hq0 hshi hsstar
      hM0nat ((hlam2.trans hlam21).trans hlam10) hfin
      (q := d / 2 + 1) (by omega) (by omega) (by rw [hfloor]; omega)
      hf0real hCW hnegW hnegConj hK hL C
    have hzD : IndepMV.sourceDatumSize D = 0 := hsizeEq.symm.trans hz
    simpa only [neg_neg, hfloor, P, publicLDParameters_s, publicLDParameters_lam1,
      publicLDParameters_lam2, hzD] using hc
  · have hpos : 0 < IndepMV.sourceDatumSize D' :=
      lt_of_le_of_ne (IndepMV.sourceDatumSize_nonneg D') (Ne.symm hz)
    have hc := R.mvConclusion_positive D' (by rwa [hfloor]) hq0 hshi hsstar
      (by rwa [hfloor]) hlam10 hfin hmom hK hL (by rwa [hfloor])
      hf0real hCW hnegW hnegConj hzero hKF hpos le_rfl hsmall hradius
    change IndepMV.MVConclusion d (-(-W)) P.s P.lam1 P.lam2 (Nat.floor P.m) K L
      C (IndepMV.sourceDatumSize D') f0 u at hc
    rw [hsizeEq] at hc
    simpa only [neg_neg, hfloor, P, publicLDParameters_s, publicLDParameters_lam1,
      publicLDParameters_lam2] using hc

end
end LandauDamping.Limit
