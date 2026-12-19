import LandauDamping.Book.PublicAssembly.SourcePublic
import LandauDamping.Physical.IndependentEquilibriumInput

/-! # Uniform construction from the independent finite source assumptions -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox
open scoped ComplexConjugate

noncomputable section
variable {d : ℕ}

/-- The independent equilibrium and datum assumptions supply a uniform construction. The
internal potential is `-W`, as required by the public positive `i k W` field convention.
The canonical equilibrium licences are conclusions, not additional input hypotheses. -/
theorem exists_sourceConstruction_independent
    {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ))
    (hmCompletion : completionMomentOrder d ≤ m) (hmM0 : m ≤ M0)
    {C_W deltaCap : ℝ} (hCW : 0 < C_W) (hcap : 0 ≤ deltaCap)
    (hcapSmall : deltaCap ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W) :
    let P := publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion)
    ∃ KF epsStar, 0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (W : LatticeVec d → ℂ),
        (∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * IndepMV.freqNorm k ^ (-(2 : ℝ))) →
        (∀ k, W (-k) = conj (W k)) →
        ∀ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
          (f0hat : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
          (∀ v, conj (f0 v) = f0 v) →
          IndepMV.IsVelMomentSynthesisOn M0 f0hat f0 →
          (∀ alpha ∈ IndepMV.multiIdx d M0, IndepMV.FiniteAnalyticCoeff lam0 (f0hat alpha)) →
          (∑ alpha ∈ IndepMV.multiIdx d M0, IndepMV.analyticVelNorm lam0 (f0hat alpha))
            ≤ deltaCap →
          ∀ (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
            (a : (Fin d → ℕ) → MixedCoeffField d d)
            (D : IndepMV.SourceDatum m lam1 s u a),
            IndepMV.sourceDatumSize D ≤ epsStar / sourceConstructionCost d P →
            ∃ (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
              (hmom : physicalMomentSum M0 lam0
                (analyticMomentFamilyOfSchwartz (velocityDilate f0)) ≤ deltaCap),
              Nonempty (SourceConstruction P (-W) (velocityDilate f0)
                (publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi
                  hlam2pos hlam21 hlam10 hM0 (oldMomentBound_of_completion hmCompletion)
                  (-W) C_W deltaCap (velocityDilate f0) hfin hmom hcapSmall)
                KF epsStar u) := by
  dsimp only
  obtain ⟨KF, epsStar, hKF, heps, hconstruct⟩ := exists_sourceConstruction_public_uniform
    hd hs_lo hs_hi hlam2pos hlam21 hlam10 hM0 hmCompletion hmM0 hCW hcap hcapSmall
  refine ⟨KF, epsStar, hKF, heps, ?_⟩
  intro W hW hWconj f0 f0hat hreal hsynth hfinite hsum u a D hsize
  have hlam0 : 0 < lam0 := (hlam2pos.trans hlam21).trans hlam10
  have hfin := IndepMV.analyticProfileL2_velocityDilate_of_isVelMomentSynthesisOn
    f0 f0hat hsynth hfinite hlam0
  have hmom : physicalMomentSum M0 lam0
      (analyticMomentFamilyOfSchwartz (velocityDilate f0)) ≤ deltaCap := by
    rw [IndepMV.physicalMomentSum_velocityDilate_eq_analyticVelNorm_sum
      f0 f0hat hsynth hfinite hlam0]
    exact hsum
  have hnegW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖(-W) k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)) := by
    intro k hk
    have hfreq := IndepMV.freqNorm_eq_latticeNorm k
    simpa only [Pi.neg_apply, norm_neg, hfreq] using hW k hk
  have hnegConj : ∀ k : LatticeVec d, (-W) (-k) = conj ((-W) k) := by
    intro k
    simp only [Pi.neg_apply, map_neg, hWconj k]
  exact ⟨hfin, hmom, hconstruct (-W) hnegW hnegConj f0 hfin hmom
    (IndepMV.analyticMomentFamily_velocityDilate_zero_conjRefl f0 hreal) u a D hsize⟩

end
end LandauDamping.Limit
