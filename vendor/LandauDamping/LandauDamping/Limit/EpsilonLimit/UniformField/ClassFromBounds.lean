import LandauDamping.Limit.EpsilonLimit.InstanceUniform

/-!
# Internal class at the public construction's own solution

The public producer exports a compact-horizon Gevrey envelope and an energy budget.
These already imply the numerical residual on that same solution. Continuity on the
compact horizon supplies boundedness before the real energy supremum is used.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- The residual follows from the existing public window and energy exports. -/
theorem regClassResidual_of_window_energy (P : LDParameters d)
    {eps q0 T M : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (hpm : pmidAdmissible P q0)
    (Q : RegClassQual P eps W q0 S)
    (hconj : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k eta,
      S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta))
    (hgev : ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin (S.a t alpha))
    (hf0mid : xmidNorm P q0 (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M)
    (hf0low : xlowNorm P (q0 + 1) (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M)
    (henergy : Ener_eps P (fun t alpha => mixedCoeffUncurry (S.a t alpha)) T ≤ M) :
    RegClassResidual P eps W q0 T M S := by
  have hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤ := by
    intro t ht alpha ha
    obtain ⟨lwin, Gwin, hlwin, hwin⟩ := hgev t
    exact weightedCoeffSq_ne_top_of_gevBound_sameExponent P
      (lt_of_le_of_lt (lam_le_lam_zero P ht) hlwin) (hwin t ⟨ht, le_rfl⟩ alpha ha)
  have hbdd : BddAbove (EnergyBootstrap.enerFun P
      (fun t alpha => mixedCoeffUncurry (S.a t alpha)) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_enerFun_of_solution P S hgev).mono
        (fun _ ht => ht.1))).bddAbove
  have hsum : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P t (mixedCoeffUncurry (S.a t alpha)) ≤ M := by
    intro t ht
    change EnergyBootstrap.enerFun P
      (fun t alpha => mixedCoeffUncurry (S.a t alpha)) t ≤ M
    exact enerFun_le_of_Ener_eps_le P
      (fun t alpha => mixedCoeffUncurry (S.a t alpha)) hbdd henergy ht
  refine regClassResidual_of_qual P hpm Q hconj ?_ hf0mid hf0low ?_ hsum ?_ ?_
  · simpa only [max_eq_left htrace] using hfin
  · intro t ht
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro alpha ha
        rw [mem_multiIndexLeDeg] at ha ⊢
        omega)
      (fun alpha _ _ => gevreyNormB_nonneg P t _)) (hsum t ht)
  · intro t ht
    exact le_trans (Finset.sum_le_sum fun alpha ha =>
      sobolevNormQ_le_gevreyNormB P t hpm.q0_add_one_le (hfin t ht.1 alpha ha))
      (hsum t ht)
  · intro t ht
    exact le_trans (Finset.sum_le_sum fun alpha ha =>
      sobolevNormQ_le_gevreyNormB P t hpm.pmid_le (hfin t ht.1 alpha ha))
      (hsum t ht)

/-- Kernel regularity upgrades the same-family residual to the complete internal class. -/
theorem regClass_of_window_energy (P : LDParameters d)
    {eps q0 T M C_W gamma : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W)
    (heps : 0 < eps) (htrace : d / 2 + 2 ≤ Nat.floor P.m)
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = conj (W k))
    (Q : RegClassQual P eps W q0 S)
    (hconj : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k eta,
      S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta))
    (hvel : ∀ t ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (S.a t))
    (hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (hgev : ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin (S.a t alpha))
    (hf0mid : xmidNorm P q0 (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M)
    (hf0low : xlowNorm P (q0 + 1) (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M)
    (henergy : Ener_eps P (fun t alpha => mixedCoeffUncurry (S.a t alpha)) T ≤ M) :
    RegClass P eps W q0 T M C_W gamma N S := by
  have R := regClassResidual_of_window_energy P S htrace hq0.pmidAdmissible Q
    hconj hgev hf0mid hf0low henergy
  have hq : d < 2 * Nat.floor P.m := by omega
  exact regClass_of_globalData P heps hq hq0.q0Admissible hN hCW hgam hW hWconj
    hvel hareg (s3RegX_low_of_regClassResidual P R hareg)
    (s3RegX_mid_of_regClassResidual P hq0 R hareg) R

end

end LandauDamping.Limit
