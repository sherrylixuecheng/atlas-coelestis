import LandauDamping.Limit.EpsilonLimit.GlobalInstance
import LandauDamping.Limit.EpsilonLimit.VaryingDatum

/-!
# Global epsilon limits with varying initial data

This module hoists the varying-datum epsilon-limit constructor through the equation and global
horizon assemblies.  Every horizon is built from the same regularized family, so all existing
global coherence conclusions remain literal equalities.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Pointwise convergence of one retained initial coefficient identifies the proof-free limiting
representative at time zero.  This is deliberately separate from the global constructor:
`xlowNorm` convergence supplies the Cauchy carrier, while a later source approximation theorem
may supply this stronger pointwise pin. -/
theorem EpsilonLimitSetup.limitMomentRep_zero_eq_source_of_tendsto
    {P : LDParameters d} (D : EpsilonLimitSetup P)
    (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (fsource : (Fin d → ℕ) → MixedCoeffField d d)
    (hinit : ∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
      (D.S eps).a 0 alpha = fapp eps alpha)
    (alpha : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (hpoint : Tendsto (fun eps : ℝ => fapp eps alpha k eta)
      (𝓝[>] (0 : ℝ)) (𝓝 (fsource alpha k eta))) :
    D.limitMomentRep alpha 0 k eta = fsource alpha k eta := by
  unfold EpsilonLimitSetup.limitMomentRep
  have htend : Tendsto (fun eps => (D.S eps).a 0 alpha k eta)
      (𝓝[>] (0 : ℝ)) (𝓝 (fsource alpha k eta)) := by
    apply hpoint.congr'
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (congrFun (congrFun (hinit eps heps alpha) k) eta).symm
  exact htend.limUnder_eq

/-- A finite-horizon equation bundle at a varying initial datum.  The analytic class and energy
inputs are derived exactly as for `exists_epsilonLimitEquationSetup_of_family`; only the initial
Cauchy field is discharged through `epsilonLimitSetupOf_varyingDatum`. -/
theorem exists_epsilonLimitEquationSetup_of_varyingDatum (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (fsource : (Fin d → ℕ) → MixedCoeffField d d)
    (EC : EquilibriumClass P W C_W f0)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hSf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hSinit : ∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = fapp eps beta)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    (hSconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
        (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
    (hmeasApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fapp eps alpha)) (coeffMeasure d d))
    (hfinApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fapp eps alpha)) ≠ ⊤)
    (hmeasSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fsource alpha)) (coeffMeasure d d))
    (hfinSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fsource alpha)) ≠ ⊤)
    (happ : Tendsto (fun eps : ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry (fapp eps alpha - fsource alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (T : ℝ) (hT0 : 0 ≤ T) (M : ℝ)
    (hres : ∀ eps : ℝ, 0 < eps → RegClassResidual P eps W q0 T M (S eps)) :
    ∃ Dset : EpsilonLimitEquationSetup P,
      Dset.W = W ∧ Dset.T = T ∧ Dset.q0 = q0 ∧ Dset.C_W = C_W ∧ Dset.M = M
        ∧ Dset.gamma = gamma ∧ Dset.N = N
        ∧ (∀ eps : ℝ, (Dset.S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
            (Dset.S eps).a 0 alpha = fapp eps alpha)
        ∧ (∀ (eps t : ℝ) (alpha : Fin d → ℕ),
            (Dset.S eps).a t alpha = (S eps).a t alpha)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (Dset.S eps).a t 0 (-k) (-eta) = conj ((Dset.S eps).a t 0 k eta)) := by
  classical
  have Cfam : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps) := by
    intro eps heps
    have hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)) :=
      fun t _ k => hSareg eps heps t k
    have R := hres eps heps
    exact regClass_of_globalData P heps hq hq0.q0Admissible hN hCW hgam hW hWconj
      (fun t _ => hSvel eps heps t) hareg
      (s3RegX_low_of_regClassResidual P R hareg)
      (s3RegX_mid_of_regClassResidual P hq0 R hareg) R
  have hener : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps') := by
    intro eps eps' heps heps'
    exact regEnergyInput_of_gevWindowRhs (Cfam eps heps) (Cfam eps' heps')
      ((hSf0 eps).trans (hSf0 eps').symm) (hSgev eps heps) (hSgev eps' heps')
  refine ⟨{ toEpsilonLimitSetup :=
              epsilonLimitSetupOf_varyingDatum P fapp fsource S Cfam hener hSf0 hSinit
                hmeasApp hfinApp hmeasSource hfinSource happ hT0
                (le_refl (regRemConst d P q0 M C_W gamma N))
            equil := ?_
            rhs_intervalIntegrable := ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSf0, hSinit, fun _ _ _ => rfl,
    fun eps heps t k eta => hSconj eps heps t k eta⟩
  · change EquilibriumClass P W C_W ((S 0).f0)
    rw [hSf0 0]
    exact EC
  · intro eps heps t ht alpha halpha k eta
    exact regProfileRhs_intervalIntegrable_of_solution (S eps)
      (hSareg eps heps) (hSgev eps heps) ht.1 halpha k eta

/-- Assemble all integer horizons from one varying-datum scale family.  The returned carrier keeps
the usual kernel, equilibrium, horizon, class-constant and same-family pinnings. -/
theorem exists_globalEquationFamily_of_varyingDatum (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (fsource : (Fin d → ℕ) → MixedCoeffField d d)
    (EC : EquilibriumClass P W C_W f0)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hSf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hSinit : ∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = fapp eps beta)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    (hSconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
        (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
    (hmeasApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fapp eps alpha)) (coeffMeasure d d))
    (hfinApp : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fapp eps alpha)) ≠ ⊤)
    (hmeasSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fsource alpha)) (coeffMeasure d d))
    (hfinSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fsource alpha)) ≠ ⊤)
    (happ : Tendsto (fun eps : ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry (fapp eps alpha - fsource alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (M : ℝ)
    (hres : ∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
      RegClassResidual P eps W q0 T M (S eps)) :
    ∃ H : GlobalEquationFamily P,
      (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.W = W)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.q0 = q0)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.C_W = C_W)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.gamma = gamma)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.N = N)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.f0 = f0)
        ∧ (∀ (n : ℕ) (eps : ℝ), 0 < eps → ∀ alpha : Fin d → ℕ,
            ((H.horizon n).toEpsilonLimitSetup.S eps).a 0 alpha = fapp eps alpha)
        ∧ (∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
            ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha) := by
  classical
  have hTh : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) + 1 := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  choose Dh hDW hDT hDq0 hDCW hDM hDgamma hDN hDf0 hDinit hDS hDconj using
    fun n : ℕ => exists_epsilonLimitEquationSetup_of_varyingDatum P hq hq0 hN hCW hgam
      W hW hWconj fapp fsource EC S hSf0 hSinit hSareg hSvel hSgev hSconj
      hmeasApp hfinApp hmeasSource hfinSource happ ((n : ℝ) + 1) (hTh n) M
      (hres ((n : ℝ) + 1) (hTh n))
  have hfz : ∀ n : ℕ, (Dh n).toEpsilonLimitSetup.f0 = f0 := by
    intro n
    change ((Dh n).toEpsilonLimitSetup.S 0).f0 = f0
    exact hDf0 n 0
  refine ⟨{ horizon := Dh
            cover := ?_
            hW := ?_
            hq0 := ?_
            hC_W := ?_
            hgamma := ?_
            hN := ?_
            hM := ?_
            hS := ?_
            hf0 := ?_
            hconj := ?_ },
    hDW, hDq0, hDT, hDM, hDCW, hDgamma, hDN, hfz, hDinit, hDS⟩
  · intro n
    rw [hDT n]
    linarith
  · intro m n; rw [hDW m, hDW n]
  · intro m n; rw [hDq0 m, hDq0 n]
  · intro m n; rw [hDCW m, hDCW n]
  · intro m n; rw [hDgamma m, hDgamma n]
  · intro m n; rw [hDN m, hDN n]
  · intro m n; rw [hDM m, hDM n]
  · intro m n eps t alpha; rw [hDS m eps t alpha, hDS n eps t alpha]
  · intro m n; rw [hfz m, hfz n]
  · intro n eps heps t k eta
    exact hDconj n eps heps t k eta

/-- Transfer the pointwise initial convergence pin through the global horizon-independent
representative. -/
theorem GlobalEquationFamily.globalMomentRep_zero_eq_source_of_tendsto
    {P : LDParameters d} (H : GlobalEquationFamily P)
    (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (fsource : (Fin d → ℕ) → MixedCoeffField d d)
    (hinit : ∀ (n : ℕ) (eps : ℝ), 0 < eps → ∀ alpha : Fin d → ℕ,
      ((H.horizon n).toEpsilonLimitSetup.S eps).a 0 alpha = fapp eps alpha)
    (alpha : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (hpoint : Tendsto (fun eps : ℝ => fapp eps alpha k eta)
      (𝓝[>] (0 : ℝ)) (𝓝 (fsource alpha k eta))) :
    H.globalMomentRep alpha 0 k eta = fsource alpha k eta := by
  rw [H.globalMomentRep_eq_horizon alpha (le_refl 0) 0]
  exact (H.horizon 0).toEpsilonLimitSetup.limitMomentRep_zero_eq_source_of_tendsto
    fapp fsource (hinit 0) alpha k eta hpoint

end

end LandauDamping.Limit
