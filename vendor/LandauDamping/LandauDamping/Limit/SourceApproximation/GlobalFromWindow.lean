import LandauDamping.Limit.SourceApproximation.VaryingWindow
import LandauDamping.Limit.SourceApproximation.VaryingClassFamily
import LandauDamping.Limit.EpsilonLimit.GlobalVaryingDatum

/-! # A global varying-datum family from a positive scale window

The analytic construction only exists on a punctured scale window. Zero padding totalizes it
without changing its germ at zero, after which the existing varying-datum global constructor
applies directly.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A complete class family on one positive scale window produces a global equation family.
The returned horizon families agree with the original solutions throughout that window. -/
theorem exists_globalEquationFamily_of_varyingDatum_window (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma epsMax epsBudget KF epsStar : ℝ} {N : ℕ}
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
    (lam' : ℝ → ℝ)
    (hepsMax : 0 < epsMax)
    (E : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
      VaryingClassExports P (q0 := q0) (C_W := C_W) (gamma := gamma) (N := N)
        W (fapp := fapp eps) EC (lam' eps) KF epsStar epsBudget eps (S eps))
    (hmeasApp : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        AEStronglyMeasurable (mixedCoeffUncurry (fapp eps alpha)) (coeffMeasure d d))
    (hfinApp : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fapp eps alpha)) ≠ ⊤)
    (hmeasSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fsource alpha)) (coeffMeasure d d))
    (hfinSource : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fsource alpha)) ≠ ⊤)
    (happ : Tendsto (fun eps : ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry (fapp eps alpha - fsource alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ (H : GlobalEquationFamily P) (Sp : ∀ eps : ℝ, RegProfileSolution P eps W),
      (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.W = W)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.q0 = q0)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M =
            regUniformConst d P q0 C_W EC.C_f0 EC.lam0 epsBudget f0)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.C_W = C_W)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.gamma = gamma)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.N = N)
        ∧ (∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.f0 = f0)
        ∧ (∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
            ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (Sp eps).a t alpha)
        ∧ (∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, Sp eps = S eps)
        ∧ (∀ eps, eps ∉ Set.Ioc (0 : ℝ) epsMax → ∀ t alpha,
            (Sp eps).a t alpha = 0)
        ∧ (∀ eps t, IsVelocityMomentFamily ((Sp eps).a t))
        ∧ (∀ eps t k, ContDiff ℝ ∞
            (fun zeta : X d ↦ (Sp eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps Twin, ∃ lwin Gwin, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin ((Sp eps).a t alpha) ∧
              GevBound lwin P.s Gwin
                (regProfileRhs eps W (Sp eps).f0 t ((Sp eps).a t) alpha)) := by
  classical
  have hf0 : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, (S eps).f0 = f0 :=
    fun eps heps => (E eps heps).hf0
  obtain ⟨Sp, hSpf0, hSpwin, hSpzero, hSpclass, hSpvel, hSpreg, hSpconj, hSpgev⟩ :=
    exists_padded_regClassFamily_of_window P hepsMax EC S hf0
      (fun T hT eps heps => (E eps heps).hclass T hT)
      (fun eps heps => (E eps heps).hvel)
      (fun eps heps => (E eps heps).hareg)
      (fun eps heps => (E eps heps).hconj)
      (fun eps heps => (E eps heps).hgev)
  let fpad : ℝ → (Fin d → ℕ) → MixedCoeffField d d := fun eps =>
    if eps ∈ Set.Ioc (0 : ℝ) epsMax then fapp eps else 0
  have hSpinit : ∀ eps : ℝ, 0 < eps → ∀ alpha,
      (Sp eps).a 0 alpha = fpad eps alpha := by
    intro eps heps alpha
    by_cases hw : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hSpwin eps hw, (E eps hw).hinit alpha]
      simp only [fpad, if_pos hw]
    · rw [hSpzero eps hw 0 alpha]
      simp only [fpad, if_neg hw, Pi.zero_apply]
  have hmeasPad : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (fpad eps alpha)) (coeffMeasure d d) := by
    intro eps heps alpha halpha
    by_cases hw : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · simpa only [fpad, if_pos hw] using hmeasApp eps hw alpha halpha
    · simp only [fpad, if_neg hw, Pi.zero_apply]
      exact aestronglyMeasurable_const
  have hfinPad : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (fpad eps alpha)) ≠ ⊤ := by
    intro eps heps alpha halpha
    by_cases hw : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · simpa only [fpad, if_pos hw] using hfinApp eps hw alpha halpha
    · simp only [fpad, if_neg hw, Pi.zero_apply]
      change weightedCoeffSq (sobolevWeight q0) (0 : CoeffIndex d d → ℂ) ≠ ⊤
      rw [weightedCoeffSq_zero]
      exact ENNReal.zero_ne_top
  have happPad : Tendsto (fun eps : ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry (fpad eps alpha - fsource alpha)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply happ.congr'
    filter_upwards [Ioc_mem_nhdsGT hepsMax] with eps heps
    simp only [fpad, if_pos heps]
  obtain ⟨H, hWout, hqout, hTout, hMout, hCWout, hgamout, hNout, hf0out,
      _hinitout, hSpout⟩ :=
    exists_globalEquationFamily_of_varyingDatum P hq hq0 hN hCW hgam W hW hWconj
      fpad fsource EC Sp hSpf0 hSpinit (fun eps _ => hSpreg eps)
      (fun eps _ => hSpvel eps) (fun eps _ => hSpgev eps) (fun eps _ => hSpconj eps)
      hmeasPad hfinPad hmeasSource hfinSource happPad
      (regUniformConst d P q0 C_W EC.C_f0 EC.lam0 epsBudget f0)
      (fun T hT eps heps => (hSpclass T hT eps heps).residual)
  exact ⟨H, Sp, hWout, hqout, hTout, hMout, hCWout, hgamout, hNout, hf0out,
    hSpout, hSpwin, hSpzero, hSpvel, hSpreg, hSpgev⟩

end

end LandauDamping.Limit
