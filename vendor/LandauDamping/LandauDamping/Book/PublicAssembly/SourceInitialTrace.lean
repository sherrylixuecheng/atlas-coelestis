import LandauDamping.Limit.EpsilonLimit.GlobalSolution
import LandauDamping.Limit.SourceApproximation.InitialIdentification
import LandauDamping.Book.Independent.SourceReconstruction

/-!
# Literal source trace for a varying regularized datum

The regularized initial data need not agree pointwise with one fixed coefficient representative.
Convergence in the coefficient `L²` class identifies the canonical epsilon-limit representative
almost everywhere, which is exactly enough because physical reconstruction respects a.e. equality.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
  PeriodicSynthesis
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {P : LDParameters d}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → MixedCoeffField d d}

namespace GlobalEquationFamily

/-- The global solution has the literal independent source as its perturbation at time zero.

Only `L²` convergence of the varying regularized initial coefficients is required; no common
pointwise representative and no continuity of the source coefficient fibres is assumed. -/
theorem globalClassicalSolution_zero_of_source_eLpNorm_tendsto
    (H : GlobalEquationFamily P)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hlam : 0 < P.lam1) (hs : 0 < P.s)
    (hL2 : Tendsto (fun eps : ℝ => eLpNorm
      (mixedCoeffUncurry (((H.horizon 0).toEpsilonLimitSetup.S eps).a 0 0) -
        mixedCoeffUncurry (a 0)) 2 (coeffMeasure d d))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    H.globalClassicalSolution 0 x v =
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ *
          profileReconstruction (H.equilibrium 0) (0 : X d) v + u x v := by
  have hz : (0 : Fin d → ℕ) ∈ IndepMV.multiIdx d (Nat.floor P.m) := by
    simp [IndepMV.mem_multiIdx]
  have hb : AEStronglyMeasurable (mixedCoeffUncurry (a 0)) (coeffMeasure d d) := by
    rw [coeffMeasure_eq_prod]
    exact (D.finite 0 hz).1
  have hL2one : Tendsto (fun eps : ℝ => eLpNorm
      (mixedCoeffUncurry (((H.horizon 1).toEpsilonLimitSetup.S eps).a 0 0) -
        mixedCoeffUncurry (a 0)) 2 (coeffMeasure d d))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    convert hL2 using 1
    funext eps
    rw [H.hS 1 0 eps 0 0]
  have hae : mixedCoeffUncurry
      ((H.horizon 1).toEpsilonLimitSetup.limitCoeffRep 0) =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (a 0) := by
    apply (H.horizon 1).toEpsilonLimitSetup.limitCoeffRep_zero_ae_of_eLpNorm_tendsto
      (H.horizon 1).toEpsilonLimitSetup.hT0 (a 0)
    · intro eps
      exact ((H.horizon 1).toEpsilonLimitSetup.S eps).hmeas 0 0
    · exact hb
    · exact hL2one
  have hrec := profileReconstruction_congr_ae_coeff hae x v
  have hceil : Nat.ceil (0 : ℝ) + 1 = 1 := by simp
  have hshift : x - (0 : ℝ) • euclideanToX v = x := by simp
  have hf0 : (H.horizon 1).toEpsilonLimitSetup.f0 = H.equilibrium := H.equilibrium_eq 1
  rw [globalClassicalSolution, hceil, EpsilonLimitEquationSetup.classicalSolution, hshift, hf0,
    hrec, mul_add]
  rw [← D.source_eq_reconstruction hlam hs x v]

/-- Pointwise convergence of the regularized initial total-mass mode to zero propagates to the
global bare density trace at every nonnegative time. -/
theorem bareTrace_globalCoeff_zero_of_initial_tendsto
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hqm : q ≤ Nat.floor P.m)
    (hzero : Tendsto (fun eps : ℝ =>
      ((H.horizon 0).toEpsilonLimitSetup.S eps).a 0 0
        (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) :
    bareTrace (H.globalCoeff t) t (0 : LatticeVec d) = 0 := by
  let n : ℕ := Nat.ceil t + 1
  let E := (H.horizon n).toEpsilonLimitSetup
  have hzeroN : Tendsto (fun eps : ℝ =>
      (E.S eps).a 0 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    convert hzero using 1
    funext eps
    exact congrFun (congrFun (H.hS n 0 eps 0 0)
      (0 : LatticeVec d)) (0 : EuclideanSpace ℝ (Fin d))
  have hinit : E.limitCoeffRep 0 (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    exact tendsto_nhds_unique
      (E.regZeroMoment_tendsto_limitCoeffRep ⟨le_rfl, E.hT0⟩ 0 0) hzeroN
  have htE : t ∈ Set.Icc (0 : ℝ) E.T := by
    exact H.mem_Icc_horizonCeil ht
  have hcons : E.limitCoeffRep t (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d)) =
      E.limitCoeffRep 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) := by
    exact (H.horizon n).limitCoeffRep_totalMass_eq_initial htE
  have hval : E.limitCoeffRep t (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d)) = 0 := hcons.trans hinit
  rw [bareTrace_zero_mode, H.globalCoeff_eq_limitCoeffRep hq hqm n ht htE]
  exact hval

end GlobalEquationFamily

end

end LandauDamping.Limit
