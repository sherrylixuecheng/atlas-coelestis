import LandauDamping.Physical.ReconstructionReal
import LandauDamping.Limit.EpsilonLimit.ConjSym
import LandauDamping.Limit.EpsilonLimit.GlobalSolution

/-! # Reality of the constructed physical solution -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-- A finite-horizon constructed solution is real when its equilibrium and propagated zeroth
coefficient family carry the repository's conjugate reflection symmetry. -/
theorem EpsilonLimitEquationSetup.star_classicalSolution_eq_self
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (hf0conj : conjRefl (D.toEpsilonLimitSetup.f0 0) = D.toEpsilonLimitSetup.f0 0)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta))
    (t : ℝ) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (D.classicalSolution t x v) = D.classicalSolution t x v := by
  have he := star_profileReconstruction_eq_self_of_conjRefl hf0conj (0 : X d) v
  have hp := star_profileReconstruction_eq_self_of_conjRefl
    (D.toEpsilonLimitSetup.limitCoeffRep_conjRefl hconj t)
    (x - t • euclideanToX v) v
  have hnu : (starRingEnd ℂ) ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ =
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [EpsilonLimitEquationSetup.classicalSolution, map_mul, hnu, map_add, he, hp]

/-- The global constructed solution is real at every time.  At negative times its perturbation
coefficient is the existing zero extension, while the common equilibrium remains. -/
theorem GlobalEquationFamily.star_globalClassicalSolution_eq_self
    {P : LDParameters d} (H : GlobalEquationFamily P)
    (hf0conj : conjRefl ((H.horizon 0).toEpsilonLimitSetup.f0 0) =
      (H.horizon 0).toEpsilonLimitSetup.f0 0)
    (t : ℝ) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (H.globalClassicalSolution t x v) = H.globalClassicalSolution t x v := by
  let n := Nat.ceil t + 1
  have hf0n : conjRefl ((H.horizon n).toEpsilonLimitSetup.f0 0) =
      (H.horizon n).toEpsilonLimitSetup.f0 0 := by
    rw [H.hf0 n 0]
    exact hf0conj
  exact (H.horizon n).star_classicalSolution_eq_self hf0n (H.hconj n) t x v

end

end LandauDamping.Limit
