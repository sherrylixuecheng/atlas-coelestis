import Coelestis.Elasticity.VonMisesFiveSlipSystems

/-!
# Tests for the von Mises five-slip-system condition (fcc)

1. **Known answer (coplanar dependence).** The three directions on the `(111)` plane sum to zero, so
   the Schmid tensors of systems `0, 1, 2` sum to zero; three coplanar systems are dependent.
2. **Known answer (resolved shear stress).** Unit uniaxial tension along `[001]` resolves to
   `s₂ n₂ = (−1)(1) = −1` on system `(111)[01̄1]`.
3. **Non-vacuity of the corollary.** The hydrostatic stress `σ = 1` is symmetric, has zero deviator,
   and so has zero resolved shear stress on all 12 systems. Uniaxial tension is symmetric with a
   nonzero resolved shear stress, so its deviator is nonzero.
4. **Membership.** The pure-shear deviator `diag(1, −1, 0)` lies in the traceless symmetric space.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity Matrix

/-- Coplanar systems are dependent: the three Schmid tensors on `(111)` sum to zero. -/
private theorem fccSchmid_plane0_sum : fccSchmid 0 + fccSchmid 1 + fccSchmid 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fccSchmid, fccSlipDir, fccSlipNormal, vecMulVec_apply] <;> norm_num

/-- Uniaxial tension along `[001]` on system `(111)[01̄1]`. -/
private theorem resolvedShearStress_uniaxial001_system0 :
    resolvedShearStress (uniaxialStress 1 ![0, 0, 1]) (fccSlipDir 0) (fccSlipNormal 0) = -1 := by
  simp [resolvedShearStress, uniaxialStress, fccSlipDir, fccSlipNormal, dotProduct, mulVec,
    vecMulVec_apply, Fin.sum_univ_three] <;> norm_num

/-- Known answer: the hydrostatic stress `1` has zero deviator. -/
private theorem stressDeviator_one : stressDeviator (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stressDeviator, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> norm_num

/-- Non-vacuity witness: a symmetric stress satisfying the corollary's hypothesis, for which all 12
resolved shear stresses vanish. -/
example : ∀ α : Fin 12,
    resolvedShearStress (1 : Matrix (Fin 3) (Fin 3) ℝ) (fccSlipDir α) (fccSlipNormal α) = 0 :=
  (resolvedShearStress_fcc_eq_zero_iff 1 transpose_one).mpr stressDeviator_one

/-- Uniaxial tension is not hydrostatic: its deviator is nonzero. -/
example : stressDeviator (uniaxialStress 1 ![0, 0, 1]) ≠ 0 := by
  intro hDev
  have hSymm : (uniaxialStress 1 ![0, 0, 1])ᵀ = uniaxialStress 1 ![0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uniaxialStress, vecMulVec_apply]
  have h := (resolvedShearStress_fcc_eq_zero_iff _ hSymm).mpr hDev 0
  rw [resolvedShearStress_uniaxial001_system0] at h
  norm_num at h

/-- Pure shear `diag(1, −1, 0)` is traceless symmetric. -/
example : (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ∈ tracelessSymmetric := by
  rw [mem_tracelessSymmetric]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace, Fin.sum_univ_three]

/-- The dimension count: five, and no four systems suffice. -/
example : Module.finrank ℝ tracelessSymmetric = 5 := finrank_tracelessSymmetric

example : Submodule.span ℝ (Set.range (fccSchmid ∘ ![0, 1, 3, 4])) ≠ tracelessSymmetric :=
  fccSchmid_four_not_span _

end Coelestis.Elasticity.Test
