import Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel

/-!
# Tests for PP-13: one-loop Yang–Mills coefficient from the heat kernel

Explicit Euclidean gamma matrices satisfying the Clifford relation, a nonzero antisymmetric SU(3)
background, and known answers: `F^aF^a = 2` for that background, the adjoint generator entry
`(t^1_A)_{23} = -i f_{123} = -i`, and the SU(3) heat-kernel total `7` for six flavours.
These witness that every hypothesis of `su3_heatKernel_asymptotic_freedom` can hold together.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsOneLoopHeatKernel

open Matrix Coelestis.ParticlePhysics

/-- Euclidean chiral-basis gamma matrices `γ_k = [[0, -iσ_k], [iσ_k, 0]]`, `γ_4 = [[0, 1], [1, 0]]`. -/
noncomputable def euclidGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, -Complex.I; 0, 0, -Complex.I, 0; 0, Complex.I, 0, 0; Complex.I, 0, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0],
    !![0, 0, -Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]]

set_option maxHeartbeats 4000000 in
theorem euclidGamma_clifford (μ ν : Fin 4) :
    euclidGamma μ * euclidGamma ν + euclidGamma ν * euclidGamma μ =
      (2 * if μ = ν then (1 : ℂ) else 0) • 1 := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [euclidGamma] <;> ring_nf

/-- A chromo-electric background in colour direction 1: `F^1_{12} = -F^1_{21} = 1`. -/
def background : Fin 8 → Fin 4 → Fin 4 → ℝ := fun a μ ν =>
  if a = 0 ∧ μ = 0 ∧ ν = 1 then 1 else if a = 0 ∧ μ = 1 ∧ ν = 0 then -1 else 0

theorem background_anti (a : Fin 8) (μ ν : Fin 4) : background a ν μ = -background a μ ν := by
  unfold background
  fin_cases μ <;> fin_cases ν <;> simp <;> split_ifs <;> norm_num

/-- Known answer: `F^aF^a = 2` for this background. -/
theorem background_sq : fieldStrengthSq background = 2 := by
  simp [fieldStrengthSq, background, Fin.sum_univ_eight, Fin.sum_univ_four]
  norm_num

/-- Known answer: `(t^1_A)_{23} = -i f_{123} = -i`. -/
example : su3AdjGen 0 1 2 = -Complex.I := by
  simp [su3AdjGen, su3StructureConst, su3Gen, gellMann_eq, Matrix.trace, Fin.sum_univ_three]
  ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  ring

/-- Known answer: with six flavours the heat-kernel total in this background is `7`
  (`(b₀/2) F^aF^a = (7/2) · 2`). -/
example : oneLoopWeightedA2 su3AdjGen su3Gen euclidGamma background 6 = 7 := by
  rw [su3_oneLoopWeightedA2 euclidGamma euclidGamma_clifford background background_anti,
    background_sq]
  norm_num

/-- Non-vacuity witness: all hypotheses of the headline theorem hold together (six flavours,
  `g₀ = Λ = 1`, `t = 0`), and the conclusion gives asymptotic freedom. -/
example : oneLoopBeta su3AdjointCasimir su3FundamentalIndex 6
    (runningCoupling 1 1 ((11 - 2 * (6 : ℕ) / 3) / 2) 0) < 0 := by
  have hCoeff : ∃ F : Fin 8 → Fin 4 → Fin 4 → ℝ, (∀ a μ ν, F a ν μ = -F a μ ν) ∧
      fieldStrengthSq F ≠ 0 ∧ oneLoopWeightedA2 su3AdjGen su3Gen euclidGamma F 6 =
        (((11 - 2 * (6 : ℕ) / 3) / 2 : ℝ) : ℂ) * fieldStrengthSq F :=
    ⟨background, background_anti, by rw [background_sq]; norm_num,
      su3_oneLoopWeightedA2 euclidGamma euclidGamma_clifford background background_anti 6⟩
  have hPos : 0 < effectiveInvCouplingSq 1 1 ((11 - 2 * (6 : ℕ) / 3) / 2) (Real.exp 0) := by
    simp [effectiveInvCouplingSq]
  exact ((su3_heatKernel_asymptotic_freedom euclidGamma euclidGamma_clifford 6 _ hCoeff 1 1 0
    one_pos hPos).2).2 (by norm_num)

/-- Known answer: the Euclidean `γ_E^4` built from Physlib is Physlib's chiral `γ^0`. -/
example : physlibEuclidGamma 3 = !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  have hMat : physlibEuclidGamma 3 = LinearMap.toMatrix Fermion.Dirac.chiralBasis
      Fermion.Dirac.chiralBasis (Fermion.Dirac.gamma (Sum.inl 0)) := by
    ext i j
    simp [physlibEuclidGamma, physlibEuclidGammaEnd, euclidFactor, euclidIndex,
      LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [hMat, Fermion.Dirac.gamma_toMatrix]

/-- Non-vacuity witness for the Physlib-gamma headline (six flavours, `g₀ = Λ = 1`, `t = 0`). -/
example : oneLoopBeta su3AdjointCasimir su3FundamentalIndex 6
    (runningCoupling 1 1 ((11 - 2 * (6 : ℕ) / 3) / 2) 0) < 0 := by
  have hCoeff : ∃ F : Fin 8 → Fin 4 → Fin 4 → ℝ, (∀ a μ ν, F a ν μ = -F a μ ν) ∧
      fieldStrengthSq F ≠ 0 ∧ oneLoopWeightedA2 su3AdjGen su3Gen physlibEuclidGamma F 6 =
        (((11 - 2 * (6 : ℕ) / 3) / 2 : ℝ) : ℂ) * fieldStrengthSq F :=
    ⟨background, background_anti, by rw [background_sq]; norm_num,
      su3_oneLoopWeightedA2 physlibEuclidGamma physlibEuclidGamma_anticomm background
        background_anti 6⟩
  have hPos : 0 < effectiveInvCouplingSq 1 1 ((11 - 2 * (6 : ℕ) / 3) / 2) (Real.exp 0) := by
    simp [effectiveInvCouplingSq]
  exact ((su3_heatKernel_asymptotic_freedom_physlib 6 _ hCoeff 1 1 0 one_pos hPos).2).2
    (by norm_num)

end CoelestisTest.ParticlePhysics.YangMillsOneLoopHeatKernel
