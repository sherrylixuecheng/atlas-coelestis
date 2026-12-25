import Coelestis.ParticlePhysics.YangMillsModeGaussian

/-!
# Tests for PP-13: rotation-invariant sector heat trace, finite Gaussians and the running coupling

Witnesses: an antisymmetric block field and the rotation by the identity satisfy the hypotheses
of the rotation and normal-form theorems; a positive diagonal family `λ = (1, 2)` satisfies those
of the Gaussian theorems. Known answers: with no field the sector heat trace is `e^{se}/(4πs)²`;
the normalised Gaussian integral of `λ = (1, 1)` has `-log = 0` and that of `λ = (1, 4)` has
`-log = log 2`; the explicit running coupling equals `g₀` at `μ = Λ`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsModeGaussian

open Matrix Coelestis.ParticlePhysics

/-- Rotation by the identity is orthogonal; the rotation theorem applies to a block field. -/
example (e s : ℝ) : sectorHeatTrace ((1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * twoPlaneBlock 1 2 * 1) e s =
    sectorHeatTrace (twoPlaneBlock 1 2) e s :=
  sectorHeatTrace_rotation _ _ (by simp) e s

/-- The normal-form hypothesis holds for a block field. -/
example (e : ℝ) : ∃ b c : ℝ, ∀ s, sectorHeatTrace (twoPlaneBlock 1 2) e s =
    planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) :=
  sectorHeatTrace_eq_normalForm _ (by
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [twoPlaneBlock]) e

/-- No field: the heat-trace density is the free one, `e^{se}/(4πs)²`. -/
example (e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock 0 0) e s = 1 / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  rw [sectorHeatTrace_block]
  simp [planeFactor]

/-- A positive diagonal family satisfies the Gaussian hypotheses. -/
example : Filter.Tendsto (fun p : ℝ × ℝ =>
      ∑ i, (modeWeight (![1, 2] i) p.1 p.2 - modeWeight 1 p.1 p.2))
    ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop)
    (nhds (-Real.log ((∫ x : Fin 2 → ℝ, Real.exp (-(x ⬝ᵥ (diagonal ![1, 2] *ᵥ x)) / (2 * 1))) /
      Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin 2))))) :=
  truncated_modeWeights_gaussian _ (by intro i; fin_cases i <;> norm_num)

/-- Unit eigenvalues: the normalised Gaussian integral is `1`, so `-log = 0`. -/
example : -Real.log ((∫ x : Fin 2 → ℝ, Real.exp (-(x ⬝ᵥ (diagonal ![1, 1] *ᵥ x)) / (2 * 1))) /
      Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin 2))) = 0 := by
  rw [gaussian_diagonal_neg_log _ (by intro i; fin_cases i <;> norm_num)]
  simp

/-- Eigenvalues `1, 4`: `-log = ½ log 4 = log 2`. -/
example : -Real.log ((∫ x : Fin 2 → ℝ, Real.exp (-(x ⬝ᵥ (diagonal ![1, 4] *ᵥ x)) / (2 * 1))) /
      Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin 2))) = Real.log 2 := by
  rw [gaussian_diagonal_neg_log _ (by intro i; fin_cases i <;> norm_num)]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp [Fin.sum_univ_two, h4]

/-- The explicit running coupling takes the value `g₀ = 1` at the matching scale. -/
example : oneLoopRunning 1 2 7 2 = 1 :=
  (oneLoopRunning_solves 1 2 7 one_pos two_pos).1

end CoelestisTest.ParticlePhysics.YangMillsModeGaussian
