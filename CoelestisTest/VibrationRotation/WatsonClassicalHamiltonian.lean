import Coelestis.VibrationRotation.WatsonClassicalHamiltonian

/-!
# Tests for VR-13 · Watson's classical vibration-rotation Hamiltonian

1. **Square-planar breathing mode (non-vacuity).** Four atoms of mass `1/4` at `±e_x`, `±e_y`
   with the totally symmetric breathing mode `c_α = a_α`. The mode is mass-orthonormal, satisfies
   the rotational Eckart condition, and at `Q = 0` the effective inertia tensor is
   `diag(1/2, 1/2, 1)`, which is invertible; so all hypotheses of
   `watson_classical_hamiltonian` hold together.
2. **Known answer for the kinetic energy.** For the square at rest in its reference geometry
   rotating with `ω = e_z`, `T = ½ I_zz = 1/2`.
3. **Known answer for a Coriolis constant.** Two atoms of mass `1/2` whose two mode vectors are
   `e_y` and `e_z` on both atoms have `ζ_01 = e_y × e_z = e_x`.
4. **Planar triatomic with a complete set of modes.** Masses `(1/8, 1/8, 1/4)` at
   `(−2, −1, 0)`, `(0, 1, 0)`, `(1, 0, 0)` (centre of mass at the origin) with the three in-plane
   modes found by exact search. They are mass-orthonormal, carry no momentum, satisfy the Eckart
   condition and, with translations and rotations, span every displacement (explicit projection
   formulas). So all hypotheses of `effectiveInertia_factorization` hold together. The Coriolis
   constant `ζ_12 = e_z` is nonzero, and at `Q = e_1` the Coriolis matrix entry `Λ_z2 = 1` and
   `I' = [[1/2, −1/2, 0], [−1/2, 3/2, 0], [0, 0, 1]]` with determinant `1/2`, so
   `watson_classical_hamiltonian` applies with nonzero Coriolis coupling.
-/

namespace Coelestis.VibrationRotation.WatsonClassicalTest

open Matrix Coelestis.VibrationRotation

/-- Masses of the square-planar test molecule. -/
noncomputable def sqMass : Fin 4 → ℝ := fun _ => 1 / 4

/-- Reference positions `±e_x`, `±e_y`. -/
def sqRef : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]

/-- The breathing mode `c_α = a_α`. -/
def sqMode : Fin 4 → Fin 1 → Fin 3 → ℝ := fun α _ => sqRef α

theorem sq_ortho (k l : Fin 1) :
    ∑ α, sqMass α * (sqMode α k ⬝ᵥ sqMode α l) = if k = l then 1 else 0 := by
  have hkl : k = l := Subsingleton.elim k l
  subst hkl
  simp [sqMass, sqMode, sqRef, Fin.sum_univ_four, dotProduct, Fin.sum_univ_three]
  norm_num

theorem sq_eckart (k : Fin 1) : ∑ α, sqMass α • (sqRef α ⨯₃ sqMode α k) = 0 := by
  simp [sqMode, cross_self]

theorem sq_effectiveInertia :
    effectiveInertia sqMass sqRef sqMode 0 = !![1 / 2, 0, 0; 0, 1 / 2, 0; 0, 0, 1] := by
  have hZeta : ∀ k l : Fin 1, coriolisZeta sqMass sqMode k l = 0 := by
    intro k l
    have hkl : k = l := Subsingleton.elim k l
    subst hkl
    simp [coriolisZeta, cross_self]
  have hΛ : coriolisMatrix sqMass sqMode 0 = 0 := by
    ext i l
    simp [coriolisMatrix]
  rw [effectiveInertia, hΛ, Matrix.zero_mul, sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inertiaTensor, bodyPosition, sqMass, sqRef, Fin.sum_univ_four, dotProduct,
      Fin.sum_univ_three, vecMulVec] <;> norm_num

theorem sq_det_ne_zero : (effectiveInertia sqMass sqRef sqMode 0).det ≠ 0 := by
  rw [sq_effectiveInertia, det_fin_three]
  norm_num

/-- Non-vacuity: every hypothesis of `watson_classical_hamiltonian` holds for the square, so
the theorem applies to it for any angular velocity, normal-coordinate velocity and potential. -/
example (V : (Fin 1 → ℝ) → ℝ) (ω : Fin 3 → ℝ) (Qdot : Fin 1 → ℝ) :
    rovibHamiltonian sqMass sqRef sqMode V 0 ω Qdot =
      (1 / 2) * ((bodyAngularMomentum sqMass sqRef sqMode 0 ω Qdot -
          coriolisMatrix sqMass sqMode 0 *ᵥ vibrationalMomentum sqMass sqRef sqMode 0 ω Qdot) ⬝ᵥ
        ((effectiveInertia sqMass sqRef sqMode 0)⁻¹ *ᵥ
          (bodyAngularMomentum sqMass sqRef sqMode 0 ω Qdot -
            coriolisMatrix sqMass sqMode 0 *ᵥ vibrationalMomentum sqMass sqRef sqMode 0 ω Qdot))) +
      (1 / 2) * (vibrationalMomentum sqMass sqRef sqMode 0 ω Qdot ⬝ᵥ
        vibrationalMomentum sqMass sqRef sqMode 0 ω Qdot) + V 0 :=
  watson_classical_hamiltonian sqMass sqRef sqMode V sq_ortho sq_eckart 0 sq_det_ne_zero ω Qdot

/-- Known answer: the square rotating about `z` at unit rate in its reference geometry has
`T = 1/2`, computed from the atomic velocities. -/
theorem sq_kineticEnergy_rotation :
    rovibKineticEnergy sqMass sqRef sqMode 0 ![0, 0, 1] 0 = 1 / 2 := by
  simp [rovibKineticEnergy, frameVelocity, bodyPosition, bodyVelocity, sqMass, sqRef,
    Fin.sum_univ_four, dotProduct, Fin.sum_univ_three, cross_apply]
  norm_num

/-- Masses of the two-atom Coriolis test. -/
noncomputable def pairMass : Fin 2 → ℝ := fun _ => 1 / 2

/-- Mode `0` moves both atoms along `e_y`, mode `1` along `e_z`. -/
def pairMode : Fin 2 → Fin 2 → Fin 3 → ℝ := fun _ k => if k = 0 then ![0, 1, 0] else ![0, 0, 1]

theorem pair_coriolisZeta : coriolisZeta pairMass pairMode 0 1 = ![1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [coriolisZeta, pairMass, pairMode, cross_apply]

/-! ### Planar triatomic with a complete set of modes -/

/-- Masses of the triatomic test molecule. -/
noncomputable def triMass : Fin 3 → ℝ := ![1 / 8, 1 / 8, 1 / 4]

/-- Reference positions, centred at the origin. -/
def triRef : Fin 3 → Fin 3 → ℝ := ![![-2, -1, 0], ![0, 1, 0], ![1, 0, 0]]

/-- The three in-plane vibrational modes: `triMode α k` is atom `α`'s vector in mode `k`. -/
def triMode : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![-2, -1, 0], ![-1, 0, 0], ![0, -1, 0]],
    ![![0, 1, 0], ![1, -2, 0], ![2, 1, 0]],
    ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0]]]

theorem tri_com : ∑ α, triMass α • triRef α = 0 := by
  ext i; fin_cases i <;> simp [triMass, triRef, Fin.sum_univ_three] <;> norm_num

theorem tri_trans (k : Fin 3) : ∑ α, triMass α • triMode α k = 0 := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [triMass, triMode, Fin.sum_univ_three] <;>
    norm_num

theorem tri_ortho (k l : Fin 3) :
    ∑ α, triMass α * (triMode α k ⬝ᵥ triMode α l) = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [triMass, triMode, Fin.sum_univ_three, dotProduct] <;> norm_num

theorem tri_eckart (k : Fin 3) : ∑ α, triMass α • (triRef α ⨯₃ triMode α k) = 0 := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [triMass, triMode, triRef, Fin.sum_univ_three, cross_apply] <;> norm_num

theorem tri_span (x : Fin 3 → Fin 3 → ℝ) : ∃ t θ : Fin 3 → ℝ, ∃ z : Fin 3 → ℝ,
    ∀ α, x α = t + θ ⨯₃ triRef α + bodyVelocity triMode z α := by
  set ρ : Fin 3 → ℝ := ∑ α, triMass α • (triRef α ⨯₃ x α)
  refine ⟨(2 : ℝ) • ∑ α, triMass α • x α, ![6 * ρ 0 + 2 * ρ 1, 2 * ρ 0 + 2 * ρ 1, ρ 2],
    fun k => ∑ α, triMass α * (triMode α k ⬝ᵥ x α), fun α => ?_⟩
  ext i
  fin_cases α <;> fin_cases i <;>
    simp [ρ, triMass, triMode, triRef, bodyVelocity, Fin.sum_univ_three, cross_apply,
      dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem tri_inertia_det : (inertiaTensor triMass triRef).det ≠ 0 := by
  rw [det_fin_three]
  simp [inertiaTensor, triMass, triRef, Fin.sum_univ_three, dotProduct, vecMulVec]
  norm_num

/-- Non-vacuity of the factorisation hypotheses. -/
example (Q : Fin 3 → ℝ) :
    effectiveInertia triMass triRef triMode Q =
      watsonHalfInertia triMass triRef triMode Q * (inertiaTensor triMass triRef)⁻¹ *
        watsonHalfInertia triMass triRef triMode Q :=
  effectiveInertia_factorization triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart
    tri_span tri_inertia_det Q

/-- Known answer: the Coriolis constant between modes 1 and 2 is `e_z`. -/
theorem tri_zeta : coriolisZeta triMass triMode 1 2 = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [coriolisZeta, triMass, triMode, Fin.sum_univ_three, cross_apply] <;>
    norm_num

/-- At `Q = e_1` the Coriolis matrix entry `Λ_z2` is `1`, so the coupling is nonzero. -/
theorem tri_coriolis_ne_zero : coriolisMatrix triMass triMode ![0, 1, 0] 2 2 = 1 := by
  simp [coriolisMatrix, coriolisZeta, triMass, triMode, Fin.sum_univ_three, cross_apply]
  norm_num

theorem tri_coriolisMatrix :
    coriolisMatrix triMass triMode ![0, 1, 0] = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [coriolisMatrix, coriolisZeta, triMass, triMode, Fin.sum_univ_three, cross_apply] <;>
    norm_num

theorem tri_effectiveInertia :
    effectiveInertia triMass triRef triMode ![0, 1, 0] =
      !![1 / 2, -1 / 2, 0; -1 / 2, 3 / 2, 0; 0, 0, 1] := by
  have hT : (!![0, 0, 0; 0, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [effectiveInertia, tri_coriolisMatrix, hT, mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inertiaTensor, bodyPosition, triMass, triMode, triRef, Fin.sum_univ_three, dotProduct,
      vecMulVec] <;> norm_num

theorem tri_det_ne_zero : (effectiveInertia triMass triRef triMode ![0, 1, 0]).det ≠ 0 := by
  rw [tri_effectiveInertia, det_fin_three]
  norm_num

/-- Non-vacuity with nonzero Coriolis coupling: the Watson Hamiltonian theorem applies to the
triatomic at `Q = e_1`. -/
example (V : (Fin 3 → ℝ) → ℝ) (ω Qdot : Fin 3 → ℝ) :
    rovibHamiltonian triMass triRef triMode V ![0, 1, 0] ω Qdot =
      (1 / 2) * ((bodyAngularMomentum triMass triRef triMode ![0, 1, 0] ω Qdot -
          coriolisMatrix triMass triMode ![0, 1, 0] *ᵥ
            vibrationalMomentum triMass triRef triMode ![0, 1, 0] ω Qdot) ⬝ᵥ
        ((effectiveInertia triMass triRef triMode ![0, 1, 0])⁻¹ *ᵥ
          (bodyAngularMomentum triMass triRef triMode ![0, 1, 0] ω Qdot -
            coriolisMatrix triMass triMode ![0, 1, 0] *ᵥ
              vibrationalMomentum triMass triRef triMode ![0, 1, 0] ω Qdot))) +
      (1 / 2) * (vibrationalMomentum triMass triRef triMode ![0, 1, 0] ω Qdot ⬝ᵥ
        vibrationalMomentum triMass triRef triMode ![0, 1, 0] ω Qdot) + V ![0, 1, 0] :=
  watson_classical_hamiltonian triMass triRef triMode V tri_ortho tri_eckart ![0, 1, 0]
    tri_det_ne_zero ω Qdot

end Coelestis.VibrationRotation.WatsonClassicalTest
