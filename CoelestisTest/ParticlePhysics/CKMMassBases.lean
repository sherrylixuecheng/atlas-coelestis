import Coelestis.ParticlePhysics.CKMMassBases

open Coelestis.ParticlePhysics

open Matrix

example : ckmFromMassBases (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 =
    -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [ckmFromMassBases]

example : ckmFromMassBases (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 ∈
    Matrix.unitaryGroup (Fin 2) ℂ := by
  apply ckm_from_mass_bases_unitary
  · apply Matrix.mem_unitaryGroup_iff.mpr
    simp
  · simp

/-! Genuine mixing: the down-type basis is the real rotation with cos θ = 3/5 and
sin θ = 4/5 (θ = arctan (4/3), not a multiple of π/2), and the up-type basis is
the identity. -/

/-- Rotation with cos θ = 3/5, sin θ = 4/5. -/
private noncomputable def rot34 : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

private theorem rot34_unitary : rot34 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot34, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀,
      map_ofNat, map_neg] <;> norm_num

/-- First and second mass-basis column vectors. -/
private def e₀ : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
private def e₁ : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]

/-- The CKM matrix is unitary and has the nonzero off-diagonal entry −sin θ = −4/5. -/
example : ckmFromMassBases 1 rot34 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ckmFromMassBases 1 rot34 0 1 = -4 / 5 := by
  refine ⟨ckm_from_mass_bases_unitary (Submonoid.one_mem _) rot34_unitary, ?_⟩
  simp [ckmFromMassBases, rot34]

/-- Charged current between the first up-type and second down-type mass states:
the weak-basis overlap equals the CKM entry V₀₁ = −4/5. -/
example :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) * e₀)ᴴ * (rot34 * e₁) =
        e₀ᴴ * (ckmFromMassBases 1 rot34 * e₁) ∧
      (e₀ᴴ * (ckmFromMassBases 1 rot34 * e₁)) 0 0 = -4 / 5 := by
  refine ⟨ckm_charged_current 1 rot34 e₀ e₁, ?_⟩
  simp [ckmFromMassBases, rot34, e₀, e₁, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
