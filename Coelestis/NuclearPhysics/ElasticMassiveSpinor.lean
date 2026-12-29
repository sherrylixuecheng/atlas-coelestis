import Coelestis.NuclearPhysics.ElasticElectronSpinSum

/-!
# NP-21 · Physical spin completeness for the massive target

A positive-energy on-shell momentum of mass `M > 0` admits two normalized
positive-energy Dirac spinors in the same Physlib chiral basis as the lepton.
Take the two rest spin columns `R = [I; I]` and apply
`(p̸ + M) / √(2(p⁰ + M))`. The Dirac equation and the two outer-product
identities follow from `p̸² = M²` and `{p̸,γ⁰} = 2p⁰`.

This is the free external-state completeness needed for the spin-half
Born tensor. The electromagnetic vertex and form factors are separate
inputs. Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Coelestis.ParticlePhysics
open scoped Lorentz.Vector Matrix

namespace Coelestis.NuclearPhysics

/-- A physical covariantly normalized massive Dirac spin pair, stored in columns. -/
noncomputable def ElasticMassiveSpinPair (M : ℝ) (p : Lorentz.Vector)
    (U : Matrix (Fin 4) (Fin 2) ℂ) : Prop :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  partonSlash p * U = M • U ∧
    Uᴴ * U = (2 * p (Sum.inl 0)) • 1 ∧
    U * Uᴴ * G = partonSlash p + M • 1

/-- The two rest spin columns of the chiral representation, each of squared norm two. -/
def elasticMassiveRestSpinors : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 1, 0; 0, 1]

/-- Project the rest columns to the future mass shell, with covariant normalization. -/
noncomputable def elasticMassiveSpinors (M : ℝ) (p : Lorentz.Vector) :
    Matrix (Fin 4) (Fin 2) ℂ :=
  (Real.sqrt (2 * (p (Sum.inl 0) + M)))⁻¹ •
    ((partonSlash p + M • 1) * elasticMassiveRestSpinors)

private theorem elastic_massive_spinors_matrix (G S : Matrix (Fin 4) (Fin 4) ℂ)
    (R : Matrix (Fin 4) (Fin 2) ℂ) (M E : ℝ) (hM : 0 < M) (hE : 0 < E)
    (hG2 : G * G = 1) (hGadj : Gᴴ = G) (hGR : G * R = R)
    (hRR : R * Rᴴ = 1 + G) (hRR' : Rᴴ * R = (2 : ℝ) • 1)
    (hS2 : S * S = M ^ 2 • 1) (hTime : S * G + G * S = (2 * E) • 1)
    (hDiracAdj : (G * S)ᴴ = G * S) :
    let P := S + M • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let D := 2 * (E + M)
    let U := (Real.sqrt D)⁻¹ • (P * R)
    S * U = M • U ∧ Uᴴ * U = (2 * E) • 1 ∧ U * Uᴴ * G = P := by
  intro P D U
  let c := (Real.sqrt D)⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : c * c = D⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, Real.mul_self_sqrt hD.le]
  have hRG : Rᴴ * G = Rᴴ := by
    have h := congrArg Matrix.conjTranspose hGR
    rwa [Matrix.conjTranspose_mul, hGadj] at h
  have hSadj : Sᴴ = G * S * G := by
    have h := hDiracAdj
    rw [Matrix.conjTranspose_mul, hGadj] at h
    calc
      Sᴴ = (Sᴴ * G) * G := by rw [Matrix.mul_assoc, hG2, Matrix.mul_one]
      _ = G * S * G := by rw [h]
  have hGScalar : G * (M • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * G = M • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hG2]
  have hPadj : Pᴴ = G * P * G := by
    simp only [P, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hSadj, Matrix.mul_add, Matrix.add_mul, hGScalar]
  have hSP : S * P = M • P := by
    simp only [P, Matrix.mul_add, hS2, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul]
    module
  have hOpp : (M • (1 : Matrix (Fin 4) (Fin 4) ℂ) - S) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hSP, sub_self]
  have hP2 : P * P = (2 * M) • P := by
    calc
      _ = (S + M • 1) * P := rfl
      _ = _ := by rw [Matrix.add_mul, hSP, Matrix.smul_mul, Matrix.one_mul, ← add_smul]; module
  have hPGP : P * G * P = (2 * E) • P := by
    have hPG : P * G = S * G + G * (M • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      simp only [P, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
    calc
      _ = (S * G + G * S) * P + G * ((M • 1 - S) * P) := by rw [hPG]; noncomm_ring
      _ = _ := by rw [hOpp, Matrix.mul_zero, add_zero, hTime, Matrix.smul_mul, Matrix.one_mul]
  have hSandwich : Rᴴ * S * R + Rᴴ * S * R = (2 * E) • (Rᴴ * R) := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => Rᴴ * A * R) hTime
    have hL : Rᴴ * (S * G) * R = Rᴴ * S * R := by
      simp only [Matrix.mul_assoc, hGR]
    have hR : Rᴴ * (G * S) * R = Rᴴ * S * R := by
      rw [← Matrix.mul_assoc, hRG]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hL, hR] using h
  have hRPR : Rᴴ * P * R = D • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hRS : Rᴴ * S * R = (2 * E) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc
        _ = (1 / 2 : ℝ) • (Rᴴ * S * R + Rᴴ * S * R) := by module
        _ = _ := by rw [hSandwich, hRR']; module
    simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hRS, hRR', D]
    module
  have hUnscaledNorm : (P * R)ᴴ * (P * R) = (2 * E) • (D • 1) := by
    rw [Matrix.conjTranspose_mul, hPadj]
    calc
      _ = (Rᴴ * G) * (P * G * P) * R := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hRG, hPGP, Matrix.mul_smul, Matrix.smul_mul, hRPR]
  have hUnscaledSum : (P * R) * (P * R)ᴴ * G = D • P := by
    rw [Matrix.conjTranspose_mul, hPadj]
    have hRest : (R * Rᴴ) * G = 1 + G := by
      rw [hRR, Matrix.add_mul, Matrix.one_mul, hG2, add_comm]
    calc
      _ = P * ((R * Rᴴ) * G) * P * (G * G) := by simp only [Matrix.mul_assoc]
      _ = (P + P * G) * P := by
        rw [hRest, hG2, Matrix.mul_one]
        have h : P * (1 + G) = P + P * G := by simp only [Matrix.mul_add, Matrix.mul_one]
        rw [h]
      _ = P * P + P * G * P := Matrix.add_mul _ _ _
      _ = _ := by rw [hP2, hPGP]; dsimp [D]; module
  change S * (c • (P * R)) = M • (c • (P * R)) ∧
    (c • (P * R))ᴴ * (c • (P * R)) = (2 * E) • 1 ∧
    (c • (P * R)) * (c • (P * R))ᴴ * G = P
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hSP, Matrix.smul_mul]
    module
  · rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      hUnscaledNorm, smul_smul, hc, smul_comm (2 * E) D, smul_smul,
      inv_mul_cancel₀ hD.ne', one_smul]
  · rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc, Matrix.smul_mul, hUnscaledSum, smul_smul, inv_mul_cancel₀ hD.ne', one_smul]

set_option maxHeartbeats 800000 in
/-- The explicit columns solve the massive Dirac equation, have norm squared `2p⁰`,
and satisfy the particle spin sum `Σ u ū = p̸ + M`. -/
theorem elastic_massive_spinors_complete (M : ℝ) (p : Lorentz.Vector)
    (hM : 0 < M) (hE : 0 < p (Sum.inl 0)) (hp : ⟪p, p⟫ₘ = M ^ 2) :
    ElasticMassiveSpinPair M p (elasticMassiveSpinors M p) := by
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  let S := partonSlash p
  let R := elasticMassiveRestSpinors
  let E := p (Sum.inl 0)
  have hG2 : G * G = 1 := by
    dsimp only [G]
    rw [← LinearMap.toMatrix_mul, gamma_inl_zero_mul_self, LinearMap.toMatrix_one]
  have hGadj : Gᴴ = G := by
    dsimp only [G]
    rw [gamma_toMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.conjTranspose_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have hGR : G * R = R := by
    dsimp only [G, R]
    rw [gamma_toMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [elasticMassiveRestSpinors, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_two, Matrix.cons_val_three]
  have hRR : R * Rᴴ = 1 + G := by
    dsimp only [G, R]
    rw [gamma_toMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [elasticMassiveRestSpinors, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have hRR' : Rᴴ * R = (2 : ℝ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, elasticMassiveRestSpinors, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have hS2 : S * S = M ^ 2 • 1 := by
    change partonSlash p * partonSlash p = _
    simp only [partonSlash, ← LinearMap.toMatrix_mul, gammaMatrix_mul_self, hp]
    have hMap := (LinearMap.toMatrix chiralBasis chiralBasis).toLinearMap.map_smul_of_tower
      (M ^ 2) (1 : Module.End ℂ Fermion.Dirac)
    change LinearMap.toMatrix chiralBasis chiralBasis (M ^ 2 • 1 : Module.End ℂ Fermion.Dirac) =
      M ^ 2 • LinearMap.toMatrix chiralBasis chiralBasis (1 : Module.End ℂ Fermion.Dirac) at hMap
    rwa [LinearMap.toMatrix_one] at hMap
  have hTime : S * G + G * S = (2 * E) • 1 := by
    have hBasis : partonSlash (Lorentz.Vector.basis (Sum.inl 0)) = G := by
      unfold partonSlash G
      rw [gammaMatrix_basis, minkowskiMatrix.inl_0_inl_0, one_smul]
    have h := parton_slash_anticomm p (Lorentz.Vector.basis (Sum.inl 0))
    simpa only [S, E, hBasis, Lorentz.Vector.minkowskiProduct_basis_right,
      minkowskiMatrix.inl_0_inl_0, one_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.coe_smul] using h
  exact elastic_massive_spinors_matrix G S R M E hM hE hG2 hGadj hGR hRR hRR' hS2 hTime
    (elastic_current_dirac_adjoint p)

end Coelestis.NuclearPhysics
