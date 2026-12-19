import Physlib.Relativity.Fermions.Dirac.GammaMatrices
import Physlib.Relativity.SL2C.Basic
import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
import Mathlib.Tactic

/-!
# QF-141 · Lorentz covariance of the Dirac equation

**Theory.** For `A ∈ SL(2, ℂ)` with image `Λ(A)` in the restricted Lorentz group, the spinor
representation `S(A)` on Dirac spinors intertwines the gamma matrices with the vector
representation: `S(A) γ(v) S(A)⁻¹ = γ(Λ(A) v)` for every Lorentz vector `v`, equivalently
`S(A)⁻¹ γ^μ S(A) = Λ(A)^μ_ν γ^ν`. Consequently a plane-wave solution of the Dirac equation is
carried by `ψ ↦ S(A) ψ(Λ(A)⁻¹ ·)` to a plane-wave solution with transformed momentum.

**Setting.** Physlib's Dirac spinors `Fermion.Dirac` (left-handed Weyl ⊕ dual right-handed Weyl,
chiral basis), its representation `Fermion.Dirac.rep : SL(2,ℂ) → End(Dirac)`, which acts by
`A` on the left-handed and `(A⁻¹)ᴴ` on the dual right-handed component; Clifford multiplication
`Fermion.Dirac.gammaMatrix v = v_μ γ^μ` (signature `(+,-,-,-)`); the upper-index gamma
endomorphisms `Fermion.Dirac.gamma μ`; and the covering map `Lorentz.SL2C.toLorentzGroup`, defined by
`X ↦ A X Aᴴ` on Hermitian `2 × 2` matrices in the covariant Pauli basis.

**Assumptions.** None beyond `A ∈ SL(2,ℂ)`. The Dirac equation for a plane wave
`ψ(x) = e^{-i⟪p,x⟫} u` is stated in momentum space, as the amplitude equation
`p̸ u = m u` (hypothesis `hDirac`).

**Proof sketch.** In the chiral basis `S(A) = diag(A, (A⁻¹)ᴴ)` and
`γ(v) = [[0, X(v)], [adj X(v), 0]]`, where `X(v) = v^μ σ'_μ` is the Hermitian matrix of `v`
in the covariant Pauli basis. The upper block transforms as `A X(v) Aᴴ = X(Λ v)` by definition of
the covering map; the lower block transforms as `(A⁻¹)ᴴ adj X(v) A⁻¹ = adj X(Λ v)` because the
adjugate is anti-multiplicative and `adj A = A⁻¹` when `det A = 1`. The component form follows by
applying the vector form to `A⁻¹` on basis vectors and using `Λ⁻¹ = η Λᵀ η`. The plane-wave
statement uses Lorentz invariance of the Minkowski product.

**Not covered.** The differential (position-space) Dirac operator `iγ^μ∂_μ - m` on smooth spinor
fields: Physlib's `Dirac` type carries no topology, so derivatives of Dirac-valued fields are not
available; only the plane-wave/momentum-space form is proved. Parity, time reversal and the
non-orthochronous components of the Lorentz group are not treated.

Catalogue id: QF-141 (direction 37). Builds on RQ-01 (gamma matrices) and SR-14 (SL(2,ℂ) cover).
-/

set_option autoImplicit false

open Matrix MatrixGroups Module
open Fermion Fermion.Dirac
open scoped Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-! ## Auxiliary matrix identities -/

/-- The covariant Pauli matrices are `σ'_μ = η_{μμ} σ_μ` (no sum). The same lemma appears as
`pauliSelfAdjoint'_coe` in `PhyslibAlpha.Particles.QED.LorentzInvariance`; it is restated here to
avoid importing the QED jet algebra. -/
private lemma diracCov_pauliSelfAdjoint'_coe (μ : Fin 1 ⊕ Fin 3) :
    (PauliMatrix.pauliSelfAdjoint' μ).1 = minkowskiMatrix μ μ • PauliMatrix.pauliMatrix μ := by
  fin_cases μ <;> simp [PauliMatrix.pauliSelfAdjoint']

/-- Conjugating a covariant Pauli matrix by `A ∈ SL(2,ℂ)` transforms its index by `Λ(A)`
(after `sl2c_conj_pauliSelfAdjoint'` in `PhyslibAlpha.Particles.QED.LorentzInvariance`). -/
private lemma diracCov_conj_pauliSelfAdjoint' (A : SL(2, ℂ)) (μ : Fin 1 ⊕ Fin 3) :
    A.1 * (PauliMatrix.pauliSelfAdjoint' μ).1 * A.1ᴴ =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 ν μ • (PauliMatrix.pauliSelfAdjoint' ν).1 := by
  have h := congrArg Subtype.val (Lorentz.SL2C.toSelfAdjointMap_basis (M := A) μ)
  simpa only [Lorentz.SL2C.toSelfAdjointMap_apply_coe, PauliMatrix.pauliBasis',
    Module.Basis.coe_mk, AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul] using h

/-- The metric-weighted Pauli sum `X(v) = η_{μμ} v^μ σ_μ` is `v^μ σ'_μ`. -/
private lemma diracCov_upperSum_eq (w : Lorentz.Vector) :
    (∑ μ, (minkowskiMatrix μ μ * w μ) • PauliMatrix.pauliMatrix μ) =
      ∑ μ, w μ • (PauliMatrix.pauliSelfAdjoint' μ).1 := by
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [diracCov_pauliSelfAdjoint'_coe, smul_smul, mul_comm]

/-- Upper chiral block: `A X(v) Aᴴ = X(Λ(A) v)`. -/
private lemma diracCov_upper_block (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    A.1 * (∑ μ, (minkowskiMatrix μ μ * v μ) • PauliMatrix.pauliMatrix μ) * A.1ᴴ =
      ∑ μ, (minkowskiMatrix μ μ * (Lorentz.SL2C.toLorentzGroup A • v) μ) •
        PauliMatrix.pauliMatrix μ := by
  rw [diracCov_upperSum_eq, diracCov_upperSum_eq, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, diracCov_conj_pauliSelfAdjoint',
    Finset.smul_sum, smul_smul, Lorentz.Vector.smul_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ν _ => Finset.sum_congr rfl (fun μ _ => ?_))
  rw [mul_comm]

/-- For `2 × 2` matrices, the lower chiral block `v^μ σ_μ` is the adjugate of the upper block
`η_{μμ} v^μ σ_μ`. -/
private lemma diracCov_lowerSum_eq_adjugate (w : Lorentz.Vector) :
    (∑ μ, w μ • PauliMatrix.pauliMatrix μ) =
      adjugate (∑ μ, (minkowskiMatrix μ μ * w μ) • PauliMatrix.pauliMatrix μ) := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      PauliMatrix.pauliMatrix] <;>
    ring

/-- Lower chiral block: `(A⁻¹)ᴴ adj X(v) A⁻¹ = adj X(Λ(A) v)`. -/
private lemma diracCov_lower_block (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    (A.1⁻¹)ᴴ * (∑ μ, v μ • PauliMatrix.pauliMatrix μ) * A.1⁻¹ =
      ∑ μ, (Lorentz.SL2C.toLorentzGroup A • v) μ • PauliMatrix.pauliMatrix μ := by
  have hAdj : adjugate A.1 = A.1⁻¹ := by
    rw [Matrix.inv_def, SpecialLinearGroup.det_coe, Ring.inverse_one, one_smul]
  rw [diracCov_lowerSum_eq_adjugate v,
    diracCov_lowerSum_eq_adjugate (Lorentz.SL2C.toLorentzGroup A • v),
    ← diracCov_upper_block A v, adjugate_mul_distrib, adjugate_mul_distrib,
    ← adjugate_conjTranspose, hAdj]
  exact Matrix.mul_assoc _ _ _

/-! ## The spinor representation in the chiral basis -/

private lemma diracCov_chiralBasis_repr_castAdd (d : Dirac) (i : Fin 2) :
    chiralBasis.repr d (Fin.castAdd 2 i) = LeftHandedWeyl.basis.repr d.left i := by
  simp only [chiralBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Basis.repr_reindex_apply]
  erw [finSumFinEquiv_symm_apply_castAdd, Basis.prod_repr_inl]

private lemma diracCov_chiralBasis_repr_natAdd (d : Dirac) (i : Fin 2) :
    chiralBasis.repr d (Fin.natAdd 2 i) = DualRightHandedWeyl.basis.repr d.dualRight i := by
  simp only [chiralBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Basis.repr_reindex_apply]
  erw [finSumFinEquiv_symm_apply_natAdd, Basis.prod_repr_inr]

/-- In the chiral basis the spinor representation is block diagonal:
`S(A) = diag(A, (A⁻¹)ᴴ)`. -/
theorem dirac_rep_toMatrix (A : SL(2, ℂ)) :
    LinearMap.toMatrix chiralBasis chiralBasis (Dirac.rep A) =
      (fromBlocks A.1 0 0 (A.1⁻¹)ᴴ).submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
        (finSumFinEquiv (m := 2) (n := 2)).symm := by
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  rw [LinearMap.toMatrix_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases i with a | a <;> rcases j with b | b
  · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, chiralBasis_cast_add,
      Dirac.rep_apply_mk, diracCov_chiralBasis_repr_castAdd, fromBlocks_apply₁₁]
    exact LeftHandedWeyl.rep_apply_basis_repr A b a
  · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, chiralBasis_nat_add,
      Dirac.rep_apply_mk, diracCov_chiralBasis_repr_castAdd, fromBlocks_apply₁₂]
    simp
  · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, chiralBasis_cast_add,
      Dirac.rep_apply_mk, diracCov_chiralBasis_repr_natAdd, fromBlocks_apply₂₁]
    simp
  · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, chiralBasis_nat_add,
      Dirac.rep_apply_mk, diracCov_chiralBasis_repr_natAdd, fromBlocks_apply₂₂,
      conjTranspose_apply]
    exact DualRightHandedWeyl.rep_apply_basis_repr A b a

/-- `S(A⁻¹)` is the inverse of `S(A)`. -/
theorem dirac_rep_mul_rep_inv (A : SL(2, ℂ)) :
    Dirac.rep A * Dirac.rep A⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-! ## Covariance of the gamma matrices -/

/-- **Vector form.** `S(A) γ(v) S(A)⁻¹ = γ(Λ(A) v)` for every Lorentz vector `v`. -/
theorem dirac_rep_gammaMatrix_conj (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    Dirac.rep A * gammaMatrix v * Dirac.rep A⁻¹ =
      gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) := by
  have hDet : IsUnit A.1.det := by
    rw [SpecialLinearGroup.det_coe]
    exact isUnit_one
  have hInvCoe : (A⁻¹ : SL(2, ℂ)).1 = A.1⁻¹ := (Lorentz.SL2C.inverse_coe A).symm
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, dirac_rep_toMatrix, dirac_rep_toMatrix,
    gammaMatrix_toMatrix, gammaMatrix_toMatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, hInvCoe,
    Matrix.nonsing_inv_nonsing_inv (h := hDet)]
  congr 1
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj, true_and,
    and_true]
  exact ⟨diracCov_upper_block A v, diracCov_lower_block A v⟩

/-- **Component form.** `S(A)⁻¹ γ^μ S(A) = Λ(A)^μ_ν γ^ν`. -/
theorem dirac_rep_inv_gamma_rep (A : SL(2, ℂ)) (μ : Fin 1 ⊕ Fin 3) :
    Dirac.rep A⁻¹ * gamma μ * Dirac.rep A =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν • gamma ν := by
  have h := dirac_rep_gammaMatrix_conj A⁻¹ (Lorentz.Vector.basis μ)
  rw [inv_inv, Lorentz.Vector.smul_basis, map_sum] at h
  have hInv : ∀ ν, (Lorentz.SL2C.toLorentzGroup A⁻¹).1 ν μ =
      minkowskiMatrix ν ν * (Lorentz.SL2C.toLorentzGroup A).1 μ ν * minkowskiMatrix μ μ := by
    intro ν
    rw [map_inv, LorentzGroup.inv_eq_dual]
    exact minkowskiMatrix.dual_apply _ ν μ
  calc Dirac.rep A⁻¹ * gamma μ * Dirac.rep A
      = minkowskiMatrix μ μ •
          (Dirac.rep A⁻¹ * gammaMatrix (Lorentz.Vector.basis μ) * Dirac.rep A) := by
        rw [gamma, mul_smul_comm, smul_mul_assoc]
    _ = ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν • gamma ν := by
        rw [h, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun ν _ => ?_)
        rw [map_smul, gammaMatrix_basis, smul_smul, smul_smul, hInv ν]
        congr 1
        have hμ := minkowskiMatrix.η_apply_mul_η_apply_diag (d := 3) μ
        have hν := minkowskiMatrix.η_apply_mul_η_apply_diag (d := 3) ν
        linear_combination
          ((Lorentz.SL2C.toLorentzGroup A).1 μ ν * minkowskiMatrix ν ν * minkowskiMatrix ν ν) *
            hμ + (Lorentz.SL2C.toLorentzGroup A).1 μ ν * hν

/-! ## Covariance of plane-wave solutions -/

/-- The Dirac plane wave `x ↦ e^{-i⟪p, x⟫} u` with momentum `p` and amplitude `u`. -/
noncomputable def diracPlaneWave (p : Lorentz.Vector) (u : Dirac) (x : Lorentz.Vector) : Dirac :=
  Complex.exp (-(Complex.I * (⟪p, x⟫ₘ : ℂ))) • u

/-- **Momentum-space Dirac equation.** If `p̸ u = m u`, then `(Λ(A) p)̸ (S(A) u) = m S(A) u`. -/
theorem dirac_amplitude_lorentz_covariant (A : SL(2, ℂ)) (p : Lorentz.Vector) (m : ℝ)
    (u : Dirac) (hDirac : gammaMatrix p u = (m : ℂ) • u) :
    gammaMatrix (Lorentz.SL2C.toLorentzGroup A • p) (Dirac.rep A u) =
      (m : ℂ) • Dirac.rep A u := by
  rw [← dirac_rep_gammaMatrix_conj, mul_apply_eq_comp, mul_apply_eq_comp,
    Representation.inv_self_apply, hDirac, map_smul]

/-- The transformed plane wave `x ↦ S(A) ψ(Λ(A)⁻¹ x)` is the plane wave with momentum `Λ(A) p`
and amplitude `S(A) u`. -/
theorem diracPlaneWave_lorentz_transform (A : SL(2, ℂ)) (p : Lorentz.Vector) (u : Dirac) :
    (fun x => Dirac.rep A
        (diracPlaneWave p u ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • x))) =
      diracPlaneWave (Lorentz.SL2C.toLorentzGroup A • p) (Dirac.rep A u) := by
  funext x
  have hProd : ⟪p, (Lorentz.SL2C.toLorentzGroup A)⁻¹ • x⟫ₘ =
      ⟪Lorentz.SL2C.toLorentzGroup A • p, x⟫ₘ := by
    conv_rhs => rw [← smul_inv_smul (Lorentz.SL2C.toLorentzGroup A) x]
    exact (Lorentz.Vector.minkowskiProduct_invariant _ _ _).symm
  simp only [diracPlaneWave, map_smul, hProd]

/-- **Lorentz covariance of Dirac plane-wave solutions.** If `ψ(x) = e^{-i⟪p,x⟫} u` solves the
Dirac equation (`p̸ u = m u`), then the transformed field `S(A) ψ(Λ(A)⁻¹ x)` is again a plane
wave, with momentum `Λ(A) p` and amplitude `S(A) u`, and it solves the Dirac equation with the
same mass. -/
theorem diracPlaneWave_lorentz_covariant (A : SL(2, ℂ)) (p : Lorentz.Vector) (m : ℝ)
    (u : Dirac) (hDirac : gammaMatrix p u = (m : ℂ) • u) :
    (fun x => Dirac.rep A
        (diracPlaneWave p u ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • x))) =
      diracPlaneWave (Lorentz.SL2C.toLorentzGroup A • p) (Dirac.rep A u) ∧
    gammaMatrix (Lorentz.SL2C.toLorentzGroup A • p) (Dirac.rep A u) =
      (m : ℂ) • Dirac.rep A u :=
  ⟨diracPlaneWave_lorentz_transform A p u, dirac_amplitude_lorentz_covariant A p m u hDirac⟩

end Coelestis.QuantumFieldTheory
