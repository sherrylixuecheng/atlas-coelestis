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

**Proof sketch** (proved in `Coelestis.QuantumFieldTheory.DiracLorentzCovariance`). In the chiral basis `S(A) = diag(A, (A⁻¹)ᴴ)` and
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

/-- In the chiral basis the spinor representation is block diagonal:
`S(A) = diag(A, (A⁻¹)ᴴ)`. -/
theorem dirac_rep_toMatrix (A : SL(2, ℂ)) :
    LinearMap.toMatrix chiralBasis chiralBasis (Dirac.rep A) =
      (fromBlocks A.1 0 0 (A.1⁻¹)ᴴ).submatrix (finSumFinEquiv (m := 2) (n := 2)).symm
        (finSumFinEquiv (m := 2) (n := 2)).symm := by
  sorry

/-- `S(A⁻¹)` is the inverse of `S(A)`. -/
theorem dirac_rep_mul_rep_inv (A : SL(2, ℂ)) :
    Dirac.rep A * Dirac.rep A⁻¹ = 1 := by
  sorry

/-- **Vector form.** `S(A) γ(v) S(A)⁻¹ = γ(Λ(A) v)` for every Lorentz vector `v`. -/
theorem dirac_rep_gammaMatrix_conj (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    Dirac.rep A * gammaMatrix v * Dirac.rep A⁻¹ =
      gammaMatrix (Lorentz.SL2C.toLorentzGroup A • v) := by
  sorry

/-- **Component form.** `S(A)⁻¹ γ^μ S(A) = Λ(A)^μ_ν γ^ν`. -/
theorem dirac_rep_inv_gamma_rep (A : SL(2, ℂ)) (μ : Fin 1 ⊕ Fin 3) :
    Dirac.rep A⁻¹ * gamma μ * Dirac.rep A =
      ∑ ν, (Lorentz.SL2C.toLorentzGroup A).1 μ ν • gamma ν := by
  sorry

/-- The Dirac plane wave `x ↦ e^{-i⟪p, x⟫} u` with momentum `p` and amplitude `u`. -/
noncomputable def diracPlaneWave (p : Lorentz.Vector) (u : Dirac) (x : Lorentz.Vector) : Dirac :=
  Complex.exp (-(Complex.I * (⟪p, x⟫ₘ : ℂ))) • u

/-- **Momentum-space Dirac equation.** If `p̸ u = m u`, then `(Λ(A) p)̸ (S(A) u) = m S(A) u`. -/
theorem dirac_amplitude_lorentz_covariant (A : SL(2, ℂ)) (p : Lorentz.Vector) (m : ℝ)
    (u : Dirac) (hDirac : gammaMatrix p u = (m : ℂ) • u) :
    gammaMatrix (Lorentz.SL2C.toLorentzGroup A • p) (Dirac.rep A u) =
      (m : ℂ) • Dirac.rep A u := by
  sorry

/-- The transformed plane wave `x ↦ S(A) ψ(Λ(A)⁻¹ x)` is the plane wave with momentum `Λ(A) p`
and amplitude `S(A) u`. -/
theorem diracPlaneWave_lorentz_transform (A : SL(2, ℂ)) (p : Lorentz.Vector) (u : Dirac) :
    (fun x => Dirac.rep A
        (diracPlaneWave p u ((Lorentz.SL2C.toLorentzGroup A)⁻¹ • x))) =
      diracPlaneWave (Lorentz.SL2C.toLorentzGroup A • p) (Dirac.rep A u) := by
  sorry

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
      (m : ℂ) • Dirac.rep A u := by
  sorry

end Coelestis.QuantumFieldTheory
