import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# CM-48 · Canonical transformations preserve Hamilton's equations

Theory: a change of phase-space coordinates whose Jacobian is symplectic carries solutions of
Hamilton's equations for `H` to solutions of Hamilton's equations for `K = H ∘ φ⁻¹`.

Setting: canonical phase space `ℝ²ⁿ` as `(n ⊕ n) → ℝ`, `q = z ∘ Sum.inl`, `p = z ∘ Sum.inr`.
Hamilton's equations `ż = -(J ∇H(z))` with Mathlib's `J n ℝ = [0, -I; I, 0]`, i.e.
`q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`. Symplectic means `M J Mᵀ = J` (`Matrix.symplecticGroup`).

Assumptions: see the statements (linear `A` symplectic; or `φ` differentiable with symplectic
Jacobian everywhere and `K` differentiable with `K ∘ φ = H`; or `φ` a C¹ diffeomorphism with
symplectic Jacobian and `H` C¹).

Proof sketch. Write `w = φ ∘ z` and `M = Dφ(z)`. By the chain rule `ẇ = M ż = -M J ∇H(z)`.
Since `H = K ∘ φ`, `dH(z) = dK(w) ∘ Dφ(z)`, so `∇H(z) = Mᵀ ∇K(w)` (`phaseGrad_eq_transpose_mulVec`,
via the expansion `dH(z) v = ∇H(z) · v`). Hence `ẇ = -(M J Mᵀ) ∇K(w) = -J ∇K(w)` by symplecticity.
In the linear case `A` is invertible (`det A = ±1 ≠ 0`), so `A` is a continuous linear equivalence
and `ContinuousLinearEquiv.comp_right_fderiv` gives `dH(z) = dK(Az) ∘ A` with no
differentiability assumption on `H`.

Not covered: the converse, time-dependent transformations and generating functions, maps on open
subsets, symplectic manifolds, and nonlinear Poisson-bracket preservation (linear: CM-43).

Catalogue id: CM-48 (proposed).
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Phase-space gradient: the `i`-th component is the partial derivative `∂H/∂zᵢ`, the Fréchet
derivative of `H` at `z` applied to the `i`-th standard basis vector. Coordinates are
`z = (q, p)` with `q = z ∘ Sum.inl` and `p = z ∘ Sum.inr`. -/
noncomputable def phaseGrad (H : ((n ⊕ n) → ℝ) → ℝ) (z : (n ⊕ n) → ℝ) : (n ⊕ n) → ℝ :=
  fun i => fderiv ℝ H z (Pi.single i 1)

/-- `z` solves Hamilton's equations for `H` at every time:
`ż = -(J ∇H(z))`. Mathlib's `J n ℝ` is `[0, -I; I, 0]`, so `-J = [0, I; -I, 0]` and the
equation reads `q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`. -/
def SolvesCanonicalHamilton (H : ((n ⊕ n) → ℝ) → ℝ) (z : ℝ → (n ⊕ n) → ℝ) : Prop :=
  ∀ t, HasDerivAt z (-(J n ℝ *ᵥ phaseGrad H (z t))) t

/-- Jacobian matrix of a phase-space map `φ` at `z`: entry `(i, j)` is `∂φᵢ/∂zⱼ`. -/
noncomputable def phaseJacobian (φ : ((n ⊕ n) → ℝ) → (n ⊕ n) → ℝ) (z : (n ⊕ n) → ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ φ z : ((n ⊕ n) → ℝ) →ₗ[ℝ] (n ⊕ n) → ℝ)

/-- The Fréchet derivative applied to `v` is the dot product of the phase gradient with `v`. -/
theorem fderiv_apply_eq_phaseGrad_dotProduct (H : ((n ⊕ n) → ℝ) → ℝ) (z v : (n ⊕ n) → ℝ) :
    fderiv ℝ H z v = phaseGrad H z ⬝ᵥ v := by
  have hExpand :=
    LinearMap.pi_apply_eq_sum_univ (fderiv ℝ H z : ((n ⊕ n) → ℝ) →ₗ[ℝ] ℝ) v
  rw [ContinuousLinearMap.coe_coe] at hExpand
  rw [hExpand, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hSingle : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]
  rw [hSingle, smul_eq_mul]
  exact mul_comm _ _

/-- If `dH(z) = dK(w) ∘ L` and `L` acts by the matrix `M`, then `∇H(z) = Mᵀ ∇K(w)`. -/
theorem phaseGrad_eq_transpose_mulVec {H K : ((n ⊕ n) → ℝ) → ℝ} {z w : (n ⊕ n) → ℝ}
    {L : ((n ⊕ n) → ℝ) →L[ℝ] (n ⊕ n) → ℝ} {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hChain : fderiv ℝ H z = (fderiv ℝ K w).comp L) (hMatrix : ∀ v, L v = M *ᵥ v) :
    phaseGrad H z = Mᵀ *ᵥ phaseGrad K w := by
  funext i
  have hEntry : phaseGrad H z i = fderiv ℝ K w (M *ᵥ Pi.single i 1) := by
    show fderiv ℝ H z (Pi.single i 1) = _
    rw [hChain, ContinuousLinearMap.comp_apply, hMatrix]
  rw [hEntry, fderiv_apply_eq_phaseGrad_dotProduct, dotProduct_mulVec, dotProduct_single, mul_one,
    mulVec_transpose]

/-- Symplecticity in the form used for Hamilton's equations: `M J Mᵀ g = J g`. -/
theorem symplectic_mulVec_J_mulVec_transpose {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hSymp : M ∈ symplecticGroup n ℝ) (g : (n ⊕ n) → ℝ) :
    M *ᵥ (J n ℝ *ᵥ (Mᵀ *ᵥ g)) = J n ℝ *ᵥ g := by
  have hSandwich : M * (J n ℝ * Mᵀ) = J n ℝ := by
    rw [← Matrix.mul_assoc]
    exact SymplecticGroup.mem_iff.mp hSymp
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hSandwich]

/-- Pointwise step: a map with symplectic derivative `L` at `z t`, through which `H` factors as
`dH = dK ∘ L`, sends the Hamiltonian velocity of `H` to that of `K`. -/
theorem hasDerivAt_comp_of_symplectic_derivative {H K : ((n ⊕ n) → ℝ) → ℝ}
    {φ : ((n ⊕ n) → ℝ) → (n ⊕ n) → ℝ} {L : ((n ⊕ n) → ℝ) →L[ℝ] (n ⊕ n) → ℝ}
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} {z : ℝ → (n ⊕ n) → ℝ} {t : ℝ}
    (hSol : HasDerivAt z (-(J n ℝ *ᵥ phaseGrad H (z t))) t)
    (hφ : HasFDerivAt φ L (z t)) (hMatrix : ∀ v, L v = M *ᵥ v)
    (hSymp : M ∈ symplecticGroup n ℝ)
    (hChain : fderiv ℝ H (z t) = (fderiv ℝ K (φ (z t))).comp L) :
    HasDerivAt (φ ∘ z) (-(J n ℝ *ᵥ phaseGrad K (φ (z t)))) t := by
  refine (hφ.comp_hasDerivAt (x := t) hSol).congr_deriv ?_
  rw [hMatrix, phaseGrad_eq_transpose_mulVec hChain hMatrix, mulVec_neg,
    symplectic_mulVec_J_mulVec_transpose hSymp]

/-- **Linear canonical transformations preserve Hamilton's equations (CM-48.1).**
If `A` is symplectic (`A J Aᵀ = J`) and `z` solves Hamilton's equations for `H`, then
`w = A z` solves Hamilton's equations for the transformed Hamiltonian `K(w) = H(A⁻¹ w)`.
No regularity of `H` is assumed beyond what the solution hypothesis already encodes. -/
theorem solvesCanonicalHamilton_linear_image {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hSymp : A ∈ symplecticGroup n ℝ) {H : ((n ⊕ n) → ℝ) → ℝ} {z : ℝ → (n ⊕ n) → ℝ}
    (hSol : SolvesCanonicalHamilton H z) :
    SolvesCanonicalHamilton (fun w => H (A⁻¹ *ᵥ w)) (fun t => A *ᵥ z t) :=
  by
  have hDet : IsUnit A.det := SymplecticGroup.symplectic_det hSymp
  letI hInv : Invertible A := A.invertibleOfIsUnitDet hDet
  let L : ((n ⊕ n) → ℝ) ≃L[ℝ] ((n ⊕ n) → ℝ) := (A.toLinearEquiv' hInv).toContinuousLinearEquiv
  have hL : ∀ v, L v = A *ᵥ v := fun v => rfl
  have hLclm : ∀ v, (L : ((n ⊕ n) → ℝ) →L[ℝ] (n ⊕ n) → ℝ) v = A *ᵥ v := fun v => rfl
  have hPull : (fun w => H (A⁻¹ *ᵥ w)) ∘ L = H := by
    funext x
    simp only [Function.comp_apply, hL, mulVec_mulVec, Matrix.nonsing_inv_mul A hDet, one_mulVec]
  intro t
  have hChain : fderiv ℝ H (z t) =
      (fderiv ℝ (fun w => H (A⁻¹ *ᵥ w)) (L (z t))).comp
        (L : ((n ⊕ n) → ℝ) →L[ℝ] (n ⊕ n) → ℝ) := by
    rw [← L.comp_right_fderiv, hPull]
  have hImage := hasDerivAt_comp_of_symplectic_derivative (hSol t) L.hasFDerivAt hLclm hSymp hChain
  have hFun : (L ∘ z) = fun s => A *ᵥ z s := funext fun s => hL (z s)
  rw [hFun, hL] at hImage
  exact hImage

/-- **Maps with symplectic Jacobian carry Hamiltonian solutions to Hamiltonian solutions
(CM-48.2).** Let `φ` be differentiable with symplectic Jacobian at every point, and let `K` be a
differentiable Hamiltonian with `K ∘ φ = H`. Then the image `φ ∘ z` of every solution `z` of
Hamilton's equations for `H` solves Hamilton's equations for `K`. -/
theorem solvesCanonicalHamilton_image_of_symplectic_jacobian
    {φ : ((n ⊕ n) → ℝ) → (n ⊕ n) → ℝ} (hφ : Differentiable ℝ φ)
    (hSympJac : ∀ x, phaseJacobian φ x ∈ symplecticGroup n ℝ)
    {H K : ((n ⊕ n) → ℝ) → ℝ} (hK : Differentiable ℝ K) (hPull : ∀ x, K (φ x) = H x)
    {z : ℝ → (n ⊕ n) → ℝ} (hSol : SolvesCanonicalHamilton H z) :
    SolvesCanonicalHamilton K (φ ∘ z) :=
  by
  have hComp : H = K ∘ φ := funext fun x => (hPull x).symm
  intro t
  have hMatrix : ∀ v, fderiv ℝ φ (z t) v = phaseJacobian φ (z t) *ᵥ v := by
    intro v
    rw [phaseJacobian, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
  have hChain : fderiv ℝ H (z t) = (fderiv ℝ K (φ (z t))).comp (fderiv ℝ φ (z t)) := by
    rw [hComp]
    exact fderiv_comp (x := z t) (hK (φ (z t))) (hφ (z t))
  exact hasDerivAt_comp_of_symplectic_derivative (hSol t) (hφ (z t)).hasFDerivAt hMatrix
    (hSympJac (z t)) hChain

/-- **Canonical C¹ diffeomorphisms preserve Hamilton's equations (CM-48.3).**
If `φ` is a C¹ diffeomorphism of `ℝ²ⁿ` (with C¹ inverse) whose Jacobian is symplectic at every
point, and `H` is a C¹ Hamiltonian, then `φ` maps every solution of Hamilton's equations for `H`
to a solution of Hamilton's equations for `K = H ∘ φ⁻¹`. -/
theorem solvesCanonicalHamilton_image_of_symplectic_diffeomorph
    (φ : ((n ⊕ n) → ℝ) ≃ ((n ⊕ n) → ℝ)) (hφ : ContDiff ℝ 1 φ) (hφSymm : ContDiff ℝ 1 φ.symm)
    (hSympJac : ∀ x, phaseJacobian φ x ∈ symplecticGroup n ℝ)
    {H : ((n ⊕ n) → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) {z : ℝ → (n ⊕ n) → ℝ}
    (hSol : SolvesCanonicalHamilton H z) :
    SolvesCanonicalHamilton (H ∘ φ.symm) (φ ∘ z) :=
  solvesCanonicalHamilton_image_of_symplectic_jacobian (hφ.differentiable one_ne_zero) hSympJac
    ((hH.comp hφSymm).differentiable one_ne_zero) (fun x => by simp) hSol

end Coelestis.ClassicalMechanics
