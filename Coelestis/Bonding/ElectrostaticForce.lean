import FQChem.Properties.ResponseAndEstimation.HellmannFeynman
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CB-15 · Electrostatic Hellmann–Feynman force on one nucleus

Feynman's force formula in a finite real configuration basis on a fixed three-dimensional
electron grid, in atomic units. The moving and other nuclei have positive charges. Each
electronic configuration assigns each electron to a site.
The grid density sums the expected site occupations in the normalized electronic eigenstate.
The moving nucleus follows the line `R + t • u`, with all other nuclei fixed. The kinetic and
interaction terms independent of this displacement are collected in the fixed operator `K`.

Assume positive nuclear charges, a differentiable exact eigenvector branch, a symmetric
Hamiltonian at the reference geometry, and separation of the moving nucleus from the other
nuclei and all grid sites. Along the displacement parameter `t`, the branch satisfies the
eigenvalue equation for the Hamiltonian at `R + t • u` near `t = 0`; differentiability of the
energy is the conclusion, not an input. The density is the expected grid-site occupation of
the state at `t = 0`.
The negative energy derivative along `u` is the Coulomb force component along `u`. Nuclear
repulsion and electronic attraction enter with opposite signs.

Differentiate the Coulomb potentials and apply the Hellmann–Feynman identity to eliminate
state derivatives. Regroup the configuration expectation by grid site. This model uses a
fixed grid and does not cover continuum singular-operator differentiation or a moving basis.

Catalogue id: CB-15.
-/

open Filter Finset
open scoped BigOperators InnerProductSpace Topology

namespace Coelestis.Bonding

variable {C I S B : Type*} [Fintype C] [Fintype I] [Fintype S] [Fintype B]

/-- A point or displacement in three-dimensional Cartesian space. -/
abbrev ForcePosition := EuclideanSpace ℝ (Fin 3)

/-- Expected number of electrons at a site in the finite configuration basis. -/
noncomputable def gridElectronDensity [DecidableEq S] (occ : C → I → S)
    (ψ : EuclideanSpace ℝ C) (s : S) : ℝ :=
  ∑ c, (ψ c) ^ 2 * ∑ i, if occ c i = s then 1 else 0

/-- Nuclear Coulomb repulsion minus the attraction of the electron grid, projected onto `u`.
The index `B` ranges over the nuclei other than the one at `R`. -/
noncomputable def nuclearForceComponent (Z : ℝ) (charge : B → ℝ)
    (nucleus : B → ForcePosition) (site : S → ForcePosition) (density : S → ℝ)
    (R u : ForcePosition) : ℝ :=
  (∑ b, Z * charge b * (⟪R - nucleus b, u⟫_ℝ / ‖R - nucleus b‖ ^ 3)) -
    ∑ s, Z * density s * (⟪R - site s, u⟫_ℝ / ‖R - site s‖ ^ 3)

/-- Coulomb Hamiltonian on a fixed orthonormal grid-configuration basis. The varying
electron–nucleus and nucleus–nucleus energies are diagonal in this basis. -/
noncomputable def gridCoulombHamiltonian (K : EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ C)
    (Z : ℝ) (charge : B → ℝ) (nucleus : B → ForcePosition) (site : S → ForcePosition)
    (occ : C → I → S) (R : ForcePosition) : EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ C :=
  K + (∑ b, Z * charge b * ‖R - nucleus b‖⁻¹) • ContinuousLinearMap.id ℝ _ -
    ∑ c, (∑ i, Z * ‖R - site (occ c i)‖⁻¹) •
      InnerProductSpace.rankOne ℝ (EuclideanSpace.basisFun C ℝ c) (EuclideanSpace.basisFun C ℝ c)

private theorem hasDerivAt_inv_distance (R u x : ForcePosition) (h : R ≠ x) :
    HasDerivAt (fun t : ℝ => ‖R + t • u - x‖⁻¹)
      (-(⟪R - x, u⟫_ℝ / ‖R - x‖ ^ 3)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => R + t • u - x) u 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add R).sub_const x
  have hnorm : ‖R - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hsq : HasDerivAt (fun t : ℝ => ‖R + t • u - x‖ ^ 2)
      (2 * ⟪R - x, u⟫_ℝ) 0 := by
    simpa using hline.norm_sq
  have hsqrt := hsq.sqrt (by simpa using pow_ne_zero 2 hnorm)
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  convert hsqrt.inv (by simpa using hnorm) using 1
  simp only [zero_smul, add_zero]
  field_simp [hnorm]

private theorem gridElectronDensity_weighted_sum [DecidableEq S] (occ : C → I → S)
    (ψ : EuclideanSpace ℝ C) (w : S → ℝ) :
    ∑ s, gridElectronDensity occ ψ s * w s = ∑ c, (ψ c) ^ 2 * ∑ i, w (occ c i) := by
  simp only [gridElectronDensity, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp

/-- The negative derivative of a clamped-nuclei eigenvalue in any displacement direction
equals the classical electrostatic force component of the other nuclei and electronic density. -/
theorem electrostaticForce_hasDerivAt [DecidableEq S]
    (K : EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ C)
    (Z : ℝ) (charge : B → ℝ) (nucleus : B → ForcePosition) (site : S → ForcePosition)
    (occ : C → I → S) (R u : ForcePosition)
    (hZ : 0 < Z) (hcharge : ∀ b, 0 < charge b)
    {ψ : ℝ → EuclideanSpace ℝ C} {ψ' : EuclideanSpace ℝ C} {energy : ℝ → ℝ}
    (hψ : HasDerivAt ψ ψ' 0) (hnorm : ‖ψ 0‖ = 1)
    (hsym : (gridCoulombHamiltonian K Z charge nucleus site occ R).toLinearMap.IsSymmetric)
    (hnucleus : ∀ b, R ≠ nucleus b) (hsite : ∀ s, R ≠ site s)
    (heigen : ∀ᶠ t in 𝓝 (0 : ℝ),
      gridCoulombHamiltonian K Z charge nucleus site occ (R + t • u) (ψ t) = energy t • ψ t) :
    HasDerivAt (fun t => -energy t)
      (nuclearForceComponent Z charge nucleus site (gridElectronDensity occ (ψ 0)) R u) 0 := by
  let n (b : B) := ⟪R - nucleus b, u⟫_ℝ / ‖R - nucleus b‖ ^ 3
  let e (s : S) := ⟪R - site s, u⟫_ℝ / ‖R - site s‖ ^ 3
  let P (c : C) := InnerProductSpace.rankOne ℝ (EuclideanSpace.basisFun C ℝ c)
    (EuclideanSpace.basisFun C ℝ c)
  have hN : HasDerivAt (fun t : ℝ => ∑ b, Z * charge b * ‖R + t • u - nucleus b‖⁻¹)
      (∑ b, Z * charge b * (-n b)) 0 :=
    HasDerivAt.fun_sum fun b _ =>
      (hasDerivAt_inv_distance R u (nucleus b) (hnucleus b)).const_mul _
  have hE (c : C) : HasDerivAt (fun t : ℝ => ∑ i, Z * ‖R + t • u - site (occ c i)‖⁻¹)
      (∑ i, Z * (-e (occ c i))) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_inv_distance R u (site (occ c i)) (hsite (occ c i))).const_mul _
  have hH : HasDerivAt (fun t : ℝ => gridCoulombHamiltonian K Z charge nucleus site occ
      (R + t • u))
      ((∑ b, Z * charge b * (-n b)) • ContinuousLinearMap.id ℝ _ -
        ∑ c, (∑ i, Z * (-e (occ c i))) • P c) 0 := by
    simpa only [gridCoulombHamiltonian, P] using
      (hN.smul_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ C))).const_add K |>.fun_sub
        (HasDerivAt.fun_sum fun c (_ : c ∈ univ) => (hE c).smul_const (P c))
  have hHF := FQChem.hellmannFeynman (EuclideanSpace ℝ C)
    hH hψ (by simpa using hsym) hnorm heigen
  have hself : ⟪ψ 0, ψ 0⟫_ℝ = 1 := by simp [hnorm]
  convert hHF.neg using 1
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, sum_apply, inner_sub_right,
    real_inner_smul_right, inner_sum, hself, mul_one]
  have hproj (c : C) : ⟪ψ 0, P c (ψ 0)⟫_ℝ = (ψ 0 c) ^ 2 := by
    simp [P, real_inner_smul_right, EuclideanSpace.inner_basisFun_real, pow_two]
  simp only [hproj, nuclearForceComponent, mul_neg, Finset.sum_neg_distrib,
    neg_sub, sub_neg_eq_add]
  change _ - (∑ s, Z * gridElectronDensity occ (ψ 0) s * e s) = _
  have hgrid := gridElectronDensity_weighted_sum occ (ψ 0) (fun s => Z * e s)
  simp_rw [← mul_assoc, mul_comm (gridElectronDensity occ (ψ 0) _)] at hgrid
  rw [hgrid]
  simp_rw [mul_comm ((ψ 0 _) ^ 2) (∑ i, Z * e (occ _ i))]
  simp [n, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

end Coelestis.Bonding
