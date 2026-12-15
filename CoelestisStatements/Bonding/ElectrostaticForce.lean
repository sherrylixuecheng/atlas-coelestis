import FQChem.Properties.ResponseAndEstimation.HellmannFeynman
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
  sorry

end Coelestis.Bonding
