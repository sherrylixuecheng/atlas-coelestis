import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# ES-04 · Born–Huang expansion in a finite electronic space

A nuclear configuration is a point of a real vector space. The nuclear kinetic operator is
a negatively weighted sum of second derivatives along fixed directions (Cartesian coordinate
vectors in the usual mass-weighted Laplacian). At the configuration of interest, each nuclear
amplitude and each member of the moving orthonormal electronic basis is twice continuously
differentiable along the chosen lines. The electronic operator has those basis vectors as
eigenvectors at the point, with real energies. The basis expansion reconstructs any electronic
fiber of the molecular wavefunction. Projection of the molecular Hamiltonian in this basis
applies the second-order product rule, giving both first- and second-derivative couplings.

Along a differentiable electronic eigenbranch, a Hermitian electronic operator at the point
and a nonzero gap to another eigenstate give the off-diagonal derivative coupling by
differentiating the eigenvalue equation. The differentiability and the eigenpair relation
are assumed locally. These results concern a finite electronic space with continuum nuclear
coordinates. They leave infinite and continuous electronic spectra, the existence of smooth
eigenbases, and gap closure outside their scope.
-/

namespace Coelestis.ExcitedStates

open scoped BigOperators InnerProductSpace
open Filter Topology

variable {X E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] [Fintype α]

/-- A nuclear coordinate line through `R` in the direction `v`. -/
def bornHuangLine [AddCommGroup X] [Module ℝ X] (R v : X) (t : ℝ) : X := R + t • v

/-- The molecular wavefunction represented by nuclear amplitudes in a moving electronic basis. -/
noncomputable def bornHuangWavefunction (b : X → OrthonormalBasis ι ℂ E)
    (φ : ι → X → ℂ) (R : X) : E :=
  ∑ i, φ i R • b R i

/-- Pointwise completeness of the finite orthonormal electronic basis. -/
theorem bornHuang_expansion (b : X → OrthonormalBasis ι ℂ E) (ψ : X → E) (R : X) :
    bornHuangWavefunction b (fun i x => ⟪b x i, ψ x⟫_ℂ) R = ψ R := by
  sorry

/-- Projection of the molecular Hamiltonian onto an adiabatic electronic channel.
`weight a` is the nuclear kinetic prefactor of the direction `v a`. -/
theorem bornHuang_projectedHamiltonian [AddCommGroup X] [Module ℝ X] (b : X → OrthonormalBasis ι ℂ E)
    (φ : ι → X → ℂ) (R : X) (v : α → X) (weight : α → ℝ)
    (H : E →ₗ[ℂ] E) (energy : ι → ℝ)
    (hEigen : ∀ i, H (b R i) = (energy i : ℂ) • b R i)
    (hφ : ∀ a i, ContDiffAt ℝ 2 (fun t => φ i (bornHuangLine R (v a) t)) 0)
    (hb : ∀ a i, ContDiffAt ℝ 2 (fun t => b (bornHuangLine R (v a) t) i) 0)
    (k : ι) :
    let ψ := bornHuangWavefunction b φ
    let amplitude a i := fun t => φ i (bornHuangLine R (v a) t)
    let state a i := fun t => b (bornHuangLine R (v a) t) i
    ⟪b R k, H (ψ R) - ∑ a, (weight a : ℂ) •
        deriv (deriv (fun t => ψ (bornHuangLine R (v a) t))) 0⟫_ℂ =
      (energy k : ℂ) * φ k R - ∑ a, (weight a : ℂ) *
        (deriv (deriv (amplitude a k)) 0 + ∑ i,
          (2 * ⟪b R k, deriv (state a i) 0⟫_ℂ * deriv (amplitude a i) 0 +
            ⟪b R k, deriv (deriv (state a i)) 0⟫_ℂ * φ i R)) := by
  sorry

/-- The off-diagonal derivative coupling along a real parameter, divided by the signed
electronic energy gap. The eigenbranch relation is required in a neighborhood of `t`. -/
theorem bornHuang_derivativeCoupling (H : ℝ → E →L[ℂ] E) (χ : ℝ → E)
    (energy : ℝ → ℝ) (u : E) (leftEnergy t : ℝ)
    (hH : DifferentiableAt ℝ (fun s => (H s).restrictScalars ℝ) t)
    (hχ : DifferentiableAt ℝ χ t)
    (hEnergy : DifferentiableAt ℝ (fun s => (energy s : ℂ)) t)
    (hEigen : ∀ᶠ s in 𝓝 t, H s (χ s) = (energy s : ℂ) • χ s)
    (hAdjoint : ∀ x y, ⟪x, H t y⟫_ℂ = ⟪H t x, y⟫_ℂ)
    (hLeft : H t u = (leftEnergy : ℂ) • u) (hOrth : ⟪u, χ t⟫_ℂ = 0)
    (hGap : energy t ≠ leftEnergy) :
    ⟪u, deriv χ t⟫_ℂ =
      ⟪u, (deriv (fun s => (H s).restrictScalars ℝ) t) (χ t)⟫_ℂ /
        ((energy t : ℂ) - (leftEnergy : ℂ)) := by
  sorry

end Coelestis.ExcitedStates
