import CoelestisStatements.SolidElectronic.QuantumStressPulayOverlap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# BS-19 · Moving finite basis, ambient residual and Pulay stress

Let the synthesis operator B map coefficients into a finite-dimensional
ambient complex inner-product space. The projected Hamiltonian is B†AB and
the overlap is B†B. For a continuous normalized generalized eigenbranch,
differentiating both projected operators gives the ambient expectation of
A′ plus twice the real pairing of B′c with the ambient residual (A−E)Bc.
An exact ambient eigenpair kills the residual. A line in strain space
converts this formula to the energy derivative per reference volume.

The result assumes a supplied branch and a scalar derivative along the
chosen path. It applies to the negative energy derivative used for force.
Self-consistent many-electron energies and the continuum limit are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance instCompleteSpaceC : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance instCompleteSpaceV : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- Differentiate the moving synthesis and the ambient Hamiltonian. The
basis motion appears through its pairing with the ambient residual. -/
theorem nm_moving_basis_pulay_deriv
    (A : ℝ → V →L[ℂ] V) (B : ℝ → C →L[ℂ] V) (Ev : ℝ → ℝ) (c : ℝ → C)
    (t : ℝ) (A' : V →L[ℂ] V) (B' : C →L[ℂ] V)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hc : ContinuousAt c t)
    (hSym : IsSelfAdjoint (A t))
    (hNorm : ⟪B t (c t), B t (c t)⟫_ℂ = 1)
    (hEig : ∀ᶠ s in 𝓝 t, ((B s)†) (A s (B s (c s))) =
      (Ev s : ℂ) • ((B s)†) (B s (c s))) :
    HasDerivAt Ev
      ((⟪B t (c t), A' (B t (c t))⟫_ℂ).re +
        2 * (⟪B' (c t), A t (B t (c t)) - (Ev t : ℂ) • B t (c t)⟫_ℂ).re) t := by
  sorry

/-- An exact ambient eigenpair at the reference geometry leaves just the
ambient Hellmann–Feynman expectation in the derivative. -/
theorem nm_moving_basis_deriv_of_zero_residual
    (A : ℝ → V →L[ℂ] V) (B : ℝ → C →L[ℂ] V) (Ev : ℝ → ℝ) (c : ℝ → C)
    (t : ℝ) (A' : V →L[ℂ] V) (B' : C →L[ℂ] V)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hc : ContinuousAt c t)
    (hSym : IsSelfAdjoint (A t))
    (hNorm : ⟪B t (c t), B t (c t)⟫_ℂ = 1)
    (hEig : ∀ᶠ s in 𝓝 t, ((B s)†) (A s (B s (c s))) =
      (Ev s : ℂ) • ((B s)†) (B s (c s)))
    (hResidual : A t (B t (c t)) - (Ev t : ℂ) • B t (c t) = 0) :
    HasDerivAt Ev (⟪B t (c t), A' (B t (c t))⟫_ℂ).re t := by
  sorry

/-- Along an arbitrary strain direction, use the directional derivative of
the synthesis in the residual pairing, with the reference volume factor. -/
theorem nm_moving_basis_pulay_stress
    (A : NMStrain → V →L[ℂ] V) (B : NMStrain → C →L[ℂ] V)
    (Ev : NMStrain → ℝ) (c : NMStrain → C)
    (DA : NMStrain →L[ℝ] V →L[ℂ] V) (DB : NMStrain →L[ℝ] C →L[ℂ] V)
    (hA : HasFDerivAt A DA 0) (hB : HasFDerivAt B DB 0) (hc : ContinuousAt c 0)
    (hSym : IsSelfAdjoint (A 0))
    (hNorm : ⟪B 0 (c 0), B 0 (c 0)⟫_ℂ = 1)
    (hEig : ∀ᶠ ε in 𝓝 0, ((B ε)†) (A ε (B ε (c ε))) =
      (Ev ε : ℂ) • ((B ε)†) (B ε (c ε)))
    (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω Ev Δ =
      ((⟪B 0 (c 0), DA Δ (B 0 (c 0))⟫_ℂ).re +
        2 * (⟪DB Δ (c 0), A 0 (B 0 (c 0)) - (Ev 0 : ℂ) • B 0 (c 0)⟫_ℂ).re) / Ω := by
  sorry

end Coelestis.SolidElectronic
