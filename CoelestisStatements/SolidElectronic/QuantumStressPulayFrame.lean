import CoelestisStatements.SolidElectronic.QuantumStressPulayBasis
import Mathlib.Analysis.Normed.Ring.Units

/-!
# BS-19 · Invariance of the Pulay residual under a moving change of basis

The projected eigenpair equation says the ambient residual is orthogonal
to the synthesized trial space. An invertible coordinate change preserves
the ambient state and the projected equation. For a differentiable change
of basis G, the basis velocity in the new coordinates includes the extra
term B G′ G⁻¹c, which lies in the trial space and pairs to zero with the
residual. The statement concerns the finite-dimensional path formula of
BS-63 and thus applies along a displacement or a chosen strain direction.

The coefficient branch is supplied, and continuity suffices. Variations
that change the trial subspace and self-consistent models are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance pulayFrameCompleteCoeff : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance pulayFrameCompleteAmbient : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- The projected eigenpair equation excludes any pairing of the ambient
residual with a vector synthesized from the trial coefficient space. -/
theorem nm_pulay_residual_orthogonal_to_basis
    (A : V →L[ℂ] V) (B : C →L[ℂ] V) (E : ℝ) (c u : C)
    (hEig : (B†) (A (B c)) = (E : ℂ) • (B†) (B c)) :
    ⟪B u, A (B c) - (E : ℂ) • B c⟫_ℂ = 0 := by
  sorry

/-- Under an invertible coordinate change both the ambient state and the
projected eigenpair equation are preserved. -/
theorem nm_pulay_projected_eigenpair_change_basis
    (A : V →L[ℂ] V) (B : C →L[ℂ] V) (G : C ≃L[ℂ] C) (E : ℝ) (c : C) :
    let Bnew := B.comp G.toContinuousLinearMap
    let cnew := G.symm c
    Bnew cnew = B c ∧
    (((Bnew†) (A (Bnew cnew)) = (E : ℂ) • (Bnew†) (Bnew cnew)) ↔
      ((B†) (A (B c)) = (E : ℂ) • (B†) (B c))) := by
  sorry

/-- Differentiable reparameterization preserves the Pulay correction. The
basis-motion derivative is taken with the new coefficients frozen at the
reference point, so the extra derivative is a vector in the trial space. -/
theorem nm_moving_basis_pulay_change_basis
    (A : ℝ → V →L[ℂ] V) (B : ℝ → C →L[ℂ] V) (G : ℝ → C ≃L[ℂ] C)
    (Ev : ℝ → ℝ) (c : ℝ → C) (t : ℝ) (B' : C →L[ℂ] V) (G' : C →L[ℂ] C)
    (hB : HasDerivAt B B' t)
    (hG : HasDerivAt (fun s => (G s).toContinuousLinearMap) G' t)
    (hc : ContinuousAt c t)
    (hEig : ∀ᶠ s in 𝓝 t, ((B s)†) (A s (B s (c s))) =
      (Ev s : ℂ) • ((B s)†) (B s (c s))) :
    let Bnew (s : ℝ) := (B s).comp (G s).toContinuousLinearMap
    let cnew (s : ℝ) := (G s).symm (c s)
    let vnew := B' (c t) + B t (G' (cnew t))
    ContinuousAt cnew t ∧
    (∀ᶠ s in 𝓝 t, ((Bnew s)†) (A s (Bnew s (cnew s))) =
      (Ev s : ℂ) • ((Bnew s)†) (Bnew s (cnew s))) ∧
    HasDerivAt (fun s => Bnew s (cnew t)) vnew t ∧
    2 * (⟪vnew, A t (Bnew t (cnew t)) - (Ev t : ℂ) • Bnew t (cnew t)⟫_ℂ).re =
      2 * (⟪B' (c t), A t (B t (c t)) - (Ev t : ℂ) • B t (c t)⟫_ℂ).re := by
  sorry

end Coelestis.SolidElectronic
