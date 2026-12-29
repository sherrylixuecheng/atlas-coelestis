import CoelestisStatements.SolidElectronic.QuantumStressPulayFrame
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# BS-66 · Sharp normal-velocity bound for the Pulay stress

The ambient residual of the projected eigenbranch is orthogonal to the
reference trial space. The Pulay stress therefore pairs it only with the
orthogonal component of the frozen-coefficient basis velocity. The norm of
that component is the best approximation error by a trial-space vector.
A moving rank-one Ritz problem with a constant ambient Hamiltonian attains
the stress bound and has a nonzero tangential basis velocity. Written by
GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter ContinuousLinearMap InnerProductSpace
open scoped InnerProduct InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance pulayBoundCompleteCoeff : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance pulayBoundCompleteAmbient : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- The stress error from omitting the Pulay term is its normal residual pairing.
The normal velocity norm is the metric distance to the reference trial space. -/
theorem nm_moving_basis_pulay_normal_bound
    (A : NMStrain → V →L[ℂ] V) (B : NMStrain → C →L[ℂ] V)
    (Ev : NMStrain → ℝ) (c : NMStrain → C)
    (DA : NMStrain →L[ℝ] V →L[ℂ] V) (DB : NMStrain →L[ℝ] C →L[ℂ] V)
    (hA : HasFDerivAt A DA 0) (hB : HasFDerivAt B DB 0) (hc : ContinuousAt c 0)
    (hSym : IsSelfAdjoint (A 0))
    (hNorm : ⟪B 0 (c 0), B 0 (c 0)⟫_ℂ = 1)
    (hEig : ∀ᶠ ε in 𝓝 0, ((B ε)†) (A ε (B ε (c ε))) =
      (Ev ε : ℂ) • ((B ε)†) (B ε (c ε)))
    (Ω : ℝ) (hΩ : 0 < Ω) (Δ : NMStrain) :
    let ψ := B 0 (c 0)
    let r := A 0 ψ - (Ev 0 : ℂ) • ψ
    let v := DB Δ (c 0)
    let S := (B 0).range
    let vNormal := Sᗮ.starProjection v
    let error := nmStress Ω Ev Δ - (⟪ψ, DA Δ ψ⟫_ℂ).re / Ω
    error = (2 / Ω) * (⟪vNormal, r⟫_ℂ).re ∧
      |error| ≤ (2 / Ω) * ‖vNormal‖ * ‖r‖ ∧
      ‖vNormal‖ = Metric.infDist v (S : Set V) := by
  sorry

/-- A constant two-level Hamiltonian and a rank-one moving trial space attain the normal
Pulay stress bound. The full basis velocity also has a nonzero tangential component, and its
norm would give a strictly larger bound. The construction works for any orthonormal pair. -/
theorem nm_pulay_normal_bound_attained (u w : V)
    (hu : ⟪u, u⟫_ℂ = 1) (hw : ⟪w, w⟫_ℂ = 1) (huw : ⟪u, w⟫_ℂ = 0)
    (Ω : ℝ) (hΩ : 0 < Ω) :
    ∃ (A : V →L[ℂ] V) (B : NMStrain → ℂ →L[ℂ] V) (Ev : NMStrain → ℝ)
      (DB : NMStrain →L[ℝ] ℂ →L[ℂ] V),
      IsSelfAdjoint A ∧ HasFDerivAt B DB 0 ∧
      (∀ᶠ ε in 𝓝 0, ((B ε)†) (A (B ε 1)) = (Ev ε : ℂ) • ((B ε)†) (B ε 1)) ∧
      B 0 1 = u ∧
      let r := A (B 0 1) - (Ev 0 : ℂ) • B 0 1
      let v := DB nmIdentityStrain 1
      let vNormal := (B 0).rangeᗮ.starProjection v
      r = w ∧ v = u + w ∧ vNormal = w ∧
        nmStress Ω Ev nmIdentityStrain = 2 / Ω ∧
        |nmStress Ω Ev nmIdentityStrain| = (2 / Ω) * ‖vNormal‖ * ‖r‖ ∧
        |nmStress Ω Ev nmIdentityStrain| < (2 / Ω) * ‖v‖ * ‖r‖ := by
  sorry

end Coelestis.SolidElectronic
