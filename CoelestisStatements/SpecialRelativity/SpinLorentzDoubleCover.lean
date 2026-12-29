import CoelestisStatements.SpecialRelativity.SpinLorentzContinuity
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Covering.Quotient

/-!
# The spin double cover of the restricted Lorentz group (SR-14)

The Pauli homomorphism from determinant-one complex two-by-two matrices to the proper
orthochronous Lorentz group in `1+3` dimensions is a topological covering with exactly two
points in every fiber. Both groups carry the topologies induced by their matrix entries.
Physlib supplies the surjection and the sign kernel. The time-time entry of the Lorentz image
bounds the spin entries on compact sets, so the map is proper. Its discrete kernel then gives
evenly covered neighborhoods and identifies the quotient as a topological group.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C Set Topology

/-- Each Lorentz transformation has two distinct lifts, related by sign. -/
theorem spin_lorentz_map_two_point_fiber (Λ : LorentzGroup.restricted 3) :
    ∃ M : SL(2, ℂ), M ≠ -M ∧ toRestrictedLorentzGroup ⁻¹' {Λ} = {M, -M} := by
  sorry

/-- Each restricted Lorentz transformation has an evenly covered neighborhood. -/
theorem spin_lorentz_map_isCoveringMap : IsCoveringMap toRestrictedLorentzGroup := by
  sorry

/-- The quotient by the sign kernel is canonically isomorphic as a topological group. -/
theorem spin_lorentz_quotient_topological_group :
    ∃ e : (SL(2, ℂ) ⧸ toRestrictedLorentzGroup.ker) ≃ₜ* LorentzGroup.restricted 3,
      ∀ M : SL(2, ℂ), e (QuotientGroup.mk M) = toRestrictedLorentzGroup M := by
  sorry

end Coelestis.SpecialRelativity
