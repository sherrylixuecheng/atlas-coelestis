import CoelestisStatements.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints

/-!
# Off-astroid critical-point classification for Stoner–Wohlfarth (MR-16 extension)

At a critical point of the reduced Stoner–Wohlfarth energy, a positive reduced stiffness
(second derivative) gives a strict local minimum and a negative reduced stiffness gives a
strict local maximum. The theorem is local and assumes only the explicit critical-point
and sign hypotheses. It does not count critical points or identify a branch-switching field.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- A critical point with positive stiffness is a strict local minimum. -/
theorem sw_critical_pos_stiffness_isLocalMin {hx hy θ : ℝ}
    (hT : swTorque hx hy θ = 0) (hK : 0 < swStiffness hx hy θ) :
    IsLocalMin (swEnergy hx hy) θ := by
  sorry

/-- A critical point with negative stiffness is a strict local maximum. -/
theorem sw_critical_neg_stiffness_isLocalMax {hx hy θ : ℝ}
    (hT : swTorque hx hy θ = 0) (hK : swStiffness hx hy θ < 0) :
    IsLocalMax (swEnergy hx hy) θ := by
  sorry

end Coelestis.MaterialsResponse
