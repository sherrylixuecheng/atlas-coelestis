import Coelestis.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints

/-!
# Off-astroid critical-point classification for Stoner–Wohlfarth (MR-16 extension)

Positive (negative) reduced stiffness at a critical point implies a strict local minimum
(maximum) of the reduced energy. This is a local second-derivative classification and does
not prove the global critical-point count or branch minimality of the switching field.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- A critical point with positive stiffness is a strict local minimum. -/
theorem sw_critical_pos_stiffness_isLocalMin {hx hy θ : ℝ}
    (hT : swTorque hx hy θ = 0) (hK : 0 < swStiffness hx hy θ) :
    IsLocalMin (swEnergy hx hy) θ := by
  have hderiv : deriv (swEnergy hx hy) = swTorque hx hy := by
    funext x
    exact (swEnergy_hasDerivAt hx hy x).deriv
  apply isLocalMin_of_deriv_deriv_pos (f := swEnergy hx hy)
  · rw [hderiv]
    calc
      0 < swStiffness hx hy θ := hK
      _ = deriv (swTorque hx hy) θ := (swTorque_hasDerivAt hx hy θ).deriv.symm
  · exact (swEnergy_hasDerivAt hx hy θ).deriv.trans hT
  · change ContinuousAt (fun x : ℝ => Real.sin x ^ 2 / 2 - hx * Real.cos x - hy * Real.sin x) θ
    fun_prop

/-- A critical point with negative stiffness is a strict local maximum. -/
theorem sw_critical_neg_stiffness_isLocalMax {hx hy θ : ℝ}
    (hT : swTorque hx hy θ = 0) (hK : swStiffness hx hy θ < 0) :
    IsLocalMax (swEnergy hx hy) θ := by
  have hderiv : deriv (swEnergy hx hy) = swTorque hx hy := by
    funext x
    exact (swEnergy_hasDerivAt hx hy x).deriv
  apply isLocalMax_of_deriv_deriv_neg (f := swEnergy hx hy)
  · rw [hderiv]
    calc
      deriv (swTorque hx hy) θ = swStiffness hx hy θ := (swTorque_hasDerivAt hx hy θ).deriv
      _ < 0 := hK
  · exact (swEnergy_hasDerivAt hx hy θ).deriv.trans hT
  · change ContinuousAt (fun x : ℝ => Real.sin x ^ 2 / 2 - hx * Real.cos x - hy * Real.sin x) θ
    fun_prop

end Coelestis.MaterialsResponse
