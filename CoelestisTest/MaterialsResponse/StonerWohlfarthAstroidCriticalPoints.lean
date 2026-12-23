import Coelestis.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-! Known answers. -/

example : swEnergy 0 0 0 = 0 := by
  norm_num [swEnergy]

-- The reversed anisotropy field along the easy axis, `(h_x, h_y) = (-1, 0)`, is the astroid
-- cusp: the parallel state `θ = 0` is a degenerate critical point there.
example : swTorque (-1) 0 0 = 0 ∧ swStiffness (-1) 0 0 = 0 :=
  (sw_degenerate_iff (-1) 0 0).mpr ⟨by norm_num, by norm_num⟩

example : swStiffness (-1) 0 0 = 0 := by
  norm_num [swStiffness]

-- A field of reduced size `√2` along the diagonal lies outside the astroid, so every critical
-- point is nondegenerate.
example (θ : ℝ) (hT : swTorque 1 1 θ = 0) : swStiffness 1 1 θ ≠ 0 :=
  sw_critical_nondegenerate_off_astroid (by norm_num) hT

-- Physical energy `K sin²θ - μ₀ Mₛ H cos(θ - ψ)` with `K = 1`, `μ₀ Mₛ H = 2`, `ψ = 0`
-- corresponds to the reduced field `(1, 0)`.
example (θ : ℝ) :
    2 * 1 * swEnergy 1 0 θ = 1 * Real.sin θ ^ 2 - 2 * 1 * 1 * Real.cos (θ - 0) :=
  sw_energy_reduced (K := 1) (μ₀ := 2) (Mₛ := 1) (H := 1) (ψ := 0) (by norm_num) (by norm_num) θ

/-! Non-vacuity: `θ = π/4` is an oblique point of the astroid. -/

private theorem oblique_pi_div_four : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  positivity

example : ¬ IsLocalMin (swEnergy (-Real.cos (Real.pi / 4) ^ 3) (Real.sin (Real.pi / 4) ^ 3))
    (Real.pi / 4) :=
  sw_astroid_not_isLocalMin _ oblique_pi_div_four

example : ¬ IsLocalMax (swEnergy (-Real.cos (Real.pi / 4) ^ 3) (Real.sin (Real.pi / 4) ^ 3))
    (Real.pi / 4) :=
  sw_astroid_not_isLocalMax _ oblique_pi_div_four

end Coelestis.MaterialsResponse
