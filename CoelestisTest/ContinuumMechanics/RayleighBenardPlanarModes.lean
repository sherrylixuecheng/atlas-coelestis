import Coelestis.ContinuumMechanics.RayleighBenardPlanarModes

/-! Known Laplacian eigenfunction of the fundamental planar mode and nonzero initial data. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

example (x z : ℝ) :
    rayleighPlanarLaplacian (fun _ y => Real.sin (Real.pi * y)) x z =
      -(Real.pi ^ 2) * Real.sin (Real.pi * z) := by
  unfold rayleighPlanarLaplacian
  have hd : deriv (fun y => Real.sin (Real.pi * y)) =
      fun y => Real.pi * Real.cos (Real.pi * y) := by
    funext y
    simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id y).const_mul Real.pi).sin.deriv
  simp_rw [deriv_const, hd]
  have hd₂ := ((((hasDerivAt_id z).const_mul Real.pi).cos).const_mul Real.pi).deriv
  simp only [id_eq, mul_one] at hd₂
  rw [hd₂]
  ring

example : ∃ W T : ℝ → ℝ, W 0 = 2 ∧ T 0 = 3 ∧
    ∀ t x, (W t * Real.cos x * Real.sin (Real.pi * 0)) = 0 := by
  obtain ⟨W, T, hW, hT, _⟩ := rayleigh_benard_planar_mode_ivp 1 1 1 2 3 one_pos 1 (by decide)
  exact ⟨W, T, hW, hT, by simp⟩

end Coelestis.ContinuumMechanics
