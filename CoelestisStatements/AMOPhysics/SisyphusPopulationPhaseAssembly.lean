import CoelestisStatements.AMOPhysics.SisyphusPopulationLag

import Mathlib

/-!
# AM-24 scope-closed child: reduced population lag and phase averages

This result assembles the prescribed one-dimensional lin-perp-lin reduced model.
The pumping rate is `Γ s`, the detuning is red (`d < 0`), and the phase average is
uniform on one half period `[0, π]`. Recoil diffusion is set to zero in this child,
so the conclusion concerns only the reduced optical force and its retained
force-fluctuation diffusion. It does not derive complete Sisyphus cooling below
the Doppler limit, the optical Bloch reduction, recoil heating, or a Fokker--Planck
model.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.AMOPhysics

theorem sisyphus_population_phase_average_scope_closed
    (ℏ k d Γ s : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : d < 0)
    (hΓ : 0 < Γ) (hs : 0 < s) :
    ((∫ x in (0 : ℝ)..Real.pi,
      ((4 / 3) * ℏ * k ^ 2 * d * s * sisyphusPumpingTime Γ s) * (Real.sin x) ^ 2) /
      Real.pi = sisyphusFriction ℏ k d Γ s) ∧
    ((∫ x in (0 : ℝ)..Real.pi,
      (2 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s) * (Real.sin x) ^ 4) /
      Real.pi = sisyphusDiffusion ℏ k d Γ s) ∧
    (∀ a θ : ℝ,
      a * ((-Real.sin θ + a * Real.cos θ) / (1 + a ^ 2)) =
        Real.cos θ - sisyphusStationaryPolarization a θ ∧
      |sisyphusStationaryPolarization a θ| ≤ 1) ∧
    (∫ θ in (0 : ℝ)..Real.pi,
      sisyphusPolarizedForce ℏ k d s 0 θ) / Real.pi = 0 := by
  sorry

end Coelestis.AMOPhysics
