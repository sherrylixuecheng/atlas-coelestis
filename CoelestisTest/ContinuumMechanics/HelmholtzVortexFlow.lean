import Coelestis.ContinuumMechanics.HelmholtzVortexFlow

/-! A stationary flow transports a spatially uniform vorticity field. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (t a c : ℝ) :
    materialDeformation (Prod.snd : ℝ × ℝ → ℝ) t a c = c := by
  refine helmholtz_vorticity_cauchy_of_flow Prod.snd (fun _ => 0) (fun _ => c)
    contDiff_snd contDiff_const (fun _ => rfl) ?_ ?_ t a
  · intro s x
    rw [fderiv_snd] <;> rfl
  · intro s x
    simpa [materialDeformation] using (hasDerivAt_const s c)

end CoelestisTest.ContinuumMechanics
