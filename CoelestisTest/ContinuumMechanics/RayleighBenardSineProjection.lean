import Coelestis.ContinuumMechanics.RayleighBenardSineProjection

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

example (n : ℕ) : rayleighSineCoefficient n (fun _ => 0) = 0 := by simp [rayleighSineCoefficient]

example : rayleighSineCoefficient 0 (fun x => x ^ 2) = 0 := by simp [rayleighSineCoefficient]

end Coelestis.ContinuumMechanics
