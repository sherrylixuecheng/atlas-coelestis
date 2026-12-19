import Coelestis.ParticlePhysics.FroissartEllipseEnvelope

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

example : Real.exp ((0 : ℝ) / 2) = Real.cosh 0 + Real.sinh 0 / 2 := by simp

example : Real.exp ((2 : ℝ) / 2) ≤ Real.cosh 2 + Real.sinh 2 / 2 :=
  froissart_elliptic_base_ge_exp 2

end Coelestis.ParticlePhysics
