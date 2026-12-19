import Coelestis.ParticlePhysics.PartonDiracRepresentation

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

example : partonSlash (0 : Lorentz.Vector) = 0 := by
  simp [partonSlash]


example : Matrix.trace (partonSlash (0 : Lorentz.Vector) * partonSlash 0) = 0 := by
  simp [partonSlash]

end Coelestis.ParticlePhysics
