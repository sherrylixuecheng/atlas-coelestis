import Coelestis.Nonequilibrium.CartesianMaxwellInvariant

open Set Filter Topology
namespace Coelestis.Nonequilibrium

example (x y z u v w a b c d e f : ℝ)
    (h : x+u = a+d) (he : x^2+y^2+z^2+(u^2+v^2+w^2) = a^2+b^2+c^2+(d^2+e^2+f^2)) :
    (x - (x^2+y^2+z^2)) + (u - (u^2+v^2+w^2)) =
      (a - (a^2+b^2+c^2)) + (d - (d^2+e^2+f^2)) := by linarith

example (t : ℝ) : t^2 = 0^2 + 0*t + (2:ℝ)/2*t^2 := by ring

end Coelestis.Nonequilibrium
