import Coelestis.Nonequilibrium.MaxwellReflectionSupport

open Set Filter Topology
open BoltzmannGaussian MeasureTheory
namespace Coelestis.Nonequilibrium

example (v w : Velocity3) (ω : Direction3) :
    ‖postVelocity v w ω‖ ^ 2 + ‖postPartnerVelocity v w ω‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 :=
  postVelocity_energy v w ω

example (v w : Velocity3) : v+w = w+v ∧ ‖v‖^2+‖w‖^2 = ‖w‖^2+‖v‖^2 :=
  ⟨add_comm _ _, add_comm _ _⟩

end Coelestis.Nonequilibrium
