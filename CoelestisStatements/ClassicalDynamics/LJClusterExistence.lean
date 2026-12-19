import Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness

/-!
# MD-10 · Existence of finite Lennard–Jones cluster minimizers

For any finite number of particles in positive dimension, the reduced Lennard–Jones energy
attains its global minimum among collision-free configurations. Each unordered pair contributes
(q^{-6}-2q^{-3}), where (q) is the squared distance. The result gives existence without
identifying the configurations that attain the minimum.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config)
open GeneralRigidityUniqueness (GlobalMinimizer)
open LJ2DSeparationAndWitness (ljEnergy)

/-- The finite collision-free Lennard–Jones problem has a global minimizer. -/
theorem ljCluster_global_minimizer_exists {d N : ℕ} (hd : 0 < d) :
    ∃ X : Config d N, GlobalMinimizer (ljEnergy d N) X := by
  sorry

end Coelestis.ClassicalDynamics
