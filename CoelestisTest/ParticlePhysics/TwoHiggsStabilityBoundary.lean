import Coelestis.ParticlePhysics.TwoHiggsStabilityBoundary

/-! PP-15 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open TwoHiggsDoublet
namespace Coelestis.ParticlePhysics.Test

-- Known answer: the unshifted case m = 0 agrees with Physlib's instability result.
example : ¬ PotentialIsStable (shiftedStabilityCounterExample 0) := by
  rw [shifted_twoHiggs_stable_iff]
  norm_num

-- Non-vacuity: a positive diagonal mass restores stability.
example : PotentialIsStable (shiftedStabilityCounterExample 1) :=
  (shifted_twoHiggs_stable_iff 1).mpr one_pos

end Coelestis.ParticlePhysics.Test
