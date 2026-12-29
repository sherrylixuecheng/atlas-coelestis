import Coelestis.NuclearPhysics.BohrWheelerDropThreshold
import CoelestisTest.NuclearPhysics.BohrWheelerSurfaceArea

/-!
# Tests for NP-16 · Geometric quadrupole threshold

The explicit incompressible scale gives a witness with radius and surface tension both
equal to one. Its fissility is below one, so the total energy increases under every
sufficiently small nonzero quadrupole deformation. The Coulomb energy at zero
amplitude is also checked independently of the assembled threshold.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.BohrWheelerDropThresholdTest

open Real Filter Coelestis.NuclearPhysics.BohrWheelerSurfaceAreaTest
open scoped Topology

example : coulombSelfEnergy (quadrupoleDrop 1 (volumeScale 0) 0) = 16 * π ^ 2 / 15 := by
  have hScale : volumeScale 0 = 1 := by simp [volumeScale]
  have hDrop : quadrupoleDrop 1 (volumeScale 0) 0 = Metric.ball 0 1 := by
    rw [hScale]
    ext x
    simp [quadrupoleDrop, quadrupoleShape]
  rw [hDrop]
  simpa only [one_pow, mul_one] using coulombSelfEnergy_ball 1 one_pos

example : ∀ᶠ α in 𝓝[≠] 0,
    axisymmetricArea (quadrupoleShape 1 (volumeScale 0) 0) +
        coulombSelfEnergy (quadrupoleDrop 1 (volumeScale 0) 0) <
      axisymmetricArea (quadrupoleShape 1 (volumeScale α) α) +
        coulombSelfEnergy (quadrupoleDrop 1 (volumeScale α) α) := by
  obtain ⟨_, _, hSurface, hCoulomb, _, _, _, _, hStable, _⟩ :=
    bohrWheeler_quadrupole_drop_threshold 1 1 one_pos one_pos volumeScale (volumeScale_spec 1)
  dsimp only at hSurface hCoulomb
  have hBelow : coulombSelfEnergy (quadrupoleDrop 1 (volumeScale 0) 0) /
      (2 * (1 * axisymmetricArea (quadrupoleShape 1 (volumeScale 0) 0))) < 1 := by
    rw [hSurface, hCoulomb, div_lt_one (by positivity)]
    norm_num
    nlinarith [pi_pos, mul_pos pi_pos (sub_pos.mpr pi_lt_four)]
  simpa only [one_mul] using hStable hBelow

end Coelestis.NuclearPhysics.BohrWheelerDropThresholdTest
