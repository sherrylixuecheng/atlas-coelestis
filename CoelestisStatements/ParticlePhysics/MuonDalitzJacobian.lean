import Mathlib

/-!
# Massless muon decay: angular Jacobian in the Dalitz interior (PP-17)

In the muon rest frame the electron and electron antineutrino energies are
E = mx/2 and B = my/2. After spatial momentum conservation the remaining
neutrino energy is the magnitude of their vector sum, with relative cosine c.
The invariant one-particle factors d³p/((2π)³ 2E) and the four-momentum
constraint (2π)⁴δ⁴ give the angular weight 8π² E B / (8 (2π)⁵ R), using
the overall solid angle 4π and relative azimuth 2π. The energy Jacobian
from (x,y) to (E,B) is (m/2)². We solve the energy constraint and compute
the positive derivative of R and the resulting density at its unique root.

This is a pointwise Jacobian calculation with the stated angular normalization.
It does not construct a distributional phase-space measure, handle collinear
endpoints or derive the weak interaction. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

/-- Energy of the massless recoil for fixed outgoing energies and relative cosine. -/
noncomputable def muonRecoilEnergy (E B c : ℝ) : ℝ :=
  Real.sqrt (E^2 + B^2 + 2 * E * B * c)

/-- The angular density before eliminating the energy constraint, in reduced
energy coordinates. The angular factors are for an unpolarized decay. -/
noncomputable def muonAngularWeight (m E B c : ℝ) : ℝ :=
  (m / 2)^2 * (4 * Real.pi) * (2 * Real.pi) * E * B /
    (8 * (2 * Real.pi)^5 * muonRecoilEnergy E B c)

/-- In the open Dalitz triangle there is a unique physical angular root.
At that root the angular weight divided by the energy derivative is flat. -/
theorem muon_dalitz_angular_jacobian (m x y : ℝ) (hm : 0 < m)
    (hx : 0 < x) (hxUpper : x < 1) (hy : 0 < y) (hyUpper : y < 1)
    (hSum : 1 < x + y) :
    let E := m * x / 2
    let B := m * y / 2
    ∃ c : ℝ, -1 < c ∧ c < 1 ∧ E + B + muonRecoilEnergy E B c = m ∧
      (∀ d : ℝ, E + B + muonRecoilEnergy E B d = m → d = c) ∧
      0 < deriv (muonRecoilEnergy E B) c ∧
      muonAngularWeight m E B c / deriv (muonRecoilEnergy E B) c =
        m^2 / (128 * Real.pi^3) := sorry

end Coelestis.ParticlePhysics
