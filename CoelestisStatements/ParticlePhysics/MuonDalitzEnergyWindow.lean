import CoelestisStatements.ParticlePhysics.MuonDalitzJacobian
import CoelestisStatements.ParticlePhysics.MuonDecay
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PP-17 · Angular measure transport and the integrated muon width

For massless final states in the muon rest frame, take the normalized
angular density after spatial momentum conservation and overall-angle
integration as in PP-54. The total-energy defect is
E + B + √(E² + B² + 2 E B c) − m, with relative cosine −1 < c < 1.
At positive E and B it transports the angular density to the constant
density m²/(128π³) on (2 max(E,B) − m, 2(E+B) − m). The equal-energy
case is included because the recoil only vanishes at an excluded endpoint.

Replace the energy delta by a normalized symmetric window of half-width ε.
For the massless Fermi weight, its fully integrated width tends to
G² m⁵/(192π³). The proof takes the limit after both energy integrals and
treats the Dalitz boundaries as null sets. The angular normalization and
spin-averaged Fermi weight are inputs to this phase-space result. The same
polynomial in y extends the on-shell Fermi weight to the full energy square
at positive window width, including its signed values for y > 1.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- The regularized width with a symmetric total-energy window. The selected
daughter energies are mx/2 and my/2, with 0 < x,y < 2. For 0 < ε < m,
the window has no support when either selected daughter's energy is at least m. -/
noncomputable def muonEnergyWindowWidth (G m ε : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 2, ∫ y in Ioo (0 : ℝ) 2,
    (1 / (2 * m)) * (16 * G ^ 2 * m ^ 4 * (y * (1 - y))) *
      ∫ c in Ioo (-1 : ℝ) 1,
        muonAngularWeight m (m * x / 2) (m * y / 2) c *
          (Ioo (-ε) ε).indicator (fun _ => 1 / (2 * ε))
            (m * x / 2 + m * y / 2 + muonRecoilEnergy (m * x / 2) (m * y / 2) c - m)

/-- The energy-defect coordinate transports the angular density to a flat
density on its image interval, for arbitrary test integrands. -/
theorem muon_angular_energy_pushforward (m E B : ℝ) (hE : 0 < E) (hB : 0 < B)
    (f : ℝ → ℝ) :
    (∫ c in Ioo (-1 : ℝ) 1, muonAngularWeight m E B c *
      f (E + B + muonRecoilEnergy E B c - m)) =
      (m ^ 2 / (128 * Real.pi ^ 3)) *
        ∫ w in Ioo (2 * max E B - m) (2 * (E + B) - m), f w := by
  sorry

/-- The shrinking energy window gives the integrated massless tree-level
Fermi width, with both reduced-energy variables already integrated. -/
theorem muon_energy_window_width_tendsto (G m : ℝ) (hm : 0 < m) :
    Tendsto (muonEnergyWindowWidth G m) (𝓝[>] 0)
      (𝓝 (G ^ 2 * m ^ 5 / (192 * Real.pi ^ 3))) := by
  sorry

end Coelestis.ParticlePhysics
