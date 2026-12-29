import CoelestisStatements.CondensedMatter.LandauFermiLiquid
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# CD-97 · Fermi-surface density of states from momentum-space counting

At zero temperature the three-dimensional isotropic continuum model fills
the momentum ball. The model assigns one momentum state per `(2πℏ)^3`
of momentum volume per spin and per unit spatial volume. The two-spin
count is the ball volume times twice that normalization. For a continuous
local inverse of the radial dispersion, a nonzero Fermi velocity
`p_F / m*` gives the derivative of the radius with respect to energy.
Differentiating the count recovers the existing `fermiDOS` and the
one-spin response to a prescribed energy shift. This uses the supplied
continuum counting and dispersion hypotheses. It does not establish a
microscopic quasiparticle spectrum or a finite-box counting limit.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Occupied momentum states per unit spatial volume, including both spins. -/
noncomputable def fermiBallParticleDensity (ħ p : ℝ) : ℝ :=
  2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) p) /
    (2 * Real.pi * ħ) ^ 3

/-- The continuum count of two spin states over the occupied momentum ball. -/
theorem fermi_ball_particle_density_eq {ħ p : ℝ} (hħ : 0 < ħ) (hp : 0 ≤ p) :
    fermiBallParticleDensity ħ p = p ^ 3 / (3 * Real.pi ^ 2 * ħ ^ 3) := by
  sorry

/-- The energy derivative of the two-spin count is the density of states
used in the Landau response equations. -/
theorem fermi_ball_density_of_states {mass pF ħ εF : ℝ} (disp radius : ℝ → ℝ)
    (hm : 0 < mass) (hpF : 0 < pF) (hħ : 0 < ħ)
    (hFermi : radius εF = pF) (hRadius : ContinuousAt radius εF)
    (hDispersion : HasDerivAt disp (pF / mass) pF)
    (hInverse : ∀ᶠ e in 𝓝 εF, disp (radius e) = e) :
    HasDerivAt (fun e => fermiBallParticleDensity ħ (radius e)) (fermiDOS mass pF ħ) εF := by
  sorry

/-- A prescribed first-order spin-channel energy shift changes that channel's
density with slope equal to half the two-spin density of states times the shift. -/
theorem fermi_ball_single_spin_occupation_response {mass pF ħ εF : ℝ}
    (disp radius : ℝ → ℝ) (δ : ℝ)
    (hm : 0 < mass) (hpF : 0 < pF) (hħ : 0 < ħ)
    (hFermi : radius εF = pF) (hRadius : ContinuousAt radius εF)
    (hDispersion : HasDerivAt disp (pF / mass) pF)
    (hInverse : ∀ᶠ e in 𝓝 εF, disp (radius e) = e) :
    HasDerivAt (fun t => fermiBallParticleDensity ħ (radius (εF + t * δ)) / 2)
      ((fermiDOS mass pF ħ / 2) * δ) 0 := by
  sorry

end Coelestis.CondensedMatter
