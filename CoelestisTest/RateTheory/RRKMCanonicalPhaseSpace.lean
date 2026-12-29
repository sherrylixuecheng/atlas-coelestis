import Coelestis.RateTheory.RRKMCanonicalPhaseSpace

/-!
# Tests for RT-07 · Canonical phase-space RRKM rate

The harmonic energy integral recovers the volume of the sublevel at energy (2) for one
unit oscillator. Two unit reactant oscillators and one unit transition-state oscillator give the
canonical rate (exp(-1)) with unit threshold, reaction-coordinate mass and temperature.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory.RT07CanonicalTest

open MeasureTheory Set

example :
    (∫ z, (Iic (2 : ℝ)).indicator (fun _ => (1 : ℝ))
      (harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) z)) = 2 := by
  rw [harmonic_phaseSpace_integral_energy _ _ (fun _ => one_pos) (fun _ => one_pos) _
    (measurable_const.indicator measurableSet_Iic)]
  have hfun : (fun E => classicalDensity 1 (fun _ : Fin 1 => 1) E *
      (Iic (2 : ℝ)).indicator (fun _ => 1) E) = (Iic (2 : ℝ)).indicator (fun _ => 1) := by
    funext E
    simp [classicalDensity]
  rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic (2 : ℝ) ∩ Ioi 0 = Ioc 0 2 := Set.inter_comm _ _
  rw [hset]
  simp [integral_const, measureReal_def, Real.volume_Ioc]

example :
    (∫ z, tsPhaseSpaceRate 1 1 1
        (harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1))
        (deriv (phaseSpaceCount 1
          (harmonicHamiltonian (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1))))
        (harmonicHamiltonian (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) z) *
        Real.exp (-harmonicHamiltonian (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) z / (1 * 1))) /
      (∫ z, Real.exp (-harmonicHamiltonian (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) z / (1 * 1))) =
      Real.exp (-1) := by
  rw [tsPhaseSpaceRate_harmonic_canonical_average (n := 1) one_pos _ _ _ _ _ _ _ one_pos one_pos
    (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)
    one_pos 1 1 one_pos one_pos]
  simp

end Coelestis.RateTheory.RT07CanonicalTest
