import Coelestis.QuantumInformation.IIDSpectralTypicality

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Coelestis.QuantumInformation

local instance : MeasurableSpace (Fin 1) := ⊤
local instance : MeasurableSingletonClass (Fin 1) := ⟨fun _ => trivial⟩

example : iidSpectralEntropy (PMF.pure (0 : Fin 1)) = 0 := by
  simp [iidSpectralEntropy, iidSpectralInfo, PMF.pure_apply]

example : (Measure.pi (fun _ : Fin 1 => (PMF.pure (0 : Fin 1)).toMeasure))
      {x | (1 : ℝ) ≤
        |-Real.log (∏ j, (PMF.pure (0 : Fin 1) (x j)).toReal) -
          iidSpectralEntropy (PMF.pure (0 : Fin 1))|} ≤
      ENNReal.ofReal (variance (iidSpectralInfo (PMF.pure (0 : Fin 1)))
        (PMF.pure (0 : Fin 1)).toMeasure) := by
  simpa using iid_spectral_atypical_mass_le (PMF.pure (0 : Fin 1))
    (by intro i; fin_cases i; simp [PMF.pure_apply]) 1 (by decide) 1 (by norm_num)

end Coelestis.QuantumInformation
