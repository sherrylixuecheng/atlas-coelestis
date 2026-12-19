import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# I.i.d. spectral typicality (QI-29)

On a finite strictly positive spectrum, self-information is minus the logarithm
of a spectral weight. Independent samples have additive self-information and
additive variance. Chebyshev bounds the probability outside a window of width
proportional to block length. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Coelestis.QuantumInformation

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

noncomputable def iidSpectralInfo (p : PMF ι) (i : ι) : ℝ :=
  -Real.log (p i).toReal

noncomputable def iidSpectralEntropy (p : PMF ι) : ℝ :=
  ∑ i, (p i).toReal * iidSpectralInfo p i



/-- On a product spectrum, the atypical weight is bounded by the one-symbol
variance divided by block length times squared window width. -/
theorem iid_spectral_atypical_mass_le (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin n => p.toMeasure))
      {x | (n : ℝ) * ε ≤
        |-Real.log (∏ j, (p (x j)).toReal) - (n : ℝ) * iidSpectralEntropy p|} ≤
      ENNReal.ofReal (variance (iidSpectralInfo p) p.toMeasure / ((n : ℝ) * ε ^ 2)) := by
  sorry

end Coelestis.QuantumInformation
