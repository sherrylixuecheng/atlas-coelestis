module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Compatibility for the two pre-4.37 Schwartz map calls in Physlib's 1D Hilbert space.
The new argument is a proof that the exponent is nonzero. Restrict these wrappers
to the original namespace and require that fact through typeclass inference. -/

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace QuantumMechanics.OneDimension.HilbertSpace.SchwartzMap

public theorem injective_toLp (p : ℝ≥0∞) (μ : Measure ℝ) [NeZero p]
    [μ.HasTemperateGrowth] [μ.IsOpenPosMeasure] :
    Function.Injective (fun f : 𝓢(ℝ, ℂ) ↦ f.toLp p μ) :=
  _root_.SchwartzMap.injective_toLp (NeZero.ne p) μ

public theorem coeFn_toLp (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) (μ : Measure ℝ)
    [NeZero p] [μ.HasTemperateGrowth] : f.toLp p μ =ᵐ[μ] f :=
  _root_.SchwartzMap.coeFn_toLp f (NeZero.ne p) μ

end QuantumMechanics.OneDimension.HilbertSpace.SchwartzMap
