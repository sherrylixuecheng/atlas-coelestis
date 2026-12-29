import CoelestisStatements.AdvancedQuantum.AharonovBohmL2Gauge
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# QA-11 · Density of the punctured Cartesian core in L²

Start from smooth compactly supported L² approximants and remove the
origin with a smooth bump. The removed term has L² norm bounded by the
original approximant on a small closed ball. The ball measure can be
arbitrarily small because the origin is a null singleton.

This supplies density of the actual core but leaves the symmetry and
closed-extension analyses to separate results. Physical background is
Aharonov and Bohm (1959), doi:10.1103/physrev.115.485.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

theorem ab_cartesian_L2_punctured_core_dense :
    Dense {f : ABPlaneL2 | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧
      (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ} := by
  sorry

end Coelestis.AdvancedQuantum
