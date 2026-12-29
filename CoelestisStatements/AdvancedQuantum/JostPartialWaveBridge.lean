import CoelestisStatements.AdvancedQuantum.JostPartialWaveOne
import CoelestisStatements.AdvancedQuantum.JostPartialWaveL

/-!
# QA-07 · The general `ℓ`-wave Jost function at `ℓ = 1` is the explicit `ℓ = 1` Jost function

**Theory.** At `ℓ = 1` the general Jost function of `JostPartialWaveL` (QA-07.8–QA-07.20) equals
the explicit `ℓ = 1` Jost function of `JostPartialWaveOne` (`jostFunction1_threshold`, `jostFunction1_levinson_unconditional`):
`jostFunctionL 1 R V k = jostFunction1 R V k` for every `R`, `V` and `k`.

**Setting and assumptions.** None: both functions are built from the same formulas.

**Not covered.** Nothing beyond the identity; it is an unnumbered bridge.

Catalogue: QA-07 (unnumbered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.AdvancedQuantum

/-- **Bridge (unnumbered).** At `ℓ = 1` the general `ℓ`-wave Jost function of `JostPartialWaveL`
equals the explicit `ℓ = 1` Jost function of `JostPartialWaveOne`, for every `R`, `V` and `k`. -/
theorem jostFunctionL_one (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    jostFunctionL 1 R V k = jostFunction1 R V k := by
  sorry

end Coelestis.AdvancedQuantum
