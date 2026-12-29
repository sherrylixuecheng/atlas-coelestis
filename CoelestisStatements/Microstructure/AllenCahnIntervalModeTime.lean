import CoelestisStatements.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import CoelestisStatements.Microstructure.AllenCahnIntervalFrozenSource

/-!
# MK-14 · Time equation for each forced heat mode

The scalar integrating factor writes a Fourier coefficient of the
causal heat response as an exponential times a primitive of the
weighted forcing. The fundamental theorem of calculus then gives its
exact time derivative on the closed nonnegative axis, interpreted
one-sidedly at the initial endpoint.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set
open scoped Topology Interval

namespace Coelestis.Microstructure

/-- A Duhamel mode solves its scalar forced heat equation, including the
right derivative at zero. -/
theorem allenCahn_interval_duhamel_mode_hasDerivWithinAt (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (k : ℤ) :
    let decay := ((k : ℝ) * Real.pi / ell) ^ 2
    let mode := fun s => allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g s) k
    HasDerivWithinAt mode
      (allenCahnIntervalFourier (g t) k - (decay : ℂ) * mode t) (Ici 0) t := by
  sorry

end Coelestis.Microstructure
