import CoelestisStatements.Microstructure.AllenCahnIntervalModeTime
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# MK-14 · Time derivative from a continuous modal right-hand side

A jointly continuous representative of the forced heat right-hand
side determines the derivative of the jointly continuous Duhamel
profile. Integrating in the space of continuous circle profiles and
applying each continuous Fourier coordinate map identifies the
primitive with the Duhamel trajectory. The time derivative in the
sup norm follows from the fundamental theorem of calculus, with
one-sided derivatives at the two endpoints.

The result uses an explicitly supplied continuous representative
of the modal right-hand side. That continuity is a separate step in
the radial existence argument.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle
open scoped ENNReal Topology Interval

namespace Coelestis.Microstructure

/-- A jointly continuous modal right-hand side is the time derivative
of the continuous Duhamel profile in the uniform spatial norm. -/
theorem allenCahn_interval_duhamel_time_derivative (ell T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (U H : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ))
    (hU : ∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ (U.curry t) =
      allenCahnIntervalDuhamel ell g t)
    (hH : ∀ (t : Icc (0 : ℝ) T) (k : ℤ), AddCircle.fourierCoeff (H.curry t) k =
      allenCahnIntervalFourier (g t) k -
      ((((k : ℝ) * Real.pi / ell) ^ 2 : ℝ) : ℂ) *
        allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s : ℝ => U.curry (projIcc 0 T hT s))
        (H.curry t) (Icc 0 T) t := by
  sorry

end Coelestis.Microstructure
