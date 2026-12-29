import CoelestisStatements.Microstructure.AllenCahnIntervalRemainderContinuityAssembly
import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Joint continuity of the frozen-source cancellation

Split the heat-smoothed frozen source into the initial data and its
time increment. The former has summable initial Fourier coefficients.
The latter is bounded by the three-quarter time Hölder estimate and
the heat damping, giving a uniform summable Fourier majorant. Together
with the continuous frozen remainder, this gives a jointly continuous
representative of the Duhamel time derivative, including time zero.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle
open scoped ENNReal Topology Interval

namespace Coelestis.Microstructure

/-- Three-quarter Hölder forcing, a zero mean, and absolute initial Fourier
summability give a jointly continuous representative of the time derivative. -/
theorem allenCahn_interval_duhamel_continuous_time_rhs (ell T B : ℝ) (hEll : 0 < ell)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hMean : ∀ t ∈ Icc 0 T, allenCahnIntervalFourier (g t) 0 = 0)
    (hInitial : Summable (fun k : ℤ => ‖allenCahnIntervalFourier (g 0) k‖))
    (hHolder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖g s - g t‖ ≤ B * (t - s) ^ (3 / 4 : ℝ)) :
    ∃ H : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ),
      ∀ (t : Icc (0 : ℝ) T) (k : ℤ), AddCircle.fourierCoeff (H.curry t) k =
        allenCahnIntervalFourier (g t) k -
        ((((k : ℝ) * Real.pi / ell) ^ 2 : ℝ) : ℂ) *
          allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k := by
  sorry

end Coelestis.Microstructure
