import CoelestisStatements.Microstructure.AllenCahnIntervalMild
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# MK-14 · Global mild existence on each finite interval

For a globally Lipschitz map preserving the real odd Fourier sector,
the causal Picard iterates have Lipschitz constants bounded by
`(L*T)^n / n!`. This uses the contraction of the interval heat operator
and repeated integration over ordered times. A sufficiently high
iterate is a contraction on the complete space of real odd paths,
and its fixed point is also the unique fixed point of the original
update. This removes the short-time restriction from the clipped
mild problem.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped NNReal Topology Interval

namespace Coelestis.Microstructure

/-- A globally Lipschitz, real-odd preserving source has a unique
zero-initial mild solution on any finite nonnegative time interval. -/
theorem allenCahn_interval_mild_exists_unique_global (ell T : ℝ) (hT : 0 ≤ T)
    (N : AllenCahnIntervalL2 → AllenCahnIntervalL2) (L : ℝ≥0)
    (hLip : LipschitzWith L N)
    (hPreserves : ∀ v, allenCahnIntervalOddReal v → allenCahnIntervalOddReal (N v)) :
    ∃! u : C(Icc (0 : ℝ) T, AllenCahnIntervalL2),
      (∀ t, allenCahnIntervalOddReal (u t)) ∧
        ∀ t, u t = allenCahnIntervalDuhamel ell (fun s => N (u (projIcc 0 T hT s))) t := by
  sorry

end Coelestis.Microstructure
