import CoelestisStatements.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# MK-14 · An odd real mild fixed point for interval heat

The causal interval heat integral contracts continuous trajectories in
the supremum-in-time `L²` norm when the time length times the global
Lipschitz constant of the force is less than one. The odd real sector
is closed and invariant under the integral, so Banach's theorem gives
a unique solution with zero initial value and real sine modes.

The input is an already-defined, globally Lipschitz source on Fourier
`L²` that preserves the odd real sector. Application to the physical
radial Allen–Cahn source requires its action on `L²` equivalence
classes and the corresponding spatial identification. Classical
regularity is a separate step.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal ComplexConjugate

namespace Coelestis.Microstructure

/-- The Fourier coordinates of a real odd interval extension. -/
def allenCahnIntervalOddReal (v : AllenCahnIntervalL2) : Prop :=
  ∀ k : ℤ, allenCahnIntervalFourier v (-k) = -allenCahnIntervalFourier v k ∧
    conj (allenCahnIntervalFourier v k) = -allenCahnIntervalFourier v k

/-- A globally Lipschitz force preserving the odd real sector has a
unique zero-initial-data mild solution on a short interval. -/
theorem allenCahn_interval_mild_exists_unique (ell T : ℝ) (hT : 0 ≤ T)
    (N : AllenCahnIntervalL2 → AllenCahnIntervalL2) (L : ℝ≥0)
    (hLip : LipschitzWith L N) (hShort : T * (L : ℝ) < 1)
    (hPreserves : ∀ v, allenCahnIntervalOddReal v → allenCahnIntervalOddReal (N v)) :
    ∃! u : C(Icc (0 : ℝ) T, AllenCahnIntervalL2),
      (∀ t, allenCahnIntervalOddReal (u t)) ∧
        ∀ t, u t = allenCahnIntervalDuhamel ell (fun s => N (u (projIcc 0 T hT s))) t := by
  sorry

end Coelestis.Microstructure
