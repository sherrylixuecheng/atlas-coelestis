import CoelestisStatements.AMOPhysics.WeisskopfWignerExponentialMemory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# AM-07 · Overdamped amplitude for a single exponential memory kernel

In the real resonant memory model, let `p < q` be positive decay rates.
The memory rate is `p+q` and the amplitude-to-lag coupling is `pq/(p+q)`.
The distinct roots give a two-exponential trajectory. For positive time
the lag is positive and the amplitude strictly decreases while remaining
positive. Multiplication by `exp(pt)` extracts its nonzero slow-mode
coefficient. The result concerns the single exponential kernel.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The real normalized resonant amplitude for distinct decay rates. -/
noncomputable def weisskopfWignerOverdampedAmplitude (p q t : ℝ) : ℝ :=
  (q * Real.exp (-p * t) - p * Real.exp (-q * t)) / (q - p)

/-- The causal-memory lag along the overdamped trajectory. -/
noncomputable def weisskopfWignerOverdampedLag (p q t : ℝ) : ℝ :=
  (p + q) * (Real.exp (-p * t) - Real.exp (-q * t)) / (q - p)

/-- The explicit trajectory realizes the initial-value equations and the
normalized causal exponential convolution. -/
theorem weisskopfWigner_overdamped_solves (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    weisskopfWignerOverdampedAmplitude p q 0 = 1 ∧
      weisskopfWignerOverdampedLag p q 0 = 0 ∧
      (∀ t : ℝ,
        HasDerivAt (weisskopfWignerOverdampedAmplitude p q)
          (-(p * q / (p + q)) * weisskopfWignerOverdampedLag p q t) t ∧
        HasDerivAt (weisskopfWignerOverdampedLag p q)
          ((p + q) * (weisskopfWignerOverdampedAmplitude p q t -
            weisskopfWignerOverdampedLag p q t)) t) ∧
      ∀ t ≥ 0, weisskopfWignerOverdampedLag p q t =
        ∫ s in (0 : ℝ)..t, (p + q) * Real.exp (-(p + q) * (t - s)) *
          weisskopfWignerOverdampedAmplitude p q s := by
  sorry

/-- The amplitude stays positive and strictly decreases on the whole
forward trajectory. -/
theorem weisskopfWigner_overdamped_positive_decreasing (p q : ℝ)
    (hp : 0 < p) (hpq : p < q) :
    (∀ t ≥ 0, 0 < weisskopfWignerOverdampedAmplitude p q t) ∧
      StrictAntiOn (weisskopfWignerOverdampedAmplitude p q) (Ici 0) := by
  sorry

/-- The slow exponent and its coefficient determine the asymptotic amplitude. -/
theorem weisskopfWigner_overdamped_slow_coefficient (p q : ℝ) (hpq : p < q) :
    Tendsto (fun t : ℝ => Real.exp (p * t) * weisskopfWignerOverdampedAmplitude p q t)
      atTop (𝓝 (q / (q - p))) := by
  sorry

end Coelestis.AMOPhysics
