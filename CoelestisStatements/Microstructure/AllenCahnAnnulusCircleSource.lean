import CoelestisStatements.Microstructure.AllenCahnAnnulusMildAssembly
import CoelestisStatements.Microstructure.AllenCahnIntervalTemporalHolder

/-!
# MK-14 · The actual annular force on Fourier states

Compose positive real restriction, the clipped radial interval source,
and isometric odd extension. This constructs the source on Fourier
`L²` with explicit Lipschitz constant, real odd outputs, and the
physical pointwise source after restriction almost everywhere. For a
mild trajectory driven by this source, the causal heat estimate
transfers temporal exponent one half to its forcing history.

The temporal bound does not assume classical derivatives of the mild
trajectory. It is the forcing input for the frozen-source spatial
regularity argument.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coelestis.Microstructure

/-- The actual clipped annular source on Fourier states preserves the real
odd sector, agrees with the restricted pointwise equation almost everywhere,
and has a half-Hölder history along a mild solution. -/
theorem allenCahn_annulus_circle_source (ε m M a b : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M) (hε : 0 < ε)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f))) :
    let L := (|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal *
      ‖allenCahnRealPositiveRestriction‖₊
    ∃ N : AllenCahnIntervalL2 → AllenCahnIntervalL2,
      LipschitzWith L N ∧ (∀ q, allenCahnIntervalOddReal (N q)) ∧
      (∀ q, allenCahnRealPositiveRestriction (N q) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun y => allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y)
          (allenCahnRealPositiveRestriction q y)) ∧
      ∀ (T : ℝ) (hT : 0 ≤ T) (v : C(Icc (0 : ℝ) T, AllenCahnIntervalL2)),
        (∀ t, v t = allenCahnIntervalDuhamel (b - a) (fun s => N (v (projIcc 0 T hT s))) t) →
        ∃ C ≥ 0, (∀ t, ‖N (v t)‖ ≤ C) ∧
          ∀ s t : Icc (0 : ℝ) T, (s : ℝ) ≤ t →
            ‖N (v t) - N (v s)‖ ≤
              (L : ℝ) * C * (T + 2 + Real.sqrt T) * Real.sqrt ((t : ℝ) - (s : ℝ)) := by
  sorry

end Coelestis.Microstructure
