import CoelestisStatements.Electromagnetism.Cherenkov
import Mathlib

/-!
# EL-44 · Angular phase-matching integral for the Frank–Tamm spectrum

At fixed frequency, the direction cosine u is restricted to [-1,1]. The
transverse-current weight is 1-u² and the phase-matching centre is
a=c/(vn). Use a normalized rectangular approximate delta with half-width
w around a, clipped to the angular domain. Prove the full limit including
the endpoint a=1, where the weight vanishes, and the subthreshold region
a>1. Multiplication by the prescribed flux normalization recovers the
piecewise Frank–Tamm spectrum. Maxwell fields, the derivation of the
angular measure and flux normalization, and physical finite-track kernels
are outside this result.

Local proof author: GPT-6.2 Sol medium.
-/
set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter
open scoped Topology

/-- Rectangular phase-matching kernel applied to the transverse-current weight. -/
noncomputable def frankTammAngularWindow (a w : ℝ) : ℝ :=
  let lower := max (-1) (a - w)
  let upper := min 1 (a + w)
  if lower ≤ upper then (∫ u in lower..upper, 1 - u ^ 2) / (2 * w) else 0

/-- Away from cutoff on the emitting side, the finite-window error is exactly −w²/3. -/
theorem frankTamm_angular_window_interior (a w : ℝ) (hw : 0 < w)
    (hlo : -1 ≤ a - w) (hhi : a + w ≤ 1) :
    frankTammAngularWindow a w = 1 - a ^ 2 - w ^ 2 / 3 := by
  sorry

/-- The one-sided window converges to the physical angular factor for every positive phase centre. -/
theorem frankTamm_angular_window_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (frankTammAngularWindow a) (𝓝[>] 0) (𝓝 (if a < 1 then 1 - a ^ 2 else 0)) := by
  sorry

/-- The angular limit with a prescribed flux prefactor agrees with the piecewise spectrum. -/
theorem frankTamm_angular_spectrum_limit (q μ ω v c n : ℝ)
    (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    Tendsto (fun w => q ^ 2 * μ * ω / (4 * Real.pi) * frankTammAngularWindow (c / (v * n)) w)
      (𝓝[>] 0) (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  sorry


end Coelestis.Electromagnetism
