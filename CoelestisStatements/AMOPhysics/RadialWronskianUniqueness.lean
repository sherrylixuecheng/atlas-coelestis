import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# AM-37 · Radial proportionality on the positive half-line

Two real radial amplitudes satisfying the same reduced Schrödinger equation
at the same energy and angular momentum satisfy f″=q f and g″=q g.
The Wronskian is constant on the positive radius interval. If its right
limit at zero vanishes and the reference solution is nodeless for all
positive radii, the amplitudes are proportional on the positive half-line.
This conditional ODE result does not establish regularity at the origin or
uniqueness across nodes.
-/

namespace Coelestis.AMOPhysics

open Set Filter Topology

/-- A vanishing origin Wronskian fixes the scale relative to a nodeless solution. -/
theorem radial_wronskian_proportional {f g df dg q : ℝ → ℝ}
    (hf : ∀ r, 0 < r → HasDerivAt f (df r) r)
    (hg : ∀ r, 0 < r → HasDerivAt g (dg r) r)
    (hdf : ∀ r, 0 < r → HasDerivAt df (q r * f r) r)
    (hdg : ∀ r, 0 < r → HasDerivAt dg (q r * g r) r)
    (hG : ∀ r, 0 < r → g r ≠ 0)
    (hOrigin : Tendsto (fun r => f r * dg r - df r * g r) (𝓝[>] 0) (𝓝 0)) :
    ∃ c : ℝ, ∀ r, 0 < r → f r = c * g r := by
  sorry

end Coelestis.AMOPhysics
