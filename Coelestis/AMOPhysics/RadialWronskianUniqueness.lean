import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# AM-36 · Radial proportionality on the positive half-line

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
  let W := fun r => f r * dg r - df r * g r
  have hd : ∀ r, 0 < r → HasDerivAt W 0 r := by
    intro r hr
    convert ((hf r hr).fun_mul (hdg r hr)).fun_sub ((hdf r hr).fun_mul (hg r hr)) using 1
    ring
  obtain ⟨w, hw⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    ((convex_Ioi (0 : ℝ)).isPreconnected)
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
  have hlimW := tendsto_const_nhds (f := 𝓝[>] (0 : ℝ)) (x := w)
  have hlim : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    refine hlimW.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (hw r hr).symm
  have hw0 : w = 0 := tendsto_nhds_unique hlim hOrigin
  have hRatio : ∀ r, 0 < r → HasDerivAt (fun x => f x / g x) 0 r := by
    intro r hr
    have hrW : f r * dg r - df r * g r = 0 := (hw r hr).trans hw0
    have hDiff := (hf r hr).div (hg r hr) (hG r hr)
    have hNum : df r * g r - f r * dg r = 0 := by linarith
    change HasDerivAt (f / g) 0 r
    simpa [hNum] using hDiff
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    ((convex_Ioi (0 : ℝ)).isPreconnected)
    (fun r hr => (hRatio r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hRatio r hr).deriv)
  exact ⟨c, fun r hr => (div_eq_iff (hG r hr)).mp (hc r hr)⟩

end Coelestis.AMOPhysics
