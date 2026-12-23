import Mathlib
import CoelestisStatements.AMOPhysics.StirapDetunedTransfer

/-!
# AM-19 · Resonant STIRAP for shaped pulses

On normalized time [0,1] let half the pump and Stokes Rabi frequencies
be A Ω sin θ and A Ω cos θ. At zero detuning the amplitudes (x, −i c, y)
satisfy the real equations below. The angle runs from zero to π/2.
Write θ' = r Ω with r differentiable and |r'| ≤ K. The derivative of
A (x cos θ − y sin θ) + r c is exactly r' c. Norm conservation and
the mean value estimate therefore control transfer uniformly as A grows.
This argument requires a regular ratio, not a uniform sweep or constant gap.
It assumes a solution and does not treat one-photon detuning or losses.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.AMOPhysics

/-- Bare-state population estimate, including the intermediate-state amplitude. -/
theorem stirap_shaped_transfer {A K : ℝ} (hA : 0 < A)
    (Ω θ r dr x c y : ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hx : ∀ t ∈ Icc 0 1, HasDerivAt x (-A * Ω t * Real.sin (θ t) * c t) t)
    (hc : ∀ t ∈ Icc 0 1, HasDerivAt c
      (A * Ω t * (Real.sin (θ t) * x t + Real.cos (θ t) * y t)) t)
    (hy : ∀ t ∈ Icc 0 1, HasDerivAt y (-A * Ω t * Real.cos (θ t) * c t) t)
    (h0 : θ 0 = 0) (h1 : θ 1 = Real.pi / 2)
    (hx0 : x 0 = 1) (hc0 : c 0 = 0) (hy0 : y 0 = 0) :
    0 ≤ 1 - y 1 ^ 2 ∧ 1 - y 1 ^ 2 ≤ 2 * (K + |r 1|) / A := by
  sorry

/-- Increasing the common pulse scale gives unit transfer for fixed pulse shape. -/
theorem stirap_shaped_limit {K : ℝ} (A : ℕ → ℝ) (ha : ∀ n, 0 < A n)
    (hlim : Tendsto A atTop atTop) (Ω θ r dr : ℝ → ℝ) (x c y : ℕ → ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hx : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (x n) (-A n * Ω t * Real.sin (θ t) * c n t) t)
    (hc : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (c n)
      (A n * Ω t * (Real.sin (θ t) * x n t + Real.cos (θ t) * y n t)) t)
    (hy : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (y n) (-A n * Ω t * Real.cos (θ t) * c n t) t)
    (h0 : θ 0 = 0) (h1 : θ 1 = Real.pi / 2)
    (hx0 : ∀ n, x n 0 = 1) (hc0 : ∀ n, c n 0 = 0) (hy0 : ∀ n, y n 0 = 0) :
    Tendsto (fun n => y n 1 ^ 2) atTop (𝓝 1) := by
  sorry

/-- Combining corollary (AM-19.3): with a regular one-photon detuning, the bare
target-state population at the end of the pulse pair, written as
|−sin θ(1) d(1) + cos θ(1) b(1)|² in the dark and bright amplitudes, tends to one
as the common pulse scale A grows at fixed pulse shape and detuning profile. -/
theorem stirap_detuned_target_limit {K L : ℝ} (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hlim : Tendsto A atTop atTop)
    (Ω θ r s Δ dr ds : ℝ → ℝ) (dR dI bR bI cR cI : ℕ → ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hs : ∀ t ∈ Icc 0 1, HasDerivAt s (ds t) t)
    (hratio : ∀ t ∈ Icc 0 1, s t * Ω t = r t * Δ t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hL : ∀ t ∈ Icc 0 1, |ds t| + |s t * (r t * Ω t)| ≤ L)
    (hdR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (dR n) (-(r t * Ω t) * bR n t) t)
    (hdI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (dI n) (-(r t * Ω t) * bI n t) t)
    (hbR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (bR n) (r t * Ω t * dR n t - A n * Ω t * cR n t) t)
    (hbI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (bI n) (r t * Ω t * dI n t - A n * Ω t * cI n t) t)
    (hcR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (cR n) (A n * Ω t * bR n t + Δ t * cI n t) t)
    (hcI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (cI n) (A n * Ω t * bI n t - Δ t * cR n t) t)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = Real.pi / 2)
    (hdR0 : ∀ n, dR n 0 = 1) (hdI0 : ∀ n, dI n 0 = 0)
    (hbR0 : ∀ n, bR n 0 = 0) (hbI0 : ∀ n, bI n 0 = 0) (hcR0 : ∀ n, cR n 0 = 0) (hcI0 : ∀ n, cI n 0 = 0) :
    Tendsto (fun n => (-Real.sin (θ 1) * dR n 1 + Real.cos (θ 1) * bR n 1) ^ 2 +
      (-Real.sin (θ 1) * dI n 1 + Real.cos (θ 1) * bI n 1) ^ 2) atTop (𝓝 1) := by
  sorry

end Coelestis.AMOPhysics
