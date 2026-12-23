import Mathlib

/-!
# AM-19 · Detuned shaped-pulse STIRAP

The rotating dark, bright and intermediate amplitudes are d, b and −i c.
The suffixes R and I give their real and imaginary parts in these coordinates.
The common coupling is A Ω, the angle derivative is r Ω, and Δ is the
one-photon detuning. A second regular ratio s satisfies s Ω = r Δ.
A corrected dark amplitude cancels the fast coupling and detuning terms.
The estimate applies to differentiable solutions on normalized time [0,1].
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.AMOPhysics

/-- In the counterintuitive endpoint configuration the target population equals
the dark population. A regular detuning profile preserves the transfer limit. -/
theorem stirap_detuned_transfer {A K L : ℝ} (hA : 0 < A)
    (Ω θ r s Δ dr ds dR dI bR bI cR cI : ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hs : ∀ t ∈ Icc 0 1, HasDerivAt s (ds t) t)
    (hratio : ∀ t ∈ Icc 0 1, s t * Ω t = r t * Δ t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hL : ∀ t ∈ Icc 0 1, |ds t| + |s t * (r t * Ω t)| ≤ L)
    (hdR : ∀ t ∈ Icc 0 1, HasDerivAt dR (-(r t * Ω t) * bR t) t)
    (hdI : ∀ t ∈ Icc 0 1, HasDerivAt dI (-(r t * Ω t) * bI t) t)
    (hbR : ∀ t ∈ Icc 0 1, HasDerivAt bR (r t * Ω t * dR t - A * Ω t * cR t) t)
    (hbI : ∀ t ∈ Icc 0 1, HasDerivAt bI (r t * Ω t * dI t - A * Ω t * cI t) t)
    (hcR : ∀ t ∈ Icc 0 1, HasDerivAt cR (A * Ω t * bR t + Δ t * cI t) t)
    (hcI : ∀ t ∈ Icc 0 1, HasDerivAt cI (A * Ω t * bI t - Δ t * cR t) t)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = Real.pi / 2)
    (hdR0 : dR 0 = 1) (hdI0 : dI 0 = 0)
    (hbR0 : bR 0 = 0) (hbI0 : bI 0 = 0) (hcR0 : cR 0 = 0) (hcI0 : cI 0 = 0) :
    let P := (-Real.sin (θ 1) * dR 1 + Real.cos (θ 1) * bR 1) ^ 2 +
      (-Real.sin (θ 1) * dI 1 + Real.cos (θ 1) * bI 1) ^ 2
    0 ≤ 1 - P ∧ 1 - P ≤ 2 * (A * (K + |r 1|) + L + |s 1|) / A ^ 2 := by
  sorry

/-- The transfer population tends to one at fixed shape and detuning. -/
theorem stirap_detuned_limit {K L : ℝ} (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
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
    Tendsto (fun n => dR n 1 ^ 2 + dI n 1 ^ 2) atTop (𝓝 1) := by
  sorry

end Coelestis.AMOPhysics
