import Mathlib

/-!
# PL-13 · Penrose stability of single-humped equilibria (general, not necessarily even)

Setting: the one-dimensional normalized electrostatic Fourier mode equations around a homogeneous
equilibrium with velocity derivative `h = f₀′`, in the convention of `Plasma.PenroseNormalizedModes`:
a growing normal mode at phase velocity `z` (`0 < z.im`) and wave number `k` is an integrable velocity
perturbation `f` with `(v − z) f(v) = h(v)` (Vlasov at unit field) and `∫ f = k²` (Poisson).

Version: the single-hump case of the Penrose criterion. If `h(v)(v − v₀) ≤ 0` almost everywhere for
some `v₀` (the equilibrium increases up to `v₀` and decreases after it), then whenever the response
`∫ f` is real it is non-positive, so no growing mode exists at any nonzero wave number. This is the
stability statement for single-humped profiles in Penrose (1960) and Mouhot–Villani (2011),
Proposition 2.1(b) (decreasing marginals about `0`); here the centre `v₀` is arbitrary and the
profile need not be even.

Proof sketch: with `z = u + iγ`, the real part of `f(v)(1 + i(v₀ − u)/γ)` equals
`h(v)(v − v₀)/|v − z|² ≤ 0`; if `∫ f` is real, the integral of that real part is `∫ f`.

Not covered: the general Penrose criterion (equilibria with interior minima, the Penrose functional
`∫ (f₀(v) − f₀(v₀))/(v − v₀)² dv`, the Nyquist/argument-principle step) and the derivation of the
mode equations from the Vlasov–Poisson system.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter

/-- Pointwise weight identity behind the single-hump argument. -/
theorem penrose_single_hump_weight (h v v₀ : ℝ) (z : ℂ) (hz : 0 < z.im) :
    ((h : ℂ) / ((v : ℂ) - z) * (1 + (((v₀ - z.re) / z.im : ℝ) : ℂ) * Complex.I)).re =
      h * (v - v₀) / Complex.normSq ((v : ℂ) - z) := by
  sorry

/-- For a single-humped equilibrium, a real response of a growing normal mode is non-positive. -/
theorem penrose_single_hump_response_nonpos (h : ℝ → ℝ) (v₀ : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, h v * (v - v₀) ≤ 0)
    (z : ℂ) (hz : 0 < z.im) (f : ℝ → ℂ) (hf : Integrable f)
    (hTransport : ∀ v : ℝ, ((v : ℂ) - z) * f v = (h v : ℂ))
    (hReal : (∫ v, f v).im = 0) :
    (∫ v, f v).re ≤ 0 := by
  sorry

/-- A single-humped equilibrium has no growing normal mode at any nonzero wave number. -/
theorem penrose_single_hump_no_growing_mode (h : ℝ → ℝ) (v₀ : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, h v * (v - v₀) ≤ 0) (k : ℝ) (hk : k ≠ 0) :
    ¬ ∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ v : ℝ, ((v : ℂ) - z) * f v = (h v : ℂ)) ∧ (∫ v, f v) = (k : ℂ) ^ 2 := by
  sorry

end Coelestis.Plasma
