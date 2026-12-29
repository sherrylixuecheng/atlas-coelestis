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
  have hD : (v : ℂ) - z ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im hh
    simp at hi
    linarith
  have hN : Complex.normSq ((v : ℂ) - z) ≠ 0 := (Complex.normSq_pos.mpr hD).ne'
  rw [div_mul_eq_mul_div, Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im]
  field_simp [hz.ne', hN]
  ring

/-- For a single-humped equilibrium, a real response of a growing normal mode is non-positive. -/
theorem penrose_single_hump_response_nonpos (h : ℝ → ℝ) (v₀ : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, h v * (v - v₀) ≤ 0)
    (z : ℂ) (hz : 0 < z.im) (f : ℝ → ℂ) (hf : Integrable f)
    (hTransport : ∀ v : ℝ, ((v : ℂ) - z) * f v = (h v : ℂ))
    (hReal : (∫ v, f v).im = 0) :
    (∫ v, f v).re ≤ 0 := by
  set c : ℝ := (v₀ - z.re) / z.im
  set w : ℂ := 1 + (c : ℂ) * Complex.I
  have hD (v : ℝ) : (v : ℂ) - z ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im hh
    simp at hi
    linarith
  have hfv (v : ℝ) : f v = (h v : ℂ) / ((v : ℂ) - z) :=
    (eq_div_iff (hD v)).2 (by rw [mul_comm]; exact hTransport v)
  have hFw : Integrable (fun v => f v * w) := hf.mul_const w
  have hpt : ∀ᵐ v : ℝ ∂volume, RCLike.re (f v * w) ≤ 0 := by
    filter_upwards [hsign] with v hv
    change (f v * w).re ≤ 0
    rw [hfv v, penrose_single_hump_weight (h v) v v₀ z hz]
    exact div_nonpos_of_nonpos_of_nonneg hv (Complex.normSq_nonneg _)
  have hle := integral_nonpos_of_ae hpt
  rw [integral_re hFw, integral_mul_const] at hle
  change ((∫ v, f v) * w).re ≤ 0 at hle
  simpa [w, Complex.mul_re, hReal] using hle

/-- A single-humped equilibrium has no growing normal mode at any nonzero wave number. -/
theorem penrose_single_hump_no_growing_mode (h : ℝ → ℝ) (v₀ : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, h v * (v - v₀) ≤ 0) (k : ℝ) (hk : k ≠ 0) :
    ¬ ∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ v : ℝ, ((v : ℂ) - z) * f v = (h v : ℂ)) ∧ (∫ v, f v) = (k : ℂ) ^ 2 := by
  rintro ⟨z, f, hz, hf, hTransport, hPoisson⟩
  have hk2 : (∫ v, f v) = ((k ^ 2 : ℝ) : ℂ) := by rw [hPoisson]; push_cast; rfl
  have hle := penrose_single_hump_response_nonpos h v₀ hsign z hz f hf hTransport
    (by rw [hk2, Complex.ofReal_im])
  rw [hk2, Complex.ofReal_re] at hle
  have hpos : 0 < k ^ 2 := by positivity
  exact hpos.not_ge hle

end Coelestis.Plasma
