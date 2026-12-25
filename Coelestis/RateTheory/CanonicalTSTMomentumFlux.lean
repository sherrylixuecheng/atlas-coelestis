import Stoodfast.Chemistry.TransitionState
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# RT-15 · Eyring rate from a canonical one-way dividing-surface flux (momentum form)

Theory: in classical canonical transition-state theory the forward rate constant is the
one-way flux through the dividing surface divided by the reactant population,
`k = (1/h)(Q‡/Q_R) ∫_{p>0} (p/m) e^{−βp²/(2m)} dp`, and evaluating the Gaussian momentum
integral gives the thermal frequency `k_B T/h` times the partition ratio, i.e. the Eyring form.

Setting: a separable classical reaction coordinate with mass `m > 0`; a canonical reactant
ensemble at inverse temperature `β > 0`; `Qts` the transverse partition factor at the dividing
surface (including the potential there) and `QR` the reactant partition factor; `1/h` is the
phase-space normalisation of the reaction-coordinate momentum. The flux is written as the
momentum integral of the crossing velocity `p/m` over forward momenta `p > 0` with the
Boltzmann weight `e^{−βp²/(2m)}`; the evaluation is a real Gaussian first-moment integral.

Assumptions (explicit hypotheses): `0 < β`, `0 < m`; for the Eyring corollary `0 < k_B`,
`0 < T`, `0 < h`, `0 < R`, `0 < QR` and the quasi-equilibrium partition-ratio relation
`Qts/QR = exp(−(ΔH‡ − TΔS‡)/(RT))` (hypothesis `hRatio`). Unit transmission (every forward
crossing is reactive) is built into the one-way flux.

Proof sketch: `(p/m) e^{−βp²/(2m)} = m⁻¹ · p e^{−(β/(2m))p²}`, and
`∫_{p>0} p e^{−bp²} dp = (2b)⁻¹` by the fundamental theorem of calculus for
`−(2b)⁻¹ e^{−bp²}`; with `b = β/(2m)` the mass cancels and the flux is `(1/(βh))(Qts/QR)`.

Not covered: the reduction of the full phase-space average `⟨δ(q − q‡)(p/m)θ(p)⟩` to this
separable product form, recrossing and transmission coefficients, dynamics, quantum
corrections, and the computation of the partition factors.

This module corrects RT-15.1 and RT-15.2 (`RateTheory/CanonicalTSTFlux`), whose flux was
defined directly as an energy integral `∫_{E>0} e^{−βE} dE`, placing the momentum-to-energy
substitution in the definition. Statement corrected 2026-12-24 by owner direction; new human
review pending.

Catalogue id: RT-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set

/-- Canonical one-way flux over reactant population, as a forward-momentum integral of the
crossing velocity `p/m` with the Boltzmann weight `e^{−βp²/(2m)}`. -/
noncomputable def canonicalTSTMomentumFlux (β h m Qts QR : ℝ) : ℝ :=
  (1 / h) * (Qts / QR) * ∫ p : ℝ in Ioi 0, (p / m) * Real.exp (-β * p ^ 2 / (2 * m))

/-- Real Gaussian first moment on the half line: `∫_{p>0} p e^{−bp²} dp = (2b)⁻¹`. -/
private lemma integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ p : ℝ in Ioi 0, p * Real.exp (-b * p ^ 2) = (2 * b)⁻¹ := by
  have hDeriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y => -(2 * b)⁻¹ * Real.exp (-b * y ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x _
    have hInner : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-b))
    convert (hInner.exp.const_mul (-(2 * b)⁻¹)) using 1
    field_simp
  have hLim : Filter.Tendsto (fun y : ℝ => -(2 * b)⁻¹ * Real.exp (-b * y ^ 2))
      Filter.atTop (nhds (-(2 * b)⁻¹ * 0)) := by
    refine Filter.Tendsto.const_mul _ ?_
    exact Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hb))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv
    (integrable_mul_exp_neg_mul_sq hb).integrableOn hLim]
  simp

/-- The forward-momentum flux evaluates to the thermal frequency times the partition ratio:
`(1/h)(Qts/QR) ∫_{p>0} (p/m) e^{−βp²/(2m)} dp = (1/(βh))(Qts/QR)`. -/
theorem canonicalTSTMomentumFlux_eq {β h m : ℝ} (hβ : 0 < β) (hm : 0 < m) (Qts QR : ℝ) :
    canonicalTSTMomentumFlux β h m Qts QR = (1 / (β * h)) * (Qts / QR) := by
  have hb : 0 < β / (2 * m) := by positivity
  have hIntegrand : (fun p : ℝ => (p / m) * Real.exp (-β * p ^ 2 / (2 * m))) =
      fun p => m⁻¹ * (p * Real.exp (-(β / (2 * m)) * p ^ 2)) := by
    funext p
    rw [show -β * p ^ 2 / (2 * m) = -(β / (2 * m)) * p ^ 2 by ring]
    ring
  unfold canonicalTSTMomentumFlux
  rw [hIntegrand, integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hb]
  field_simp

/-- Eyring form: with `β = 1/(k_B T)`, unit transmission and the quasi-equilibrium activation
partition ratio, the forward-momentum flux over population is the Eyring rate. -/
theorem canonicalTSTMomentumFlux_eq_eyringRate {kB T h m R dH dS Qts QR : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hh : 0 < h) (hm : 0 < m) (_hR : 0 < R) (_hQR : 0 < QR)
    (hRatio : Qts / QR = Real.exp (-(dH - T * dS) / (R * T))) :
    canonicalTSTMomentumFlux (1 / (kB * T)) h m Qts QR =
      Stoodfast.Chemistry.eyringRate kB h R T dH dS := by
  rw [canonicalTSTMomentumFlux_eq (one_div_pos.mpr (mul_pos hkB hT)) hm, hRatio]
  unfold Stoodfast.Chemistry.eyringRate
  field_simp

end Coelestis.RateTheory
