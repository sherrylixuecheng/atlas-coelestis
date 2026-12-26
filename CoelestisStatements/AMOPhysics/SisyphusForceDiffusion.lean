import CoelestisStatements.AMOPhysics.SisyphusCoolingBalance
import CoelestisStatements.AMOPhysics.SisyphusMultilevelReduction

/-!
# AM-39 · Force-fluctuation diffusion of lin ⊥ lin Sisyphus cooling from the rate model (statement)

**What changes against AM-39.** AM-39 (`SisyphusCoolingBalance`) supplies the retained
force-fluctuation diffusion `sisyphusDiffusion` as a formula: the four-phase average of
`2 ℏ² k² d² s sin⁴θ / Γ`. Here that coefficient is derived from the AM-43 two-population rate
model (`SisyphusMultilevelReduction`). The diffusion is taken in its Green–Kubo form: the time
integral of the stationary autocorrelation of the fluctuating force of the two-state process.

**Setting.** A red-detuned transition with `δ = −d`. Saturation `s = κ = Ω²/(Γ² + 4δ²)`, and the
lin ⊥ lin σ± intensities `(1 ± cos θ)/2` at phase `θ = 2kz`. At fixed `θ` the atom jumps between
the ground sublevels `m = ±1/2`. The AM-43 pumping rates are `γ₊ = sisyphusRateUp` (into `+1/2`)
and `γ₋ = sisyphusRateDown`, so `ṗ₊ = γ₊ (1 − p₊) − γ₋ p₊`. In sublevel `±` the force is
`F± = −∂_z(ℏ U±) = −2k ∂_θ(ℏ U±)`, with the AM-43 light shifts `U± = sisyphusShiftUp/Down`.

**Results.**
* `twoState_relaxation`: every solution of the two-state rate equation relaxes as
  `p(t) = Π + (p(0) − Π) e^{−γt}`, with `γ = γ₊ + γ₋` and `Π = γ₊/γ`.
* `twoState_force_correlation`: let the conditional populations `pU` and `pD` start in `+` and
  in `−`. The stationary force autocorrelation is then
  `C(t) = Σ_j Π_j F_j ⟨F(t) | j⟩ − ⟨F⟩² = (Fp − Fm)² Π(1 − Π) e^{−γt}`. It is integrable on
  `(0, ∞)` with integral `(Fp − Fm)² Π(1 − Π)/γ`.
* `sisyphus_diffusion_from_rate_model`: with the AM-43 lin ⊥ lin rates and light shifts, the
  local integral is `2 ℏ² k² d² s sin⁴θ/Γ`. Its average over the four AM-39 phases
  `θ_j = jπ/4` is `sisyphusDiffusion ℏ k d Γ s`.

**Assumptions.** The jump picture at fixed position (the atom is at rest during a correlation
time) and the Green–Kubo definition of the diffusion coefficient are modelling inputs. The other
diffusion contributions (spontaneous-emission recoil and absorption fluctuations), continuous
wavelength averaging and the Fokker–Planck description are not covered. AM-39 retains only this
term.

Catalogue id: AM-39. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Stationary autocorrelation `⟨δF(t) δF(0)⟩` of the force of a two-state jump process with
forces `Fp`, `Fm`, stationary population `Pst` of `+`, and conditional populations of `+` at
time `t` after starting in `+` (`pU`) or in `−` (`pD`). -/
noncomputable def sisyphusForceCorrelation (Fp Fm Pst : ℝ) (pU pD : ℝ → ℝ) (t : ℝ) : ℝ :=
  Pst * Fp * (Fp * pU t + Fm * (1 - pU t)) + (1 - Pst) * Fm * (Fp * pD t + Fm * (1 - pD t)) -
    (Pst * Fp + (1 - Pst) * Fm) ^ 2

/-- **Relaxation of the two-state rate equation.** Every solution of
`ṗ = γ₊ (1 − p) − γ₋ p` with `γ = γ₊ + γ₋ > 0` is `p(t) = Π + (p(0) − Π) e^{−γt}`,
`Π = γ₊/γ`. -/
theorem twoState_relaxation (γu γd : ℝ) (hγ : 0 < γu + γd) (p : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (γu * (1 - p t) - γd * p t) t) (t : ℝ) :
    p t = γu / (γu + γd) + (p 0 - γu / (γu + γd)) * Real.exp (-(γu + γd) * t) := by
  sorry

/-- **Force autocorrelation of the two-state process and its time integral.** For the
conditional populations `pU` (start in `+`) and `pD` (start in `−`) of the rate equation with
`γ = γ₊ + γ₋ > 0` and `Π = γ₊/γ`, the stationary force autocorrelation is
`(Fp − Fm)² Π (1 − Π) e^{−γt}`, integrable on `(0, ∞)`, with integral
`(Fp − Fm)² Π (1 − Π)/γ`. -/
theorem twoState_force_correlation (γu γd Fp Fm : ℝ) (hγ : 0 < γu + γd) (pU pD : ℝ → ℝ)
    (hU : ∀ t, HasDerivAt pU (γu * (1 - pU t) - γd * pU t) t)
    (hD : ∀ t, HasDerivAt pD (γu * (1 - pD t) - γd * pD t) t)
    (hU0 : pU 0 = 1) (hD0 : pD 0 = 0) :
    (∀ t, sisyphusForceCorrelation Fp Fm (γu / (γu + γd)) pU pD t =
        (Fp - Fm) ^ 2 * (γu / (γu + γd)) * (1 - γu / (γu + γd)) *
          Real.exp (-(γu + γd) * t)) ∧
      IntegrableOn (sisyphusForceCorrelation Fp Fm (γu / (γu + γd)) pU pD) (Ioi 0) ∧
      ∫ t in Ioi 0, sisyphusForceCorrelation Fp Fm (γu / (γu + γd)) pU pD t =
        (Fp - Fm) ^ 2 * (γu / (γu + γd)) * (1 - γu / (γu + γd)) / (γu + γd) := by
  sorry

/-- **The AM-39 diffusion from the AM-43 rate model.** With the AM-43 lin ⊥ lin pumping rates
and light shifts (`δ = −d`, saturation `κ = s`, σ± intensities `(1 ± cos θ)/2`) and the forces
`F± = −2k ∂_θ(ℏ U±)`, let `pU θ` and `pD θ` solve the two-state rate equation at phase `θ` from
`+` and from `−`. The time integral of the stationary force autocorrelation, averaged over the
four AM-39 phases `θ_j = jπ/4`, is the AM-39 diffusion coefficient `sisyphusDiffusion`. -/
theorem sisyphus_diffusion_from_rate_model (ℏ k d Γ Ω s : ℝ) (hΓ : 0 < Γ) (hs : 0 < s)
    (hκ : sisyphusKappa Γ (-d) Ω = s) (a b : ℝ → ℂ)
    (ha : ∀ θ, Complex.normSq (a θ) = (1 + Real.cos θ) / 2)
    (hb : ∀ θ, Complex.normSq (b θ) = (1 - Real.cos θ) / 2) (pU pD : ℝ → ℝ → ℝ)
    (hU : ∀ θ t, HasDerivAt (pU θ) (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pU θ t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pU θ t) t)
    (hD : ∀ θ t, HasDerivAt (pD θ) (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pD θ t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pD θ t) t)
    (hU0 : ∀ θ, pU θ 0 = 1) (hD0 : ∀ θ, pD θ 0 = 0) :
    (∑ j : Fin 4, ∫ t in Ioi 0, sisyphusForceCorrelation
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ))
          (((j : ℕ) : ℝ) * π / 4))
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ))
          (((j : ℕ) : ℝ) * π / 4))
        (sisyphusRateUp Γ (-d) Ω (a (((j : ℕ) : ℝ) * π / 4)) /
          (sisyphusRateUp Γ (-d) Ω (a (((j : ℕ) : ℝ) * π / 4)) +
            sisyphusRateDown Γ (-d) Ω (b (((j : ℕ) : ℝ) * π / 4))))
        (pU (((j : ℕ) : ℝ) * π / 4)) (pD (((j : ℕ) : ℝ) * π / 4)) t) / 4 =
      sisyphusDiffusion ℏ k d Γ s := by
  sorry

end Coelestis.AMOPhysics
